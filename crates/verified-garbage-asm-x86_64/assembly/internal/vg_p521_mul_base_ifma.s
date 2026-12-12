// The functions of `src/internal/vg_p521_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_base_ifma:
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
	movabs rax, 140737488355072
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
	mov eax, 1
	mov QWORD PTR [rdi+3104], rax
	xor eax, eax
	mov QWORD PTR [rdi+3112], rax
	mov QWORD PTR [rdi+3120], rax
	mov QWORD PTR [rdi+3128], rax
	mov QWORD PTR [rdi+3136], rax
	mov QWORD PTR [rdi+3144], rax
	mov QWORD PTR [rdi+3152], rax
	mov QWORD PTR [rdi+3160], rax
	mov QWORD PTR [rdi+3168], rax
	mov QWORD PTR [rdi+3176], rax
	mov QWORD PTR [rdi+3184], rax
	movabs rax, 4611686018427355136
	mov QWORD PTR [rdi+2560], rax
	mov QWORD PTR [rdi+2568], rax
	mov QWORD PTR [rdi+2576], rax
	mov QWORD PTR [rdi+2584], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+2592], rax
	mov QWORD PTR [rdi+2600], rax
	mov QWORD PTR [rdi+2608], rax
	mov QWORD PTR [rdi+2616], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+2624], rax
	mov QWORD PTR [rdi+2632], rax
	mov QWORD PTR [rdi+2640], rax
	mov QWORD PTR [rdi+2648], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+2656], rax
	mov QWORD PTR [rdi+2664], rax
	mov QWORD PTR [rdi+2672], rax
	mov QWORD PTR [rdi+2680], rax
	xor eax, eax
	mov QWORD PTR [rdi+2688], rax
	mov QWORD PTR [rdi+2696], rax
	mov rax, -1
	mov QWORD PTR [rdi+2704], rax
	xor eax, eax
	mov QWORD PTR [rdi+2712], rax
	mov QWORD PTR [rdi+2720], rax
	mov QWORD PTR [rdi+2728], rax
	mov rax, -1
	mov QWORD PTR [rdi+2736], rax
	mov QWORD PTR [rdi+2744], rax
	xor eax, eax
	mov QWORD PTR [rdi+2752], rax
	mov QWORD PTR [rdi+2760], rax
	mov QWORD PTR [rdi+2768], rax
	mov QWORD PTR [rdi+2776], rax
	mov QWORD PTR [rdi+2784], rax
	mov QWORD PTR [rdi+2792], rax
	mov QWORD PTR [rdi+2800], rax
	mov QWORD PTR [rdi+2808], rax
	mov QWORD PTR [rdi+2816], rax
	mov QWORD PTR [rdi+2824], rax
	mov r10, rdi
	add r10, 2560
	xor ebx, ebx
	xor r13d, r13d
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+5440], ymm0
	vmovdqu64 YMMWORD PTR [rdi+5504], ymm1
	vmovdqu64 YMMWORD PTR [rdi+5568], ymm2
	vmovdqu64 YMMWORD PTR [rdi+5632], ymm3
	vmovdqu64 YMMWORD PTR [rdi+5696], ymm4
	vmovdqu64 YMMWORD PTR [rdi+5760], ymm5
	vmovdqu64 YMMWORD PTR [rdi+5824], ymm6
	vmovdqu64 YMMWORD PTR [rdi+5888], ymm7
	vmovdqu64 YMMWORD PTR [rdi+5952], ymm8
	vmovdqu64 YMMWORD PTR [rdi+6016], ymm9
	vmovdqu64 YMMWORD PTR [rdi+6080], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+5472], ymm0
	vmovdqu64 YMMWORD PTR [rdi+5536], ymm1
	vmovdqu64 YMMWORD PTR [rdi+5600], ymm2
	vmovdqu64 YMMWORD PTR [rdi+5664], ymm3
	vmovdqu64 YMMWORD PTR [rdi+5728], ymm4
	vmovdqu64 YMMWORD PTR [rdi+5792], ymm5
	vmovdqu64 YMMWORD PTR [rdi+5856], ymm6
	vmovdqu64 YMMWORD PTR [rdi+5920], ymm7
	vmovdqu64 YMMWORD PTR [rdi+5984], ymm8
	vmovdqu64 YMMWORD PTR [rdi+6048], ymm9
	vmovdqu64 YMMWORD PTR [rdi+6112], ymm10
	sub rbx, 8
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 8
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+3328]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm0, zmm22, zmm31, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+3392]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm1, zmm22, zmm31, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+3456]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm2, zmm22, zmm31, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+3520]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm3, zmm22, zmm31, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+3584]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm4, zmm22, zmm31, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+3648]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm5, zmm22, zmm31, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+3712]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm6, zmm22, zmm31, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+3776]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm7, zmm22, zmm31, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+3840]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm8, zmm22, zmm31, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+3904]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm9, zmm22, zmm31, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+3968]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm10, zmm22, zmm31, 216
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vinserti64x4 zmm11, zmm11, ymm11, 1
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vinserti64x4 zmm12, zmm12, ymm12, 1
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vinserti64x4 zmm13, zmm13, ymm13, 1
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vinserti64x4 zmm14, zmm14, ymm14, 1
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vinserti64x4 zmm15, zmm15, ymm15, 1
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vinserti64x4 zmm16, zmm16, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vinserti64x4 zmm17, zmm17, ymm17, 1
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vinserti64x4 zmm18, zmm18, ymm18, 1
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vinserti64x4 zmm19, zmm19, ymm19, 1
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vinserti64x4 zmm20, zmm20, ymm20, 1
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	vinserti64x4 zmm21, zmm21, ymm21, 1
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+176]
	vpermq zmm22, zmm0, 21
	vpsubq zmm22, zmm22, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vpternlogq zmm0, zmm11, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm0
	vpermq zmm22, zmm1, 21
	vpsubq zmm22, zmm22, zmm1
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vpternlogq zmm1, zmm12, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm1
	vpermq zmm22, zmm2, 21
	vpsubq zmm22, zmm22, zmm2
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vpternlogq zmm2, zmm13, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm2
	vpermq zmm22, zmm3, 21
	vpsubq zmm22, zmm22, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vpternlogq zmm3, zmm14, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm3
	vpermq zmm22, zmm4, 21
	vpsubq zmm22, zmm22, zmm4
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vpternlogq zmm4, zmm15, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm4
	vpermq zmm22, zmm5, 21
	vpsubq zmm22, zmm22, zmm5
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vpternlogq zmm5, zmm16, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm5
	vpermq zmm22, zmm6, 21
	vpsubq zmm22, zmm22, zmm6
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vpternlogq zmm6, zmm17, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm6
	vpermq zmm22, zmm7, 21
	vpsubq zmm22, zmm22, zmm7
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vpternlogq zmm7, zmm18, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm7
	vpermq zmm22, zmm8, 21
	vpsubq zmm22, zmm22, zmm8
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vpternlogq zmm8, zmm19, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm8
	vpermq zmm22, zmm9, 21
	vpsubq zmm22, zmm22, zmm9
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vpternlogq zmm9, zmm20, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm9
	vpermq zmm22, zmm10, 21
	vpsubq zmm22, zmm22, zmm10
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	vpternlogq zmm10, zmm21, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm10
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 8
	sub rbx, 1
20:
	mov QWORD PTR [r10+240], r13
	mov QWORD PTR [r10+248], r13
	mov QWORD PTR [r10+256], r13
	mov QWORD PTR [r10+264], r13
	mov QWORD PTR [r10+272], r12
	mov QWORD PTR [r10+280], r12
	mov QWORD PTR [r10+288], r12
	mov QWORD PTR [r10+296], r12
	cmp rbx, 6
	jb 21f
	jmp 22f
21:
	add rbx, 2
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+7808], ymm0
	vmovdqu64 YMMWORD PTR [rdi+7840], ymm1
	vmovdqu64 YMMWORD PTR [rdi+7872], ymm2
	vmovdqu64 YMMWORD PTR [rdi+7904], ymm3
	vmovdqu64 YMMWORD PTR [rdi+7936], ymm4
	vmovdqu64 YMMWORD PTR [rdi+7968], ymm5
	vmovdqu64 YMMWORD PTR [rdi+8000], ymm6
	vmovdqu64 YMMWORD PTR [rdi+8032], ymm7
	vmovdqu64 YMMWORD PTR [rdi+8064], ymm8
	vmovdqu64 YMMWORD PTR [rdi+8096], ymm9
	vmovdqu64 YMMWORD PTR [rdi+8128], ymm10
	sub rbx, 2
22:
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm0
	vpermq zmm11, zmm0, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm1
	vpermq zmm12, zmm1, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm2
	vpermq zmm13, zmm2, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm3
	vpermq zmm14, zmm3, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm4
	vpermq zmm15, zmm4, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm5
	vpermq zmm16, zmm5, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm6
	vpermq zmm17, zmm6, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm7
	vpermq zmm18, zmm7, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm8
	vpermq zmm19, zmm8, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm8, zmm31, 216
	vmovdqa64 zmm8, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm9
	vpermq zmm20, zmm9, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm9, zmm31, 216
	vmovdqa64 zmm9, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm10
	vpermq zmm21, zmm10, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm10, zmm31, 216
	vmovdqa64 zmm10, zmm22
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vpermq zmm11, zmm0, 255
	vpaddq zmm22, zmm0, zmm0
	vpaddq zmm22, zmm22, zmm11
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3328]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm0, zmm22
	vpternlogq zmm11, zmm24, zmm30, 216
	vpternlogq zmm0, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm0, zmm22
	vpermq zmm12, zmm1, 255
	vpaddq zmm22, zmm1, zmm1
	vpaddq zmm22, zmm22, zmm12
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3392]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm1, zmm22
	vpternlogq zmm12, zmm24, zmm30, 216
	vpternlogq zmm1, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm1, zmm22
	vpermq zmm13, zmm2, 255
	vpaddq zmm22, zmm2, zmm2
	vpaddq zmm22, zmm22, zmm13
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3456]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm2, zmm22
	vpternlogq zmm13, zmm24, zmm30, 216
	vpternlogq zmm2, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm2, zmm22
	vpermq zmm14, zmm3, 255
	vpaddq zmm22, zmm3, zmm3
	vpaddq zmm22, zmm22, zmm14
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3520]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm3, zmm22
	vpternlogq zmm14, zmm24, zmm30, 216
	vpternlogq zmm3, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm3, zmm22
	vpermq zmm15, zmm4, 255
	vpaddq zmm22, zmm4, zmm4
	vpaddq zmm22, zmm22, zmm15
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3584]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm4, zmm22
	vpternlogq zmm15, zmm24, zmm30, 216
	vpternlogq zmm4, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm4, zmm22
	vpermq zmm16, zmm5, 255
	vpaddq zmm22, zmm5, zmm5
	vpaddq zmm22, zmm22, zmm16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3648]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm5, zmm22
	vpternlogq zmm16, zmm24, zmm30, 216
	vpternlogq zmm5, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm5, zmm22
	vpermq zmm17, zmm6, 255
	vpaddq zmm22, zmm6, zmm6
	vpaddq zmm22, zmm22, zmm17
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3712]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm6, zmm22
	vpternlogq zmm17, zmm24, zmm30, 216
	vpternlogq zmm6, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm6, zmm22
	vpermq zmm18, zmm7, 255
	vpaddq zmm22, zmm7, zmm7
	vpaddq zmm22, zmm22, zmm18
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3776]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm7, zmm22
	vpternlogq zmm18, zmm24, zmm30, 216
	vpternlogq zmm7, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm7, zmm22
	vpermq zmm19, zmm8, 255
	vpaddq zmm22, zmm8, zmm8
	vpaddq zmm22, zmm22, zmm19
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3840]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm8, zmm22
	vpternlogq zmm19, zmm24, zmm30, 216
	vpternlogq zmm8, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm8, zmm22
	vpermq zmm20, zmm9, 255
	vpaddq zmm22, zmm9, zmm9
	vpaddq zmm22, zmm22, zmm20
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3904]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm9, zmm22
	vpternlogq zmm20, zmm24, zmm30, 216
	vpternlogq zmm9, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm9, zmm22
	vpermq zmm21, zmm10, 255
	vpaddq zmm22, zmm10, zmm10
	vpaddq zmm22, zmm22, zmm21
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3968]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm10, zmm22
	vpternlogq zmm21, zmm24, zmm30, 216
	vpternlogq zmm10, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm10, zmm22
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+240]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm0, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm0, 255
	vpsubq zmm24, zmm0, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4032]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm23
	vpternlogq zmm22, zmm0, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm1, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm1, 255
	vpsubq zmm24, zmm1, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4096]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm23
	vpternlogq zmm22, zmm1, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm2, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm2, 255
	vpsubq zmm24, zmm2, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4160]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm23
	vpternlogq zmm22, zmm2, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm3, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm3, 255
	vpsubq zmm24, zmm3, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4224]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm23
	vpternlogq zmm22, zmm3, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm4, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm4, 255
	vpsubq zmm24, zmm4, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4288]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm23
	vpternlogq zmm22, zmm4, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm5, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm5, 255
	vpsubq zmm24, zmm5, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4352]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm23
	vpternlogq zmm22, zmm5, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm6, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm6, 255
	vpsubq zmm24, zmm6, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4416]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm23
	vpternlogq zmm22, zmm6, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm7, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm7, 255
	vpsubq zmm24, zmm7, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm23
	vpternlogq zmm22, zmm7, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm8, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm8, 255
	vpsubq zmm24, zmm8, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm23
	vpternlogq zmm22, zmm8, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm9, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm9, 255
	vpsubq zmm24, zmm9, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm23
	vpternlogq zmm22, zmm9, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm10, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm10, 255
	vpsubq zmm24, zmm10, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm23
	vpternlogq zmm22, zmm10, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	cmp rbx, 6
	jb 23f
	jmp 24f
23:
	vmovdqu64 ymm0, YMMWORD PTR [rdi+7808]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+7840]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+7872]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+7904]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+7936]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+7968]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+8000]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+8032]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+8064]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+8096]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+8128]
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	add rbx, 10
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 10
24:
	add rbx, 1
	cmp rbx, 8
	jne 20b
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm0
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm1
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm2
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm3
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm4
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm5
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm6
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm7
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm8
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm9
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm10
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vinserti64x4 zmm11, zmm11, ymm11, 1
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vinserti64x4 zmm12, zmm12, ymm12, 1
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vinserti64x4 zmm13, zmm13, ymm13, 1
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vinserti64x4 zmm14, zmm14, ymm14, 1
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vinserti64x4 zmm15, zmm15, ymm15, 1
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vinserti64x4 zmm16, zmm16, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vinserti64x4 zmm17, zmm17, ymm17, 1
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vinserti64x4 zmm18, zmm18, ymm18, 1
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vinserti64x4 zmm19, zmm19, ymm19, 1
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vinserti64x4 zmm20, zmm20, ymm20, 1
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	vinserti64x4 zmm21, zmm21, ymm21, 1
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+136]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4736]
	vpaddq zmm22, zmm0, zmm0
	vpermq zmm22, zmm22, 170
	vpternlogq zmm0, zmm22, zmm31, 216
	vpternlogq zmm11, zmm22, zmm31, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4800]
	vpaddq zmm22, zmm1, zmm1
	vpermq zmm22, zmm22, 170
	vpternlogq zmm1, zmm22, zmm31, 216
	vpternlogq zmm12, zmm22, zmm31, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4864]
	vpaddq zmm22, zmm2, zmm2
	vpermq zmm22, zmm22, 170
	vpternlogq zmm2, zmm22, zmm31, 216
	vpternlogq zmm13, zmm22, zmm31, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4928]
	vpaddq zmm22, zmm3, zmm3
	vpermq zmm22, zmm22, 170
	vpternlogq zmm3, zmm22, zmm31, 216
	vpternlogq zmm14, zmm22, zmm31, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4992]
	vpaddq zmm22, zmm4, zmm4
	vpermq zmm22, zmm22, 170
	vpternlogq zmm4, zmm22, zmm31, 216
	vpternlogq zmm15, zmm22, zmm31, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5056]
	vpaddq zmm22, zmm5, zmm5
	vpermq zmm22, zmm22, 170
	vpternlogq zmm5, zmm22, zmm31, 216
	vpternlogq zmm16, zmm22, zmm31, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5120]
	vpaddq zmm22, zmm6, zmm6
	vpermq zmm22, zmm22, 170
	vpternlogq zmm6, zmm22, zmm31, 216
	vpternlogq zmm17, zmm22, zmm31, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5184]
	vpaddq zmm22, zmm7, zmm7
	vpermq zmm22, zmm22, 170
	vpternlogq zmm7, zmm22, zmm31, 216
	vpternlogq zmm18, zmm22, zmm31, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+5248]
	vpaddq zmm22, zmm8, zmm8
	vpermq zmm22, zmm22, 170
	vpternlogq zmm8, zmm22, zmm31, 216
	vpternlogq zmm19, zmm22, zmm31, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+5312]
	vpaddq zmm22, zmm9, zmm9
	vpermq zmm22, zmm22, 170
	vpternlogq zmm9, zmm22, zmm31, 216
	vpternlogq zmm20, zmm22, zmm31, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+5376]
	vpaddq zmm22, zmm10, zmm10
	vpermq zmm22, zmm22, 170
	vpternlogq zmm10, zmm22, zmm31, 216
	vpternlogq zmm21, zmm22, zmm31, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+152]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpermq zmm23, zmm0, 0
	vpermq zmm11, zmm0, 85
	vpermq zmm0, zmm22, 255
	vpsubq zmm24, zmm0, zmm23
	vpaddq zmm23, zmm0, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm0, zmm24, zmm29, 216
	vpternlogq zmm0, zmm25, zmm30, 216
	vpternlogq zmm0, zmm11, zmm31, 216
	vpternlogq zmm11, zmm23, zmm29, 216
	vpternlogq zmm11, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpermq zmm23, zmm1, 0
	vpermq zmm12, zmm1, 85
	vpermq zmm1, zmm22, 255
	vpsubq zmm24, zmm1, zmm23
	vpaddq zmm23, zmm1, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm1, zmm24, zmm29, 216
	vpternlogq zmm1, zmm25, zmm30, 216
	vpternlogq zmm1, zmm12, zmm31, 216
	vpternlogq zmm12, zmm23, zmm29, 216
	vpternlogq zmm12, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpermq zmm23, zmm2, 0
	vpermq zmm13, zmm2, 85
	vpermq zmm2, zmm22, 255
	vpsubq zmm24, zmm2, zmm23
	vpaddq zmm23, zmm2, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm2, zmm24, zmm29, 216
	vpternlogq zmm2, zmm25, zmm30, 216
	vpternlogq zmm2, zmm13, zmm31, 216
	vpternlogq zmm13, zmm23, zmm29, 216
	vpternlogq zmm13, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpermq zmm23, zmm3, 0
	vpermq zmm14, zmm3, 85
	vpermq zmm3, zmm22, 255
	vpsubq zmm24, zmm3, zmm23
	vpaddq zmm23, zmm3, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm3, zmm24, zmm29, 216
	vpternlogq zmm3, zmm25, zmm30, 216
	vpternlogq zmm3, zmm14, zmm31, 216
	vpternlogq zmm14, zmm23, zmm29, 216
	vpternlogq zmm14, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpermq zmm23, zmm4, 0
	vpermq zmm15, zmm4, 85
	vpermq zmm4, zmm22, 255
	vpsubq zmm24, zmm4, zmm23
	vpaddq zmm23, zmm4, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm4, zmm24, zmm29, 216
	vpternlogq zmm4, zmm25, zmm30, 216
	vpternlogq zmm4, zmm15, zmm31, 216
	vpternlogq zmm15, zmm23, zmm29, 216
	vpternlogq zmm15, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpermq zmm23, zmm5, 0
	vpermq zmm16, zmm5, 85
	vpermq zmm5, zmm22, 255
	vpsubq zmm24, zmm5, zmm23
	vpaddq zmm23, zmm5, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm5, zmm24, zmm29, 216
	vpternlogq zmm5, zmm25, zmm30, 216
	vpternlogq zmm5, zmm16, zmm31, 216
	vpternlogq zmm16, zmm23, zmm29, 216
	vpternlogq zmm16, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpermq zmm23, zmm6, 0
	vpermq zmm17, zmm6, 85
	vpermq zmm6, zmm22, 255
	vpsubq zmm24, zmm6, zmm23
	vpaddq zmm23, zmm6, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm6, zmm24, zmm29, 216
	vpternlogq zmm6, zmm25, zmm30, 216
	vpternlogq zmm6, zmm17, zmm31, 216
	vpternlogq zmm17, zmm23, zmm29, 216
	vpternlogq zmm17, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpermq zmm23, zmm7, 0
	vpermq zmm18, zmm7, 85
	vpermq zmm7, zmm22, 255
	vpsubq zmm24, zmm7, zmm23
	vpaddq zmm23, zmm7, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm7, zmm24, zmm29, 216
	vpternlogq zmm7, zmm25, zmm30, 216
	vpternlogq zmm7, zmm18, zmm31, 216
	vpternlogq zmm18, zmm23, zmm29, 216
	vpternlogq zmm18, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpermq zmm23, zmm8, 0
	vpermq zmm19, zmm8, 85
	vpermq zmm8, zmm22, 255
	vpsubq zmm24, zmm8, zmm23
	vpaddq zmm23, zmm8, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm8, zmm24, zmm29, 216
	vpternlogq zmm8, zmm25, zmm30, 216
	vpternlogq zmm8, zmm19, zmm31, 216
	vpternlogq zmm19, zmm23, zmm29, 216
	vpternlogq zmm19, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpermq zmm23, zmm9, 0
	vpermq zmm20, zmm9, 85
	vpermq zmm9, zmm22, 255
	vpsubq zmm24, zmm9, zmm23
	vpaddq zmm23, zmm9, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm9, zmm24, zmm29, 216
	vpternlogq zmm9, zmm25, zmm30, 216
	vpternlogq zmm9, zmm20, zmm31, 216
	vpternlogq zmm20, zmm23, zmm29, 216
	vpternlogq zmm20, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpermq zmm23, zmm10, 0
	vpermq zmm21, zmm10, 85
	vpermq zmm10, zmm22, 255
	vpsubq zmm24, zmm10, zmm23
	vpaddq zmm23, zmm10, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm10, zmm24, zmm29, 216
	vpternlogq zmm10, zmm25, zmm30, 216
	vpternlogq zmm10, zmm21, zmm31, 216
	vpternlogq zmm21, zmm23, zmm29, 216
	vpternlogq zmm21, zmm26, zmm31, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+168]
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpaddq zmm23, zmm0, zmm0
	vpaddq zmm23, zmm23, zmm0
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm23
	vpermq zmm0, zmm0, 170
	vpternlogq zmm0, zmm23, zmm29, 216
	vmovdqa64 zmm11, zmm23
	vpternlogq zmm11, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpaddq zmm23, zmm1, zmm1
	vpaddq zmm23, zmm23, zmm1
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm23
	vpermq zmm1, zmm1, 170
	vpternlogq zmm1, zmm23, zmm29, 216
	vmovdqa64 zmm12, zmm23
	vpternlogq zmm12, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpaddq zmm23, zmm2, zmm2
	vpaddq zmm23, zmm23, zmm2
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm23
	vpermq zmm2, zmm2, 170
	vpternlogq zmm2, zmm23, zmm29, 216
	vmovdqa64 zmm13, zmm23
	vpternlogq zmm13, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpaddq zmm23, zmm3, zmm3
	vpaddq zmm23, zmm23, zmm3
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm23
	vpermq zmm3, zmm3, 170
	vpternlogq zmm3, zmm23, zmm29, 216
	vmovdqa64 zmm14, zmm23
	vpternlogq zmm14, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpaddq zmm23, zmm4, zmm4
	vpaddq zmm23, zmm23, zmm4
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm23
	vpermq zmm4, zmm4, 170
	vpternlogq zmm4, zmm23, zmm29, 216
	vmovdqa64 zmm15, zmm23
	vpternlogq zmm15, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpaddq zmm23, zmm5, zmm5
	vpaddq zmm23, zmm23, zmm5
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm23
	vpermq zmm5, zmm5, 170
	vpternlogq zmm5, zmm23, zmm29, 216
	vmovdqa64 zmm16, zmm23
	vpternlogq zmm16, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpaddq zmm23, zmm6, zmm6
	vpaddq zmm23, zmm23, zmm6
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm23
	vpermq zmm6, zmm6, 170
	vpternlogq zmm6, zmm23, zmm29, 216
	vmovdqa64 zmm17, zmm23
	vpternlogq zmm17, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpaddq zmm23, zmm7, zmm7
	vpaddq zmm23, zmm23, zmm7
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm23
	vpermq zmm7, zmm7, 170
	vpternlogq zmm7, zmm23, zmm29, 216
	vmovdqa64 zmm18, zmm23
	vpternlogq zmm18, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpaddq zmm23, zmm8, zmm8
	vpaddq zmm23, zmm23, zmm8
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm23
	vpermq zmm8, zmm8, 170
	vpternlogq zmm8, zmm23, zmm29, 216
	vmovdqa64 zmm19, zmm23
	vpternlogq zmm19, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpaddq zmm23, zmm9, zmm9
	vpaddq zmm23, zmm23, zmm9
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm23
	vpermq zmm9, zmm9, 170
	vpternlogq zmm9, zmm23, zmm29, 216
	vmovdqa64 zmm20, zmm23
	vpternlogq zmm20, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpaddq zmm23, zmm10, zmm10
	vpaddq zmm23, zmm23, zmm10
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm23
	vpermq zmm10, zmm10, 170
	vpternlogq zmm10, zmm23, zmm29, 216
	vmovdqa64 zmm21, zmm23
	vpternlogq zmm21, zmm22, zmm30, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm0, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm0, zmm24, zmm30, 216
	vpternlogq zmm0, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+3328]
	vpermq zmm0, zmm0, 0
	vmovdqa64 zmm11, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm1, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm1, zmm24, zmm30, 216
	vpternlogq zmm1, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm1
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+3392]
	vpermq zmm1, zmm1, 0
	vmovdqa64 zmm12, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm2, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm2, zmm24, zmm30, 216
	vpternlogq zmm2, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm2
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+3456]
	vpermq zmm2, zmm2, 0
	vmovdqa64 zmm13, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm3, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm3, zmm24, zmm30, 216
	vpternlogq zmm3, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm3
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+3520]
	vpermq zmm3, zmm3, 0
	vmovdqa64 zmm14, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm4, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm4, zmm24, zmm30, 216
	vpternlogq zmm4, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm4
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+3584]
	vpermq zmm4, zmm4, 0
	vmovdqa64 zmm15, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm5, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm5, zmm24, zmm30, 216
	vpternlogq zmm5, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm5
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+3648]
	vpermq zmm5, zmm5, 0
	vmovdqa64 zmm16, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm6, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm6, zmm24, zmm30, 216
	vpternlogq zmm6, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm6
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+3712]
	vpermq zmm6, zmm6, 0
	vmovdqa64 zmm17, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm7, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm7, zmm24, zmm30, 216
	vpternlogq zmm7, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm7
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+3776]
	vpermq zmm7, zmm7, 0
	vmovdqa64 zmm18, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm8, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm8, zmm24, zmm30, 216
	vpternlogq zmm8, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+3840]
	vpermq zmm8, zmm8, 0
	vmovdqa64 zmm19, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm9, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm9, zmm24, zmm30, 216
	vpternlogq zmm9, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm9
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+3904]
	vpermq zmm9, zmm9, 0
	vmovdqa64 zmm20, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm10, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm10, zmm24, zmm30, 216
	vpternlogq zmm10, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm10
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+3968]
	vpermq zmm10, zmm10, 0
	vmovdqa64 zmm21, zmm25
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+128]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpermq zmm23, zmm0, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpermq zmm23, zmm1, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpermq zmm23, zmm2, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpermq zmm23, zmm3, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpermq zmm23, zmm4, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpermq zmm23, zmm5, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpermq zmm23, zmm6, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpermq zmm23, zmm7, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpermq zmm23, zmm8, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpermq zmm23, zmm9, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpermq zmm23, zmm10, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4736]
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm0
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4800]
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm1
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4864]
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm2
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4928]
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm3
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4992]
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm4
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5056]
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm5
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5120]
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm6
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5184]
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm7
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+5248]
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm8
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+5312]
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm9
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+5376]
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm10
	mov ebx, 16
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 8
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	call {vg_p521_mul8_ifma}
	vpermq zmm22, zmm0, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4032]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vpermq zmm22, zmm1, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4096]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vpermq zmm22, zmm2, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4160]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vpermq zmm22, zmm3, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4224]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vpermq zmm22, zmm4, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4288]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vpermq zmm22, zmm5, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4352]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vpermq zmm22, zmm6, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4416]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vpermq zmm22, zmm7, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4480]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vpermq zmm22, zmm8, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4544]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vpermq zmm22, zmm9, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4608]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vpermq zmm22, zmm10, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4672]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 8
	sub rbx, 1
25:
	mov QWORD PTR [r10+240], r13
	mov QWORD PTR [r10+248], r13
	mov QWORD PTR [r10+256], r13
	mov QWORD PTR [r10+264], r13
	mov QWORD PTR [r10+272], r12
	mov QWORD PTR [r10+280], r12
	mov QWORD PTR [r10+288], r12
	mov QWORD PTR [r10+296], r12
	cmp rbx, 22
	jb 26f
	jmp 27f
26:
	add rbx, 2
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+7808], ymm0
	vmovdqu64 YMMWORD PTR [rdi+7840], ymm1
	vmovdqu64 YMMWORD PTR [rdi+7872], ymm2
	vmovdqu64 YMMWORD PTR [rdi+7904], ymm3
	vmovdqu64 YMMWORD PTR [rdi+7936], ymm4
	vmovdqu64 YMMWORD PTR [rdi+7968], ymm5
	vmovdqu64 YMMWORD PTR [rdi+8000], ymm6
	vmovdqu64 YMMWORD PTR [rdi+8032], ymm7
	vmovdqu64 YMMWORD PTR [rdi+8064], ymm8
	vmovdqu64 YMMWORD PTR [rdi+8096], ymm9
	vmovdqu64 YMMWORD PTR [rdi+8128], ymm10
	sub rbx, 2
27:
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm0
	vpermq zmm11, zmm0, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm1
	vpermq zmm12, zmm1, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm2
	vpermq zmm13, zmm2, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm3
	vpermq zmm14, zmm3, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm4
	vpermq zmm15, zmm4, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm5
	vpermq zmm16, zmm5, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm6
	vpermq zmm17, zmm6, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm7
	vpermq zmm18, zmm7, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm8
	vpermq zmm19, zmm8, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm8, zmm31, 216
	vmovdqa64 zmm8, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm9
	vpermq zmm20, zmm9, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm9, zmm31, 216
	vmovdqa64 zmm9, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm10
	vpermq zmm21, zmm10, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm10, zmm31, 216
	vmovdqa64 zmm10, zmm22
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vpermq zmm11, zmm0, 255
	vpaddq zmm22, zmm0, zmm0
	vpaddq zmm22, zmm22, zmm11
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3328]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm0, zmm22
	vpternlogq zmm11, zmm24, zmm30, 216
	vpternlogq zmm0, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm0, zmm22
	vpermq zmm12, zmm1, 255
	vpaddq zmm22, zmm1, zmm1
	vpaddq zmm22, zmm22, zmm12
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3392]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm1, zmm22
	vpternlogq zmm12, zmm24, zmm30, 216
	vpternlogq zmm1, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm1, zmm22
	vpermq zmm13, zmm2, 255
	vpaddq zmm22, zmm2, zmm2
	vpaddq zmm22, zmm22, zmm13
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3456]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm2, zmm22
	vpternlogq zmm13, zmm24, zmm30, 216
	vpternlogq zmm2, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm2, zmm22
	vpermq zmm14, zmm3, 255
	vpaddq zmm22, zmm3, zmm3
	vpaddq zmm22, zmm22, zmm14
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3520]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm3, zmm22
	vpternlogq zmm14, zmm24, zmm30, 216
	vpternlogq zmm3, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm3, zmm22
	vpermq zmm15, zmm4, 255
	vpaddq zmm22, zmm4, zmm4
	vpaddq zmm22, zmm22, zmm15
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3584]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm4, zmm22
	vpternlogq zmm15, zmm24, zmm30, 216
	vpternlogq zmm4, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm4, zmm22
	vpermq zmm16, zmm5, 255
	vpaddq zmm22, zmm5, zmm5
	vpaddq zmm22, zmm22, zmm16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3648]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm5, zmm22
	vpternlogq zmm16, zmm24, zmm30, 216
	vpternlogq zmm5, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm5, zmm22
	vpermq zmm17, zmm6, 255
	vpaddq zmm22, zmm6, zmm6
	vpaddq zmm22, zmm22, zmm17
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3712]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm6, zmm22
	vpternlogq zmm17, zmm24, zmm30, 216
	vpternlogq zmm6, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm6, zmm22
	vpermq zmm18, zmm7, 255
	vpaddq zmm22, zmm7, zmm7
	vpaddq zmm22, zmm22, zmm18
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3776]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm7, zmm22
	vpternlogq zmm18, zmm24, zmm30, 216
	vpternlogq zmm7, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm7, zmm22
	vpermq zmm19, zmm8, 255
	vpaddq zmm22, zmm8, zmm8
	vpaddq zmm22, zmm22, zmm19
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3840]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm8, zmm22
	vpternlogq zmm19, zmm24, zmm30, 216
	vpternlogq zmm8, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm8, zmm22
	vpermq zmm20, zmm9, 255
	vpaddq zmm22, zmm9, zmm9
	vpaddq zmm22, zmm22, zmm20
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3904]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm9, zmm22
	vpternlogq zmm20, zmm24, zmm30, 216
	vpternlogq zmm9, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm9, zmm22
	vpermq zmm21, zmm10, 255
	vpaddq zmm22, zmm10, zmm10
	vpaddq zmm22, zmm22, zmm21
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3968]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm10, zmm22
	vpternlogq zmm21, zmm24, zmm30, 216
	vpternlogq zmm10, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm10, zmm22
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+240]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm0, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm0, 255
	vpsubq zmm24, zmm0, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4032]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm23
	vpternlogq zmm22, zmm0, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm1, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm1, 255
	vpsubq zmm24, zmm1, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4096]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm23
	vpternlogq zmm22, zmm1, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm2, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm2, 255
	vpsubq zmm24, zmm2, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4160]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm23
	vpternlogq zmm22, zmm2, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm3, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm3, 255
	vpsubq zmm24, zmm3, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4224]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm23
	vpternlogq zmm22, zmm3, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm4, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm4, 255
	vpsubq zmm24, zmm4, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4288]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm23
	vpternlogq zmm22, zmm4, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm5, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm5, 255
	vpsubq zmm24, zmm5, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4352]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm23
	vpternlogq zmm22, zmm5, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm6, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm6, 255
	vpsubq zmm24, zmm6, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4416]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm23
	vpternlogq zmm22, zmm6, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm7, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm7, 255
	vpsubq zmm24, zmm7, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm23
	vpternlogq zmm22, zmm7, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm8, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm8, 255
	vpsubq zmm24, zmm8, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm23
	vpternlogq zmm22, zmm8, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm9, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm9, 255
	vpsubq zmm24, zmm9, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm23
	vpternlogq zmm22, zmm9, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm10, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm10, 255
	vpsubq zmm24, zmm10, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm23
	vpternlogq zmm22, zmm10, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	cmp rbx, 22
	jb 28f
	jmp 29f
28:
	vmovdqu64 ymm0, YMMWORD PTR [rdi+7808]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+7840]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+7872]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+7904]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+7936]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+7968]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+8000]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+8032]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+8064]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+8096]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+8128]
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	add rbx, 10
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 10
29:
	add rbx, 1
	cmp rbx, 24
	jne 25b
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm0
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm1
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm2
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm3
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm4
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm5
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm6
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm7
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm8
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm9
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm10
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vinserti64x4 zmm11, zmm11, ymm11, 1
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vinserti64x4 zmm12, zmm12, ymm12, 1
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vinserti64x4 zmm13, zmm13, ymm13, 1
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vinserti64x4 zmm14, zmm14, ymm14, 1
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vinserti64x4 zmm15, zmm15, ymm15, 1
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vinserti64x4 zmm16, zmm16, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vinserti64x4 zmm17, zmm17, ymm17, 1
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vinserti64x4 zmm18, zmm18, ymm18, 1
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vinserti64x4 zmm19, zmm19, ymm19, 1
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vinserti64x4 zmm20, zmm20, ymm20, 1
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	vinserti64x4 zmm21, zmm21, ymm21, 1
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+136]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4736]
	vpaddq zmm22, zmm0, zmm0
	vpermq zmm22, zmm22, 170
	vpternlogq zmm0, zmm22, zmm31, 216
	vpternlogq zmm11, zmm22, zmm31, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4800]
	vpaddq zmm22, zmm1, zmm1
	vpermq zmm22, zmm22, 170
	vpternlogq zmm1, zmm22, zmm31, 216
	vpternlogq zmm12, zmm22, zmm31, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4864]
	vpaddq zmm22, zmm2, zmm2
	vpermq zmm22, zmm22, 170
	vpternlogq zmm2, zmm22, zmm31, 216
	vpternlogq zmm13, zmm22, zmm31, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4928]
	vpaddq zmm22, zmm3, zmm3
	vpermq zmm22, zmm22, 170
	vpternlogq zmm3, zmm22, zmm31, 216
	vpternlogq zmm14, zmm22, zmm31, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4992]
	vpaddq zmm22, zmm4, zmm4
	vpermq zmm22, zmm22, 170
	vpternlogq zmm4, zmm22, zmm31, 216
	vpternlogq zmm15, zmm22, zmm31, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5056]
	vpaddq zmm22, zmm5, zmm5
	vpermq zmm22, zmm22, 170
	vpternlogq zmm5, zmm22, zmm31, 216
	vpternlogq zmm16, zmm22, zmm31, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5120]
	vpaddq zmm22, zmm6, zmm6
	vpermq zmm22, zmm22, 170
	vpternlogq zmm6, zmm22, zmm31, 216
	vpternlogq zmm17, zmm22, zmm31, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5184]
	vpaddq zmm22, zmm7, zmm7
	vpermq zmm22, zmm22, 170
	vpternlogq zmm7, zmm22, zmm31, 216
	vpternlogq zmm18, zmm22, zmm31, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+5248]
	vpaddq zmm22, zmm8, zmm8
	vpermq zmm22, zmm22, 170
	vpternlogq zmm8, zmm22, zmm31, 216
	vpternlogq zmm19, zmm22, zmm31, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+5312]
	vpaddq zmm22, zmm9, zmm9
	vpermq zmm22, zmm22, 170
	vpternlogq zmm9, zmm22, zmm31, 216
	vpternlogq zmm20, zmm22, zmm31, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+5376]
	vpaddq zmm22, zmm10, zmm10
	vpermq zmm22, zmm22, 170
	vpternlogq zmm10, zmm22, zmm31, 216
	vpternlogq zmm21, zmm22, zmm31, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+152]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpermq zmm23, zmm0, 0
	vpermq zmm11, zmm0, 85
	vpermq zmm0, zmm22, 255
	vpsubq zmm24, zmm0, zmm23
	vpaddq zmm23, zmm0, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm0, zmm24, zmm29, 216
	vpternlogq zmm0, zmm25, zmm30, 216
	vpternlogq zmm0, zmm11, zmm31, 216
	vpternlogq zmm11, zmm23, zmm29, 216
	vpternlogq zmm11, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpermq zmm23, zmm1, 0
	vpermq zmm12, zmm1, 85
	vpermq zmm1, zmm22, 255
	vpsubq zmm24, zmm1, zmm23
	vpaddq zmm23, zmm1, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm1, zmm24, zmm29, 216
	vpternlogq zmm1, zmm25, zmm30, 216
	vpternlogq zmm1, zmm12, zmm31, 216
	vpternlogq zmm12, zmm23, zmm29, 216
	vpternlogq zmm12, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpermq zmm23, zmm2, 0
	vpermq zmm13, zmm2, 85
	vpermq zmm2, zmm22, 255
	vpsubq zmm24, zmm2, zmm23
	vpaddq zmm23, zmm2, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm2, zmm24, zmm29, 216
	vpternlogq zmm2, zmm25, zmm30, 216
	vpternlogq zmm2, zmm13, zmm31, 216
	vpternlogq zmm13, zmm23, zmm29, 216
	vpternlogq zmm13, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpermq zmm23, zmm3, 0
	vpermq zmm14, zmm3, 85
	vpermq zmm3, zmm22, 255
	vpsubq zmm24, zmm3, zmm23
	vpaddq zmm23, zmm3, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm3, zmm24, zmm29, 216
	vpternlogq zmm3, zmm25, zmm30, 216
	vpternlogq zmm3, zmm14, zmm31, 216
	vpternlogq zmm14, zmm23, zmm29, 216
	vpternlogq zmm14, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpermq zmm23, zmm4, 0
	vpermq zmm15, zmm4, 85
	vpermq zmm4, zmm22, 255
	vpsubq zmm24, zmm4, zmm23
	vpaddq zmm23, zmm4, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm4, zmm24, zmm29, 216
	vpternlogq zmm4, zmm25, zmm30, 216
	vpternlogq zmm4, zmm15, zmm31, 216
	vpternlogq zmm15, zmm23, zmm29, 216
	vpternlogq zmm15, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpermq zmm23, zmm5, 0
	vpermq zmm16, zmm5, 85
	vpermq zmm5, zmm22, 255
	vpsubq zmm24, zmm5, zmm23
	vpaddq zmm23, zmm5, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm5, zmm24, zmm29, 216
	vpternlogq zmm5, zmm25, zmm30, 216
	vpternlogq zmm5, zmm16, zmm31, 216
	vpternlogq zmm16, zmm23, zmm29, 216
	vpternlogq zmm16, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpermq zmm23, zmm6, 0
	vpermq zmm17, zmm6, 85
	vpermq zmm6, zmm22, 255
	vpsubq zmm24, zmm6, zmm23
	vpaddq zmm23, zmm6, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm6, zmm24, zmm29, 216
	vpternlogq zmm6, zmm25, zmm30, 216
	vpternlogq zmm6, zmm17, zmm31, 216
	vpternlogq zmm17, zmm23, zmm29, 216
	vpternlogq zmm17, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpermq zmm23, zmm7, 0
	vpermq zmm18, zmm7, 85
	vpermq zmm7, zmm22, 255
	vpsubq zmm24, zmm7, zmm23
	vpaddq zmm23, zmm7, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm7, zmm24, zmm29, 216
	vpternlogq zmm7, zmm25, zmm30, 216
	vpternlogq zmm7, zmm18, zmm31, 216
	vpternlogq zmm18, zmm23, zmm29, 216
	vpternlogq zmm18, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpermq zmm23, zmm8, 0
	vpermq zmm19, zmm8, 85
	vpermq zmm8, zmm22, 255
	vpsubq zmm24, zmm8, zmm23
	vpaddq zmm23, zmm8, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm8, zmm24, zmm29, 216
	vpternlogq zmm8, zmm25, zmm30, 216
	vpternlogq zmm8, zmm19, zmm31, 216
	vpternlogq zmm19, zmm23, zmm29, 216
	vpternlogq zmm19, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpermq zmm23, zmm9, 0
	vpermq zmm20, zmm9, 85
	vpermq zmm9, zmm22, 255
	vpsubq zmm24, zmm9, zmm23
	vpaddq zmm23, zmm9, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm9, zmm24, zmm29, 216
	vpternlogq zmm9, zmm25, zmm30, 216
	vpternlogq zmm9, zmm20, zmm31, 216
	vpternlogq zmm20, zmm23, zmm29, 216
	vpternlogq zmm20, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpermq zmm23, zmm10, 0
	vpermq zmm21, zmm10, 85
	vpermq zmm10, zmm22, 255
	vpsubq zmm24, zmm10, zmm23
	vpaddq zmm23, zmm10, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm10, zmm24, zmm29, 216
	vpternlogq zmm10, zmm25, zmm30, 216
	vpternlogq zmm10, zmm21, zmm31, 216
	vpternlogq zmm21, zmm23, zmm29, 216
	vpternlogq zmm21, zmm26, zmm31, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+168]
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpaddq zmm23, zmm0, zmm0
	vpaddq zmm23, zmm23, zmm0
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm23
	vpermq zmm0, zmm0, 170
	vpternlogq zmm0, zmm23, zmm29, 216
	vmovdqa64 zmm11, zmm23
	vpternlogq zmm11, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpaddq zmm23, zmm1, zmm1
	vpaddq zmm23, zmm23, zmm1
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm23
	vpermq zmm1, zmm1, 170
	vpternlogq zmm1, zmm23, zmm29, 216
	vmovdqa64 zmm12, zmm23
	vpternlogq zmm12, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpaddq zmm23, zmm2, zmm2
	vpaddq zmm23, zmm23, zmm2
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm23
	vpermq zmm2, zmm2, 170
	vpternlogq zmm2, zmm23, zmm29, 216
	vmovdqa64 zmm13, zmm23
	vpternlogq zmm13, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpaddq zmm23, zmm3, zmm3
	vpaddq zmm23, zmm23, zmm3
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm23
	vpermq zmm3, zmm3, 170
	vpternlogq zmm3, zmm23, zmm29, 216
	vmovdqa64 zmm14, zmm23
	vpternlogq zmm14, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpaddq zmm23, zmm4, zmm4
	vpaddq zmm23, zmm23, zmm4
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm23
	vpermq zmm4, zmm4, 170
	vpternlogq zmm4, zmm23, zmm29, 216
	vmovdqa64 zmm15, zmm23
	vpternlogq zmm15, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpaddq zmm23, zmm5, zmm5
	vpaddq zmm23, zmm23, zmm5
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm23
	vpermq zmm5, zmm5, 170
	vpternlogq zmm5, zmm23, zmm29, 216
	vmovdqa64 zmm16, zmm23
	vpternlogq zmm16, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpaddq zmm23, zmm6, zmm6
	vpaddq zmm23, zmm23, zmm6
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm23
	vpermq zmm6, zmm6, 170
	vpternlogq zmm6, zmm23, zmm29, 216
	vmovdqa64 zmm17, zmm23
	vpternlogq zmm17, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpaddq zmm23, zmm7, zmm7
	vpaddq zmm23, zmm23, zmm7
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm23
	vpermq zmm7, zmm7, 170
	vpternlogq zmm7, zmm23, zmm29, 216
	vmovdqa64 zmm18, zmm23
	vpternlogq zmm18, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpaddq zmm23, zmm8, zmm8
	vpaddq zmm23, zmm23, zmm8
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm23
	vpermq zmm8, zmm8, 170
	vpternlogq zmm8, zmm23, zmm29, 216
	vmovdqa64 zmm19, zmm23
	vpternlogq zmm19, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpaddq zmm23, zmm9, zmm9
	vpaddq zmm23, zmm23, zmm9
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm23
	vpermq zmm9, zmm9, 170
	vpternlogq zmm9, zmm23, zmm29, 216
	vmovdqa64 zmm20, zmm23
	vpternlogq zmm20, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpaddq zmm23, zmm10, zmm10
	vpaddq zmm23, zmm23, zmm10
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm23
	vpermq zmm10, zmm10, 170
	vpternlogq zmm10, zmm23, zmm29, 216
	vmovdqa64 zmm21, zmm23
	vpternlogq zmm21, zmm22, zmm30, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm0, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm0, zmm24, zmm30, 216
	vpternlogq zmm0, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+3328]
	vpermq zmm0, zmm0, 0
	vmovdqa64 zmm11, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm1, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm1, zmm24, zmm30, 216
	vpternlogq zmm1, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm1
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+3392]
	vpermq zmm1, zmm1, 0
	vmovdqa64 zmm12, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm2, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm2, zmm24, zmm30, 216
	vpternlogq zmm2, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm2
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+3456]
	vpermq zmm2, zmm2, 0
	vmovdqa64 zmm13, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm3, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm3, zmm24, zmm30, 216
	vpternlogq zmm3, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm3
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+3520]
	vpermq zmm3, zmm3, 0
	vmovdqa64 zmm14, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm4, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm4, zmm24, zmm30, 216
	vpternlogq zmm4, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm4
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+3584]
	vpermq zmm4, zmm4, 0
	vmovdqa64 zmm15, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm5, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm5, zmm24, zmm30, 216
	vpternlogq zmm5, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm5
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+3648]
	vpermq zmm5, zmm5, 0
	vmovdqa64 zmm16, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm6, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm6, zmm24, zmm30, 216
	vpternlogq zmm6, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm6
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+3712]
	vpermq zmm6, zmm6, 0
	vmovdqa64 zmm17, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm7, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm7, zmm24, zmm30, 216
	vpternlogq zmm7, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm7
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+3776]
	vpermq zmm7, zmm7, 0
	vmovdqa64 zmm18, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm8, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm8, zmm24, zmm30, 216
	vpternlogq zmm8, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+3840]
	vpermq zmm8, zmm8, 0
	vmovdqa64 zmm19, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm9, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm9, zmm24, zmm30, 216
	vpternlogq zmm9, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm9
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+3904]
	vpermq zmm9, zmm9, 0
	vmovdqa64 zmm20, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm10, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm10, zmm24, zmm30, 216
	vpternlogq zmm10, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm10
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+3968]
	vpermq zmm10, zmm10, 0
	vmovdqa64 zmm21, zmm25
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+128]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpermq zmm23, zmm0, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpermq zmm23, zmm1, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpermq zmm23, zmm2, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpermq zmm23, zmm3, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpermq zmm23, zmm4, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpermq zmm23, zmm5, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpermq zmm23, zmm6, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpermq zmm23, zmm7, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpermq zmm23, zmm8, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpermq zmm23, zmm9, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpermq zmm23, zmm10, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4736]
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm0
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4800]
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm1
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4864]
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm2
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4928]
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm3
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4992]
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm4
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5056]
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm5
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5120]
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm6
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5184]
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm7
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+5248]
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm8
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+5312]
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm9
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+5376]
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm10
	mov ebx, 32
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 8
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	call {vg_p521_mul8_ifma}
	vpermq zmm22, zmm0, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4032]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vpermq zmm22, zmm1, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4096]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vpermq zmm22, zmm2, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4160]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vpermq zmm22, zmm3, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4224]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vpermq zmm22, zmm4, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4288]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vpermq zmm22, zmm5, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4352]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vpermq zmm22, zmm6, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4416]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vpermq zmm22, zmm7, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4480]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vpermq zmm22, zmm8, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4544]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vpermq zmm22, zmm9, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4608]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vpermq zmm22, zmm10, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4672]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 8
	sub rbx, 1
210:
	mov QWORD PTR [r10+240], r13
	mov QWORD PTR [r10+248], r13
	mov QWORD PTR [r10+256], r13
	mov QWORD PTR [r10+264], r13
	mov QWORD PTR [r10+272], r12
	mov QWORD PTR [r10+280], r12
	mov QWORD PTR [r10+288], r12
	mov QWORD PTR [r10+296], r12
	cmp rbx, 38
	jb 211f
	jmp 212f
211:
	add rbx, 2
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+7808], ymm0
	vmovdqu64 YMMWORD PTR [rdi+7840], ymm1
	vmovdqu64 YMMWORD PTR [rdi+7872], ymm2
	vmovdqu64 YMMWORD PTR [rdi+7904], ymm3
	vmovdqu64 YMMWORD PTR [rdi+7936], ymm4
	vmovdqu64 YMMWORD PTR [rdi+7968], ymm5
	vmovdqu64 YMMWORD PTR [rdi+8000], ymm6
	vmovdqu64 YMMWORD PTR [rdi+8032], ymm7
	vmovdqu64 YMMWORD PTR [rdi+8064], ymm8
	vmovdqu64 YMMWORD PTR [rdi+8096], ymm9
	vmovdqu64 YMMWORD PTR [rdi+8128], ymm10
	sub rbx, 2
212:
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm0
	vpermq zmm11, zmm0, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm1
	vpermq zmm12, zmm1, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm2
	vpermq zmm13, zmm2, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm3
	vpermq zmm14, zmm3, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm4
	vpermq zmm15, zmm4, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm5
	vpermq zmm16, zmm5, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm6
	vpermq zmm17, zmm6, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm7
	vpermq zmm18, zmm7, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm8
	vpermq zmm19, zmm8, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm8, zmm31, 216
	vmovdqa64 zmm8, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm9
	vpermq zmm20, zmm9, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm9, zmm31, 216
	vmovdqa64 zmm9, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm10
	vpermq zmm21, zmm10, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm10, zmm31, 216
	vmovdqa64 zmm10, zmm22
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vpermq zmm11, zmm0, 255
	vpaddq zmm22, zmm0, zmm0
	vpaddq zmm22, zmm22, zmm11
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3328]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm0, zmm22
	vpternlogq zmm11, zmm24, zmm30, 216
	vpternlogq zmm0, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm0, zmm22
	vpermq zmm12, zmm1, 255
	vpaddq zmm22, zmm1, zmm1
	vpaddq zmm22, zmm22, zmm12
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3392]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm1, zmm22
	vpternlogq zmm12, zmm24, zmm30, 216
	vpternlogq zmm1, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm1, zmm22
	vpermq zmm13, zmm2, 255
	vpaddq zmm22, zmm2, zmm2
	vpaddq zmm22, zmm22, zmm13
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3456]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm2, zmm22
	vpternlogq zmm13, zmm24, zmm30, 216
	vpternlogq zmm2, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm2, zmm22
	vpermq zmm14, zmm3, 255
	vpaddq zmm22, zmm3, zmm3
	vpaddq zmm22, zmm22, zmm14
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3520]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm3, zmm22
	vpternlogq zmm14, zmm24, zmm30, 216
	vpternlogq zmm3, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm3, zmm22
	vpermq zmm15, zmm4, 255
	vpaddq zmm22, zmm4, zmm4
	vpaddq zmm22, zmm22, zmm15
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3584]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm4, zmm22
	vpternlogq zmm15, zmm24, zmm30, 216
	vpternlogq zmm4, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm4, zmm22
	vpermq zmm16, zmm5, 255
	vpaddq zmm22, zmm5, zmm5
	vpaddq zmm22, zmm22, zmm16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3648]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm5, zmm22
	vpternlogq zmm16, zmm24, zmm30, 216
	vpternlogq zmm5, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm5, zmm22
	vpermq zmm17, zmm6, 255
	vpaddq zmm22, zmm6, zmm6
	vpaddq zmm22, zmm22, zmm17
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3712]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm6, zmm22
	vpternlogq zmm17, zmm24, zmm30, 216
	vpternlogq zmm6, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm6, zmm22
	vpermq zmm18, zmm7, 255
	vpaddq zmm22, zmm7, zmm7
	vpaddq zmm22, zmm22, zmm18
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3776]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm7, zmm22
	vpternlogq zmm18, zmm24, zmm30, 216
	vpternlogq zmm7, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm7, zmm22
	vpermq zmm19, zmm8, 255
	vpaddq zmm22, zmm8, zmm8
	vpaddq zmm22, zmm22, zmm19
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3840]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm8, zmm22
	vpternlogq zmm19, zmm24, zmm30, 216
	vpternlogq zmm8, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm8, zmm22
	vpermq zmm20, zmm9, 255
	vpaddq zmm22, zmm9, zmm9
	vpaddq zmm22, zmm22, zmm20
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3904]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm9, zmm22
	vpternlogq zmm20, zmm24, zmm30, 216
	vpternlogq zmm9, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm9, zmm22
	vpermq zmm21, zmm10, 255
	vpaddq zmm22, zmm10, zmm10
	vpaddq zmm22, zmm22, zmm21
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3968]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm10, zmm22
	vpternlogq zmm21, zmm24, zmm30, 216
	vpternlogq zmm10, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm10, zmm22
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+240]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm0, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm0, 255
	vpsubq zmm24, zmm0, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4032]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm23
	vpternlogq zmm22, zmm0, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm1, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm1, 255
	vpsubq zmm24, zmm1, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4096]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm23
	vpternlogq zmm22, zmm1, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm2, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm2, 255
	vpsubq zmm24, zmm2, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4160]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm23
	vpternlogq zmm22, zmm2, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm3, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm3, 255
	vpsubq zmm24, zmm3, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4224]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm23
	vpternlogq zmm22, zmm3, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm4, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm4, 255
	vpsubq zmm24, zmm4, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4288]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm23
	vpternlogq zmm22, zmm4, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm5, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm5, 255
	vpsubq zmm24, zmm5, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4352]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm23
	vpternlogq zmm22, zmm5, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm6, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm6, 255
	vpsubq zmm24, zmm6, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4416]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm23
	vpternlogq zmm22, zmm6, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm7, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm7, 255
	vpsubq zmm24, zmm7, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm23
	vpternlogq zmm22, zmm7, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm8, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm8, 255
	vpsubq zmm24, zmm8, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm23
	vpternlogq zmm22, zmm8, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm9, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm9, 255
	vpsubq zmm24, zmm9, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm23
	vpternlogq zmm22, zmm9, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm10, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm10, 255
	vpsubq zmm24, zmm10, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm23
	vpternlogq zmm22, zmm10, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	cmp rbx, 38
	jb 213f
	jmp 214f
213:
	vmovdqu64 ymm0, YMMWORD PTR [rdi+7808]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+7840]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+7872]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+7904]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+7936]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+7968]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+8000]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+8032]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+8064]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+8096]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+8128]
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	add rbx, 10
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 10
214:
	add rbx, 1
	cmp rbx, 40
	jne 210b
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm0
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm1
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm2
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm3
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm4
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm5
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm6
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm7
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm8
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm9
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm10
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vinserti64x4 zmm11, zmm11, ymm11, 1
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vinserti64x4 zmm12, zmm12, ymm12, 1
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vinserti64x4 zmm13, zmm13, ymm13, 1
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vinserti64x4 zmm14, zmm14, ymm14, 1
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vinserti64x4 zmm15, zmm15, ymm15, 1
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vinserti64x4 zmm16, zmm16, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vinserti64x4 zmm17, zmm17, ymm17, 1
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vinserti64x4 zmm18, zmm18, ymm18, 1
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vinserti64x4 zmm19, zmm19, ymm19, 1
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vinserti64x4 zmm20, zmm20, ymm20, 1
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	vinserti64x4 zmm21, zmm21, ymm21, 1
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+136]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4736]
	vpaddq zmm22, zmm0, zmm0
	vpermq zmm22, zmm22, 170
	vpternlogq zmm0, zmm22, zmm31, 216
	vpternlogq zmm11, zmm22, zmm31, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4800]
	vpaddq zmm22, zmm1, zmm1
	vpermq zmm22, zmm22, 170
	vpternlogq zmm1, zmm22, zmm31, 216
	vpternlogq zmm12, zmm22, zmm31, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4864]
	vpaddq zmm22, zmm2, zmm2
	vpermq zmm22, zmm22, 170
	vpternlogq zmm2, zmm22, zmm31, 216
	vpternlogq zmm13, zmm22, zmm31, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4928]
	vpaddq zmm22, zmm3, zmm3
	vpermq zmm22, zmm22, 170
	vpternlogq zmm3, zmm22, zmm31, 216
	vpternlogq zmm14, zmm22, zmm31, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4992]
	vpaddq zmm22, zmm4, zmm4
	vpermq zmm22, zmm22, 170
	vpternlogq zmm4, zmm22, zmm31, 216
	vpternlogq zmm15, zmm22, zmm31, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5056]
	vpaddq zmm22, zmm5, zmm5
	vpermq zmm22, zmm22, 170
	vpternlogq zmm5, zmm22, zmm31, 216
	vpternlogq zmm16, zmm22, zmm31, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5120]
	vpaddq zmm22, zmm6, zmm6
	vpermq zmm22, zmm22, 170
	vpternlogq zmm6, zmm22, zmm31, 216
	vpternlogq zmm17, zmm22, zmm31, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5184]
	vpaddq zmm22, zmm7, zmm7
	vpermq zmm22, zmm22, 170
	vpternlogq zmm7, zmm22, zmm31, 216
	vpternlogq zmm18, zmm22, zmm31, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+5248]
	vpaddq zmm22, zmm8, zmm8
	vpermq zmm22, zmm22, 170
	vpternlogq zmm8, zmm22, zmm31, 216
	vpternlogq zmm19, zmm22, zmm31, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+5312]
	vpaddq zmm22, zmm9, zmm9
	vpermq zmm22, zmm22, 170
	vpternlogq zmm9, zmm22, zmm31, 216
	vpternlogq zmm20, zmm22, zmm31, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+5376]
	vpaddq zmm22, zmm10, zmm10
	vpermq zmm22, zmm22, 170
	vpternlogq zmm10, zmm22, zmm31, 216
	vpternlogq zmm21, zmm22, zmm31, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+152]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpermq zmm23, zmm0, 0
	vpermq zmm11, zmm0, 85
	vpermq zmm0, zmm22, 255
	vpsubq zmm24, zmm0, zmm23
	vpaddq zmm23, zmm0, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm0, zmm24, zmm29, 216
	vpternlogq zmm0, zmm25, zmm30, 216
	vpternlogq zmm0, zmm11, zmm31, 216
	vpternlogq zmm11, zmm23, zmm29, 216
	vpternlogq zmm11, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpermq zmm23, zmm1, 0
	vpermq zmm12, zmm1, 85
	vpermq zmm1, zmm22, 255
	vpsubq zmm24, zmm1, zmm23
	vpaddq zmm23, zmm1, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm1, zmm24, zmm29, 216
	vpternlogq zmm1, zmm25, zmm30, 216
	vpternlogq zmm1, zmm12, zmm31, 216
	vpternlogq zmm12, zmm23, zmm29, 216
	vpternlogq zmm12, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpermq zmm23, zmm2, 0
	vpermq zmm13, zmm2, 85
	vpermq zmm2, zmm22, 255
	vpsubq zmm24, zmm2, zmm23
	vpaddq zmm23, zmm2, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm2, zmm24, zmm29, 216
	vpternlogq zmm2, zmm25, zmm30, 216
	vpternlogq zmm2, zmm13, zmm31, 216
	vpternlogq zmm13, zmm23, zmm29, 216
	vpternlogq zmm13, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpermq zmm23, zmm3, 0
	vpermq zmm14, zmm3, 85
	vpermq zmm3, zmm22, 255
	vpsubq zmm24, zmm3, zmm23
	vpaddq zmm23, zmm3, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm3, zmm24, zmm29, 216
	vpternlogq zmm3, zmm25, zmm30, 216
	vpternlogq zmm3, zmm14, zmm31, 216
	vpternlogq zmm14, zmm23, zmm29, 216
	vpternlogq zmm14, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpermq zmm23, zmm4, 0
	vpermq zmm15, zmm4, 85
	vpermq zmm4, zmm22, 255
	vpsubq zmm24, zmm4, zmm23
	vpaddq zmm23, zmm4, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm4, zmm24, zmm29, 216
	vpternlogq zmm4, zmm25, zmm30, 216
	vpternlogq zmm4, zmm15, zmm31, 216
	vpternlogq zmm15, zmm23, zmm29, 216
	vpternlogq zmm15, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpermq zmm23, zmm5, 0
	vpermq zmm16, zmm5, 85
	vpermq zmm5, zmm22, 255
	vpsubq zmm24, zmm5, zmm23
	vpaddq zmm23, zmm5, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm5, zmm24, zmm29, 216
	vpternlogq zmm5, zmm25, zmm30, 216
	vpternlogq zmm5, zmm16, zmm31, 216
	vpternlogq zmm16, zmm23, zmm29, 216
	vpternlogq zmm16, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpermq zmm23, zmm6, 0
	vpermq zmm17, zmm6, 85
	vpermq zmm6, zmm22, 255
	vpsubq zmm24, zmm6, zmm23
	vpaddq zmm23, zmm6, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm6, zmm24, zmm29, 216
	vpternlogq zmm6, zmm25, zmm30, 216
	vpternlogq zmm6, zmm17, zmm31, 216
	vpternlogq zmm17, zmm23, zmm29, 216
	vpternlogq zmm17, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpermq zmm23, zmm7, 0
	vpermq zmm18, zmm7, 85
	vpermq zmm7, zmm22, 255
	vpsubq zmm24, zmm7, zmm23
	vpaddq zmm23, zmm7, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm7, zmm24, zmm29, 216
	vpternlogq zmm7, zmm25, zmm30, 216
	vpternlogq zmm7, zmm18, zmm31, 216
	vpternlogq zmm18, zmm23, zmm29, 216
	vpternlogq zmm18, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpermq zmm23, zmm8, 0
	vpermq zmm19, zmm8, 85
	vpermq zmm8, zmm22, 255
	vpsubq zmm24, zmm8, zmm23
	vpaddq zmm23, zmm8, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm8, zmm24, zmm29, 216
	vpternlogq zmm8, zmm25, zmm30, 216
	vpternlogq zmm8, zmm19, zmm31, 216
	vpternlogq zmm19, zmm23, zmm29, 216
	vpternlogq zmm19, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpermq zmm23, zmm9, 0
	vpermq zmm20, zmm9, 85
	vpermq zmm9, zmm22, 255
	vpsubq zmm24, zmm9, zmm23
	vpaddq zmm23, zmm9, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm9, zmm24, zmm29, 216
	vpternlogq zmm9, zmm25, zmm30, 216
	vpternlogq zmm9, zmm20, zmm31, 216
	vpternlogq zmm20, zmm23, zmm29, 216
	vpternlogq zmm20, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpermq zmm23, zmm10, 0
	vpermq zmm21, zmm10, 85
	vpermq zmm10, zmm22, 255
	vpsubq zmm24, zmm10, zmm23
	vpaddq zmm23, zmm10, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm10, zmm24, zmm29, 216
	vpternlogq zmm10, zmm25, zmm30, 216
	vpternlogq zmm10, zmm21, zmm31, 216
	vpternlogq zmm21, zmm23, zmm29, 216
	vpternlogq zmm21, zmm26, zmm31, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+168]
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpaddq zmm23, zmm0, zmm0
	vpaddq zmm23, zmm23, zmm0
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm23
	vpermq zmm0, zmm0, 170
	vpternlogq zmm0, zmm23, zmm29, 216
	vmovdqa64 zmm11, zmm23
	vpternlogq zmm11, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpaddq zmm23, zmm1, zmm1
	vpaddq zmm23, zmm23, zmm1
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm23
	vpermq zmm1, zmm1, 170
	vpternlogq zmm1, zmm23, zmm29, 216
	vmovdqa64 zmm12, zmm23
	vpternlogq zmm12, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpaddq zmm23, zmm2, zmm2
	vpaddq zmm23, zmm23, zmm2
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm23
	vpermq zmm2, zmm2, 170
	vpternlogq zmm2, zmm23, zmm29, 216
	vmovdqa64 zmm13, zmm23
	vpternlogq zmm13, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpaddq zmm23, zmm3, zmm3
	vpaddq zmm23, zmm23, zmm3
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm23
	vpermq zmm3, zmm3, 170
	vpternlogq zmm3, zmm23, zmm29, 216
	vmovdqa64 zmm14, zmm23
	vpternlogq zmm14, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpaddq zmm23, zmm4, zmm4
	vpaddq zmm23, zmm23, zmm4
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm23
	vpermq zmm4, zmm4, 170
	vpternlogq zmm4, zmm23, zmm29, 216
	vmovdqa64 zmm15, zmm23
	vpternlogq zmm15, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpaddq zmm23, zmm5, zmm5
	vpaddq zmm23, zmm23, zmm5
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm23
	vpermq zmm5, zmm5, 170
	vpternlogq zmm5, zmm23, zmm29, 216
	vmovdqa64 zmm16, zmm23
	vpternlogq zmm16, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpaddq zmm23, zmm6, zmm6
	vpaddq zmm23, zmm23, zmm6
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm23
	vpermq zmm6, zmm6, 170
	vpternlogq zmm6, zmm23, zmm29, 216
	vmovdqa64 zmm17, zmm23
	vpternlogq zmm17, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpaddq zmm23, zmm7, zmm7
	vpaddq zmm23, zmm23, zmm7
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm23
	vpermq zmm7, zmm7, 170
	vpternlogq zmm7, zmm23, zmm29, 216
	vmovdqa64 zmm18, zmm23
	vpternlogq zmm18, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpaddq zmm23, zmm8, zmm8
	vpaddq zmm23, zmm23, zmm8
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm23
	vpermq zmm8, zmm8, 170
	vpternlogq zmm8, zmm23, zmm29, 216
	vmovdqa64 zmm19, zmm23
	vpternlogq zmm19, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpaddq zmm23, zmm9, zmm9
	vpaddq zmm23, zmm23, zmm9
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm23
	vpermq zmm9, zmm9, 170
	vpternlogq zmm9, zmm23, zmm29, 216
	vmovdqa64 zmm20, zmm23
	vpternlogq zmm20, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpaddq zmm23, zmm10, zmm10
	vpaddq zmm23, zmm23, zmm10
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm23
	vpermq zmm10, zmm10, 170
	vpternlogq zmm10, zmm23, zmm29, 216
	vmovdqa64 zmm21, zmm23
	vpternlogq zmm21, zmm22, zmm30, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm0, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm0, zmm24, zmm30, 216
	vpternlogq zmm0, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+3328]
	vpermq zmm0, zmm0, 0
	vmovdqa64 zmm11, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm1, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm1, zmm24, zmm30, 216
	vpternlogq zmm1, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm1
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+3392]
	vpermq zmm1, zmm1, 0
	vmovdqa64 zmm12, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm2, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm2, zmm24, zmm30, 216
	vpternlogq zmm2, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm2
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+3456]
	vpermq zmm2, zmm2, 0
	vmovdqa64 zmm13, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm3, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm3, zmm24, zmm30, 216
	vpternlogq zmm3, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm3
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+3520]
	vpermq zmm3, zmm3, 0
	vmovdqa64 zmm14, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm4, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm4, zmm24, zmm30, 216
	vpternlogq zmm4, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm4
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+3584]
	vpermq zmm4, zmm4, 0
	vmovdqa64 zmm15, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm5, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm5, zmm24, zmm30, 216
	vpternlogq zmm5, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm5
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+3648]
	vpermq zmm5, zmm5, 0
	vmovdqa64 zmm16, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm6, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm6, zmm24, zmm30, 216
	vpternlogq zmm6, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm6
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+3712]
	vpermq zmm6, zmm6, 0
	vmovdqa64 zmm17, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm7, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm7, zmm24, zmm30, 216
	vpternlogq zmm7, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm7
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+3776]
	vpermq zmm7, zmm7, 0
	vmovdqa64 zmm18, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm8, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm8, zmm24, zmm30, 216
	vpternlogq zmm8, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+3840]
	vpermq zmm8, zmm8, 0
	vmovdqa64 zmm19, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm9, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm9, zmm24, zmm30, 216
	vpternlogq zmm9, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm9
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+3904]
	vpermq zmm9, zmm9, 0
	vmovdqa64 zmm20, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm10, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm10, zmm24, zmm30, 216
	vpternlogq zmm10, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm10
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+3968]
	vpermq zmm10, zmm10, 0
	vmovdqa64 zmm21, zmm25
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+128]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpermq zmm23, zmm0, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpermq zmm23, zmm1, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpermq zmm23, zmm2, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpermq zmm23, zmm3, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpermq zmm23, zmm4, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpermq zmm23, zmm5, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpermq zmm23, zmm6, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpermq zmm23, zmm7, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpermq zmm23, zmm8, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpermq zmm23, zmm9, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpermq zmm23, zmm10, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4736]
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm0
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4800]
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm1
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4864]
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm2
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4928]
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm3
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4992]
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm4
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5056]
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm5
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5120]
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm6
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5184]
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm7
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+5248]
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm8
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+5312]
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm9
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+5376]
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm10
	mov ebx, 48
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 8
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	call {vg_p521_mul8_ifma}
	vpermq zmm22, zmm0, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4032]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vpermq zmm22, zmm1, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4096]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vpermq zmm22, zmm2, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4160]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vpermq zmm22, zmm3, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4224]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vpermq zmm22, zmm4, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4288]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vpermq zmm22, zmm5, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4352]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vpermq zmm22, zmm6, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4416]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vpermq zmm22, zmm7, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4480]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vpermq zmm22, zmm8, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4544]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vpermq zmm22, zmm9, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4608]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vpermq zmm22, zmm10, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4672]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 8
	sub rbx, 1
215:
	mov QWORD PTR [r10+240], r13
	mov QWORD PTR [r10+248], r13
	mov QWORD PTR [r10+256], r13
	mov QWORD PTR [r10+264], r13
	mov QWORD PTR [r10+272], r12
	mov QWORD PTR [r10+280], r12
	mov QWORD PTR [r10+288], r12
	mov QWORD PTR [r10+296], r12
	cmp rbx, 54
	jb 216f
	jmp 217f
216:
	add rbx, 2
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+7808], ymm0
	vmovdqu64 YMMWORD PTR [rdi+7840], ymm1
	vmovdqu64 YMMWORD PTR [rdi+7872], ymm2
	vmovdqu64 YMMWORD PTR [rdi+7904], ymm3
	vmovdqu64 YMMWORD PTR [rdi+7936], ymm4
	vmovdqu64 YMMWORD PTR [rdi+7968], ymm5
	vmovdqu64 YMMWORD PTR [rdi+8000], ymm6
	vmovdqu64 YMMWORD PTR [rdi+8032], ymm7
	vmovdqu64 YMMWORD PTR [rdi+8064], ymm8
	vmovdqu64 YMMWORD PTR [rdi+8096], ymm9
	vmovdqu64 YMMWORD PTR [rdi+8128], ymm10
	sub rbx, 2
217:
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm0
	vpermq zmm11, zmm0, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm1
	vpermq zmm12, zmm1, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm2
	vpermq zmm13, zmm2, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm3
	vpermq zmm14, zmm3, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm4
	vpermq zmm15, zmm4, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm5
	vpermq zmm16, zmm5, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm6
	vpermq zmm17, zmm6, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm7
	vpermq zmm18, zmm7, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm8
	vpermq zmm19, zmm8, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm8, zmm31, 216
	vmovdqa64 zmm8, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm9
	vpermq zmm20, zmm9, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm9, zmm31, 216
	vmovdqa64 zmm9, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm10
	vpermq zmm21, zmm10, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm10, zmm31, 216
	vmovdqa64 zmm10, zmm22
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vpermq zmm11, zmm0, 255
	vpaddq zmm22, zmm0, zmm0
	vpaddq zmm22, zmm22, zmm11
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3328]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm0, zmm22
	vpternlogq zmm11, zmm24, zmm30, 216
	vpternlogq zmm0, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm0, zmm22
	vpermq zmm12, zmm1, 255
	vpaddq zmm22, zmm1, zmm1
	vpaddq zmm22, zmm22, zmm12
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3392]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm1, zmm22
	vpternlogq zmm12, zmm24, zmm30, 216
	vpternlogq zmm1, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm1, zmm22
	vpermq zmm13, zmm2, 255
	vpaddq zmm22, zmm2, zmm2
	vpaddq zmm22, zmm22, zmm13
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3456]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm2, zmm22
	vpternlogq zmm13, zmm24, zmm30, 216
	vpternlogq zmm2, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm2, zmm22
	vpermq zmm14, zmm3, 255
	vpaddq zmm22, zmm3, zmm3
	vpaddq zmm22, zmm22, zmm14
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3520]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm3, zmm22
	vpternlogq zmm14, zmm24, zmm30, 216
	vpternlogq zmm3, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm3, zmm22
	vpermq zmm15, zmm4, 255
	vpaddq zmm22, zmm4, zmm4
	vpaddq zmm22, zmm22, zmm15
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3584]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm4, zmm22
	vpternlogq zmm15, zmm24, zmm30, 216
	vpternlogq zmm4, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm4, zmm22
	vpermq zmm16, zmm5, 255
	vpaddq zmm22, zmm5, zmm5
	vpaddq zmm22, zmm22, zmm16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3648]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm5, zmm22
	vpternlogq zmm16, zmm24, zmm30, 216
	vpternlogq zmm5, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm5, zmm22
	vpermq zmm17, zmm6, 255
	vpaddq zmm22, zmm6, zmm6
	vpaddq zmm22, zmm22, zmm17
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3712]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm6, zmm22
	vpternlogq zmm17, zmm24, zmm30, 216
	vpternlogq zmm6, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm6, zmm22
	vpermq zmm18, zmm7, 255
	vpaddq zmm22, zmm7, zmm7
	vpaddq zmm22, zmm22, zmm18
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3776]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm7, zmm22
	vpternlogq zmm18, zmm24, zmm30, 216
	vpternlogq zmm7, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm7, zmm22
	vpermq zmm19, zmm8, 255
	vpaddq zmm22, zmm8, zmm8
	vpaddq zmm22, zmm22, zmm19
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3840]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm8, zmm22
	vpternlogq zmm19, zmm24, zmm30, 216
	vpternlogq zmm8, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm8, zmm22
	vpermq zmm20, zmm9, 255
	vpaddq zmm22, zmm9, zmm9
	vpaddq zmm22, zmm22, zmm20
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3904]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm9, zmm22
	vpternlogq zmm20, zmm24, zmm30, 216
	vpternlogq zmm9, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm9, zmm22
	vpermq zmm21, zmm10, 255
	vpaddq zmm22, zmm10, zmm10
	vpaddq zmm22, zmm22, zmm21
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3968]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm10, zmm22
	vpternlogq zmm21, zmm24, zmm30, 216
	vpternlogq zmm10, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm10, zmm22
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+240]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm0, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm0, 255
	vpsubq zmm24, zmm0, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4032]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm23
	vpternlogq zmm22, zmm0, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm1, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm1, 255
	vpsubq zmm24, zmm1, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4096]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm23
	vpternlogq zmm22, zmm1, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm2, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm2, 255
	vpsubq zmm24, zmm2, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4160]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm23
	vpternlogq zmm22, zmm2, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm3, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm3, 255
	vpsubq zmm24, zmm3, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4224]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm23
	vpternlogq zmm22, zmm3, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm4, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm4, 255
	vpsubq zmm24, zmm4, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4288]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm23
	vpternlogq zmm22, zmm4, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm5, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm5, 255
	vpsubq zmm24, zmm5, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4352]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm23
	vpternlogq zmm22, zmm5, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm6, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm6, 255
	vpsubq zmm24, zmm6, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4416]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm23
	vpternlogq zmm22, zmm6, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm7, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm7, 255
	vpsubq zmm24, zmm7, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm23
	vpternlogq zmm22, zmm7, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm8, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm8, 255
	vpsubq zmm24, zmm8, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm23
	vpternlogq zmm22, zmm8, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm9, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm9, 255
	vpsubq zmm24, zmm9, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm23
	vpternlogq zmm22, zmm9, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm10, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm10, 255
	vpsubq zmm24, zmm10, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm23
	vpternlogq zmm22, zmm10, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	cmp rbx, 54
	jb 218f
	jmp 219f
218:
	vmovdqu64 ymm0, YMMWORD PTR [rdi+7808]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+7840]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+7872]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+7904]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+7936]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+7968]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+8000]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+8032]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+8064]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+8096]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+8128]
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	add rbx, 10
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 10
219:
	add rbx, 1
	cmp rbx, 56
	jne 215b
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm0
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm1
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm2
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm3
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm4
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm5
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm6
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm7
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm8
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm9
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm10
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vinserti64x4 zmm11, zmm11, ymm11, 1
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vinserti64x4 zmm12, zmm12, ymm12, 1
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vinserti64x4 zmm13, zmm13, ymm13, 1
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vinserti64x4 zmm14, zmm14, ymm14, 1
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vinserti64x4 zmm15, zmm15, ymm15, 1
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vinserti64x4 zmm16, zmm16, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vinserti64x4 zmm17, zmm17, ymm17, 1
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vinserti64x4 zmm18, zmm18, ymm18, 1
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vinserti64x4 zmm19, zmm19, ymm19, 1
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vinserti64x4 zmm20, zmm20, ymm20, 1
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	vinserti64x4 zmm21, zmm21, ymm21, 1
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+136]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4736]
	vpaddq zmm22, zmm0, zmm0
	vpermq zmm22, zmm22, 170
	vpternlogq zmm0, zmm22, zmm31, 216
	vpternlogq zmm11, zmm22, zmm31, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4800]
	vpaddq zmm22, zmm1, zmm1
	vpermq zmm22, zmm22, 170
	vpternlogq zmm1, zmm22, zmm31, 216
	vpternlogq zmm12, zmm22, zmm31, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4864]
	vpaddq zmm22, zmm2, zmm2
	vpermq zmm22, zmm22, 170
	vpternlogq zmm2, zmm22, zmm31, 216
	vpternlogq zmm13, zmm22, zmm31, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4928]
	vpaddq zmm22, zmm3, zmm3
	vpermq zmm22, zmm22, 170
	vpternlogq zmm3, zmm22, zmm31, 216
	vpternlogq zmm14, zmm22, zmm31, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4992]
	vpaddq zmm22, zmm4, zmm4
	vpermq zmm22, zmm22, 170
	vpternlogq zmm4, zmm22, zmm31, 216
	vpternlogq zmm15, zmm22, zmm31, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5056]
	vpaddq zmm22, zmm5, zmm5
	vpermq zmm22, zmm22, 170
	vpternlogq zmm5, zmm22, zmm31, 216
	vpternlogq zmm16, zmm22, zmm31, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5120]
	vpaddq zmm22, zmm6, zmm6
	vpermq zmm22, zmm22, 170
	vpternlogq zmm6, zmm22, zmm31, 216
	vpternlogq zmm17, zmm22, zmm31, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5184]
	vpaddq zmm22, zmm7, zmm7
	vpermq zmm22, zmm22, 170
	vpternlogq zmm7, zmm22, zmm31, 216
	vpternlogq zmm18, zmm22, zmm31, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+5248]
	vpaddq zmm22, zmm8, zmm8
	vpermq zmm22, zmm22, 170
	vpternlogq zmm8, zmm22, zmm31, 216
	vpternlogq zmm19, zmm22, zmm31, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+5312]
	vpaddq zmm22, zmm9, zmm9
	vpermq zmm22, zmm22, 170
	vpternlogq zmm9, zmm22, zmm31, 216
	vpternlogq zmm20, zmm22, zmm31, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+5376]
	vpaddq zmm22, zmm10, zmm10
	vpermq zmm22, zmm22, 170
	vpternlogq zmm10, zmm22, zmm31, 216
	vpternlogq zmm21, zmm22, zmm31, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+152]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpermq zmm23, zmm0, 0
	vpermq zmm11, zmm0, 85
	vpermq zmm0, zmm22, 255
	vpsubq zmm24, zmm0, zmm23
	vpaddq zmm23, zmm0, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm0, zmm24, zmm29, 216
	vpternlogq zmm0, zmm25, zmm30, 216
	vpternlogq zmm0, zmm11, zmm31, 216
	vpternlogq zmm11, zmm23, zmm29, 216
	vpternlogq zmm11, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpermq zmm23, zmm1, 0
	vpermq zmm12, zmm1, 85
	vpermq zmm1, zmm22, 255
	vpsubq zmm24, zmm1, zmm23
	vpaddq zmm23, zmm1, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm1, zmm24, zmm29, 216
	vpternlogq zmm1, zmm25, zmm30, 216
	vpternlogq zmm1, zmm12, zmm31, 216
	vpternlogq zmm12, zmm23, zmm29, 216
	vpternlogq zmm12, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpermq zmm23, zmm2, 0
	vpermq zmm13, zmm2, 85
	vpermq zmm2, zmm22, 255
	vpsubq zmm24, zmm2, zmm23
	vpaddq zmm23, zmm2, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm2, zmm24, zmm29, 216
	vpternlogq zmm2, zmm25, zmm30, 216
	vpternlogq zmm2, zmm13, zmm31, 216
	vpternlogq zmm13, zmm23, zmm29, 216
	vpternlogq zmm13, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpermq zmm23, zmm3, 0
	vpermq zmm14, zmm3, 85
	vpermq zmm3, zmm22, 255
	vpsubq zmm24, zmm3, zmm23
	vpaddq zmm23, zmm3, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm3, zmm24, zmm29, 216
	vpternlogq zmm3, zmm25, zmm30, 216
	vpternlogq zmm3, zmm14, zmm31, 216
	vpternlogq zmm14, zmm23, zmm29, 216
	vpternlogq zmm14, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpermq zmm23, zmm4, 0
	vpermq zmm15, zmm4, 85
	vpermq zmm4, zmm22, 255
	vpsubq zmm24, zmm4, zmm23
	vpaddq zmm23, zmm4, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm4, zmm24, zmm29, 216
	vpternlogq zmm4, zmm25, zmm30, 216
	vpternlogq zmm4, zmm15, zmm31, 216
	vpternlogq zmm15, zmm23, zmm29, 216
	vpternlogq zmm15, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpermq zmm23, zmm5, 0
	vpermq zmm16, zmm5, 85
	vpermq zmm5, zmm22, 255
	vpsubq zmm24, zmm5, zmm23
	vpaddq zmm23, zmm5, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm5, zmm24, zmm29, 216
	vpternlogq zmm5, zmm25, zmm30, 216
	vpternlogq zmm5, zmm16, zmm31, 216
	vpternlogq zmm16, zmm23, zmm29, 216
	vpternlogq zmm16, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpermq zmm23, zmm6, 0
	vpermq zmm17, zmm6, 85
	vpermq zmm6, zmm22, 255
	vpsubq zmm24, zmm6, zmm23
	vpaddq zmm23, zmm6, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm6, zmm24, zmm29, 216
	vpternlogq zmm6, zmm25, zmm30, 216
	vpternlogq zmm6, zmm17, zmm31, 216
	vpternlogq zmm17, zmm23, zmm29, 216
	vpternlogq zmm17, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpermq zmm23, zmm7, 0
	vpermq zmm18, zmm7, 85
	vpermq zmm7, zmm22, 255
	vpsubq zmm24, zmm7, zmm23
	vpaddq zmm23, zmm7, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm7, zmm24, zmm29, 216
	vpternlogq zmm7, zmm25, zmm30, 216
	vpternlogq zmm7, zmm18, zmm31, 216
	vpternlogq zmm18, zmm23, zmm29, 216
	vpternlogq zmm18, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpermq zmm23, zmm8, 0
	vpermq zmm19, zmm8, 85
	vpermq zmm8, zmm22, 255
	vpsubq zmm24, zmm8, zmm23
	vpaddq zmm23, zmm8, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm8, zmm24, zmm29, 216
	vpternlogq zmm8, zmm25, zmm30, 216
	vpternlogq zmm8, zmm19, zmm31, 216
	vpternlogq zmm19, zmm23, zmm29, 216
	vpternlogq zmm19, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpermq zmm23, zmm9, 0
	vpermq zmm20, zmm9, 85
	vpermq zmm9, zmm22, 255
	vpsubq zmm24, zmm9, zmm23
	vpaddq zmm23, zmm9, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm9, zmm24, zmm29, 216
	vpternlogq zmm9, zmm25, zmm30, 216
	vpternlogq zmm9, zmm20, zmm31, 216
	vpternlogq zmm20, zmm23, zmm29, 216
	vpternlogq zmm20, zmm26, zmm31, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpermq zmm23, zmm10, 0
	vpermq zmm21, zmm10, 85
	vpermq zmm10, zmm22, 255
	vpsubq zmm24, zmm10, zmm23
	vpaddq zmm23, zmm10, zmm23
	vpaddq zmm25, zmm22, zmm22
	vpermq zmm26, zmm22, 0
	vpternlogq zmm10, zmm24, zmm29, 216
	vpternlogq zmm10, zmm25, zmm30, 216
	vpternlogq zmm10, zmm21, zmm31, 216
	vpternlogq zmm21, zmm23, zmm29, 216
	vpternlogq zmm21, zmm26, zmm31, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+168]
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpaddq zmm23, zmm0, zmm0
	vpaddq zmm23, zmm23, zmm0
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm23
	vpermq zmm0, zmm0, 170
	vpternlogq zmm0, zmm23, zmm29, 216
	vmovdqa64 zmm11, zmm23
	vpternlogq zmm11, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpaddq zmm23, zmm1, zmm1
	vpaddq zmm23, zmm23, zmm1
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm23
	vpermq zmm1, zmm1, 170
	vpternlogq zmm1, zmm23, zmm29, 216
	vmovdqa64 zmm12, zmm23
	vpternlogq zmm12, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpaddq zmm23, zmm2, zmm2
	vpaddq zmm23, zmm23, zmm2
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm23
	vpermq zmm2, zmm2, 170
	vpternlogq zmm2, zmm23, zmm29, 216
	vmovdqa64 zmm13, zmm23
	vpternlogq zmm13, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpaddq zmm23, zmm3, zmm3
	vpaddq zmm23, zmm23, zmm3
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm23
	vpermq zmm3, zmm3, 170
	vpternlogq zmm3, zmm23, zmm29, 216
	vmovdqa64 zmm14, zmm23
	vpternlogq zmm14, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpaddq zmm23, zmm4, zmm4
	vpaddq zmm23, zmm23, zmm4
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm23
	vpermq zmm4, zmm4, 170
	vpternlogq zmm4, zmm23, zmm29, 216
	vmovdqa64 zmm15, zmm23
	vpternlogq zmm15, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpaddq zmm23, zmm5, zmm5
	vpaddq zmm23, zmm23, zmm5
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm23
	vpermq zmm5, zmm5, 170
	vpternlogq zmm5, zmm23, zmm29, 216
	vmovdqa64 zmm16, zmm23
	vpternlogq zmm16, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpaddq zmm23, zmm6, zmm6
	vpaddq zmm23, zmm23, zmm6
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm23
	vpermq zmm6, zmm6, 170
	vpternlogq zmm6, zmm23, zmm29, 216
	vmovdqa64 zmm17, zmm23
	vpternlogq zmm17, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpaddq zmm23, zmm7, zmm7
	vpaddq zmm23, zmm23, zmm7
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm23
	vpermq zmm7, zmm7, 170
	vpternlogq zmm7, zmm23, zmm29, 216
	vmovdqa64 zmm18, zmm23
	vpternlogq zmm18, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpaddq zmm23, zmm8, zmm8
	vpaddq zmm23, zmm23, zmm8
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm23
	vpermq zmm8, zmm8, 170
	vpternlogq zmm8, zmm23, zmm29, 216
	vmovdqa64 zmm19, zmm23
	vpternlogq zmm19, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpaddq zmm23, zmm9, zmm9
	vpaddq zmm23, zmm23, zmm9
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm23
	vpermq zmm9, zmm9, 170
	vpternlogq zmm9, zmm23, zmm29, 216
	vmovdqa64 zmm20, zmm23
	vpternlogq zmm20, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpaddq zmm23, zmm10, zmm10
	vpaddq zmm23, zmm23, zmm10
	vpermq zmm23, zmm23, 0
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm23
	vpermq zmm10, zmm10, 170
	vpternlogq zmm10, zmm23, zmm29, 216
	vmovdqa64 zmm21, zmm23
	vpternlogq zmm21, zmm22, zmm30, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm0, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm0, zmm24, zmm30, 216
	vpternlogq zmm0, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+3328]
	vpermq zmm0, zmm0, 0
	vmovdqa64 zmm11, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm1, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm1, zmm24, zmm30, 216
	vpternlogq zmm1, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm1
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+3392]
	vpermq zmm1, zmm1, 0
	vmovdqa64 zmm12, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm2, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm2, zmm24, zmm30, 216
	vpternlogq zmm2, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm2
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+3456]
	vpermq zmm2, zmm2, 0
	vmovdqa64 zmm13, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm3, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm3, zmm24, zmm30, 216
	vpternlogq zmm3, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm3
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+3520]
	vpermq zmm3, zmm3, 0
	vmovdqa64 zmm14, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm4, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm4, zmm24, zmm30, 216
	vpternlogq zmm4, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm4
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+3584]
	vpermq zmm4, zmm4, 0
	vmovdqa64 zmm15, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm5, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm5, zmm24, zmm30, 216
	vpternlogq zmm5, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm5
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+3648]
	vpermq zmm5, zmm5, 0
	vmovdqa64 zmm16, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm6, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm6, zmm24, zmm30, 216
	vpternlogq zmm6, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm6
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+3712]
	vpermq zmm6, zmm6, 0
	vmovdqa64 zmm17, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm7, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm7, zmm24, zmm30, 216
	vpternlogq zmm7, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm7
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+3776]
	vpermq zmm7, zmm7, 0
	vmovdqa64 zmm18, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm8, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm8, zmm24, zmm30, 216
	vpternlogq zmm8, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+3840]
	vpermq zmm8, zmm8, 0
	vmovdqa64 zmm19, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm9, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm9, zmm24, zmm30, 216
	vpternlogq zmm9, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm9
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+3904]
	vpermq zmm9, zmm9, 0
	vmovdqa64 zmm20, zmm25
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vpermq zmm26, zmm22, 255
	vpermq zmm22, zmm22, 85
	vpermq zmm23, zmm10, 0
	vpaddq zmm24, zmm22, zmm22
	vpsubq zmm24, zmm23, zmm24
	vpsubq zmm25, zmm22, zmm24
	vpternlogq zmm10, zmm24, zmm30, 216
	vpternlogq zmm10, zmm26, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm10
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+3968]
	vpermq zmm10, zmm10, 0
	vmovdqa64 zmm21, zmm25
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+128]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpermq zmm23, zmm0, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpermq zmm23, zmm1, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpermq zmm23, zmm2, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpermq zmm23, zmm3, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpermq zmm23, zmm4, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpermq zmm23, zmm5, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vpermq zmm23, zmm6, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vpermq zmm23, zmm7, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vpermq zmm23, zmm8, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vpermq zmm23, zmm9, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vpermq zmm23, zmm10, 0
	vpsubq zmm23, zmm23, zmm22
	vpternlogq zmm22, zmm23, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4736]
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm0
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4800]
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm1
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4864]
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm2
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4928]
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm3
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4992]
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm4
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5056]
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm5
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5120]
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm6
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5184]
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm7
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+5248]
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm8
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+5312]
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm9
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+5376]
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm10
	mov ebx, 64
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 8
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	call {vg_p521_mul8_ifma}
	vpermq zmm22, zmm0, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4032]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vpermq zmm22, zmm1, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4096]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vpermq zmm22, zmm2, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4160]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vpermq zmm22, zmm3, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4224]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vpermq zmm22, zmm4, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4288]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vpermq zmm22, zmm5, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4352]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vpermq zmm22, zmm6, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4416]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vpermq zmm22, zmm7, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4480]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vpermq zmm22, zmm8, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4544]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vpermq zmm22, zmm9, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4608]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vpermq zmm22, zmm10, 16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4672]
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 8
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 8
	sub rbx, 1
220:
	mov QWORD PTR [r10+240], r13
	mov QWORD PTR [r10+248], r13
	mov QWORD PTR [r10+256], r13
	mov QWORD PTR [r10+264], r13
	mov QWORD PTR [r10+272], r12
	mov QWORD PTR [r10+280], r12
	mov QWORD PTR [r10+288], r12
	mov QWORD PTR [r10+296], r12
	cmp rbx, 70
	jb 221f
	jmp 222f
221:
	add rbx, 2
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+7808], ymm0
	vmovdqu64 YMMWORD PTR [rdi+7840], ymm1
	vmovdqu64 YMMWORD PTR [rdi+7872], ymm2
	vmovdqu64 YMMWORD PTR [rdi+7904], ymm3
	vmovdqu64 YMMWORD PTR [rdi+7936], ymm4
	vmovdqu64 YMMWORD PTR [rdi+7968], ymm5
	vmovdqu64 YMMWORD PTR [rdi+8000], ymm6
	vmovdqu64 YMMWORD PTR [rdi+8032], ymm7
	vmovdqu64 YMMWORD PTR [rdi+8064], ymm8
	vmovdqu64 YMMWORD PTR [rdi+8096], ymm9
	vmovdqu64 YMMWORD PTR [rdi+8128], ymm10
	sub rbx, 2
222:
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm0
	vpermq zmm11, zmm0, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm1
	vpermq zmm12, zmm1, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm2
	vpermq zmm13, zmm2, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm3
	vpermq zmm14, zmm3, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm4
	vpermq zmm15, zmm4, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm5
	vpermq zmm16, zmm5, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm6
	vpermq zmm17, zmm6, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm7
	vpermq zmm18, zmm7, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm8
	vpermq zmm19, zmm8, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm8, zmm31, 216
	vmovdqa64 zmm8, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm9
	vpermq zmm20, zmm9, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm9, zmm31, 216
	vmovdqa64 zmm9, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm10
	vpermq zmm21, zmm10, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm10, zmm31, 216
	vmovdqa64 zmm10, zmm22
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vpermq zmm11, zmm0, 255
	vpaddq zmm22, zmm0, zmm0
	vpaddq zmm22, zmm22, zmm11
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3328]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm0, zmm22
	vpternlogq zmm11, zmm24, zmm30, 216
	vpternlogq zmm0, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm0, zmm22
	vpermq zmm12, zmm1, 255
	vpaddq zmm22, zmm1, zmm1
	vpaddq zmm22, zmm22, zmm12
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3392]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm1, zmm22
	vpternlogq zmm12, zmm24, zmm30, 216
	vpternlogq zmm1, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm1, zmm22
	vpermq zmm13, zmm2, 255
	vpaddq zmm22, zmm2, zmm2
	vpaddq zmm22, zmm22, zmm13
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3456]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm2, zmm22
	vpternlogq zmm13, zmm24, zmm30, 216
	vpternlogq zmm2, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm2, zmm22
	vpermq zmm14, zmm3, 255
	vpaddq zmm22, zmm3, zmm3
	vpaddq zmm22, zmm22, zmm14
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3520]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm3, zmm22
	vpternlogq zmm14, zmm24, zmm30, 216
	vpternlogq zmm3, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm3, zmm22
	vpermq zmm15, zmm4, 255
	vpaddq zmm22, zmm4, zmm4
	vpaddq zmm22, zmm22, zmm15
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3584]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm4, zmm22
	vpternlogq zmm15, zmm24, zmm30, 216
	vpternlogq zmm4, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm4, zmm22
	vpermq zmm16, zmm5, 255
	vpaddq zmm22, zmm5, zmm5
	vpaddq zmm22, zmm22, zmm16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3648]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm5, zmm22
	vpternlogq zmm16, zmm24, zmm30, 216
	vpternlogq zmm5, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm5, zmm22
	vpermq zmm17, zmm6, 255
	vpaddq zmm22, zmm6, zmm6
	vpaddq zmm22, zmm22, zmm17
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3712]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm6, zmm22
	vpternlogq zmm17, zmm24, zmm30, 216
	vpternlogq zmm6, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm6, zmm22
	vpermq zmm18, zmm7, 255
	vpaddq zmm22, zmm7, zmm7
	vpaddq zmm22, zmm22, zmm18
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3776]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm7, zmm22
	vpternlogq zmm18, zmm24, zmm30, 216
	vpternlogq zmm7, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm7, zmm22
	vpermq zmm19, zmm8, 255
	vpaddq zmm22, zmm8, zmm8
	vpaddq zmm22, zmm22, zmm19
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3840]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm8, zmm22
	vpternlogq zmm19, zmm24, zmm30, 216
	vpternlogq zmm8, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm8, zmm22
	vpermq zmm20, zmm9, 255
	vpaddq zmm22, zmm9, zmm9
	vpaddq zmm22, zmm22, zmm20
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3904]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm9, zmm22
	vpternlogq zmm20, zmm24, zmm30, 216
	vpternlogq zmm9, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm9, zmm22
	vpermq zmm21, zmm10, 255
	vpaddq zmm22, zmm10, zmm10
	vpaddq zmm22, zmm22, zmm21
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3968]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm10, zmm22
	vpternlogq zmm21, zmm24, zmm30, 216
	vpternlogq zmm10, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm10, zmm22
	call {vg_p521_mul8_ifma}
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+240]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm0, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm0, 255
	vpsubq zmm24, zmm0, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4032]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm23
	vpternlogq zmm22, zmm0, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm1, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm1, 255
	vpsubq zmm24, zmm1, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4096]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm23
	vpternlogq zmm22, zmm1, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm2, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm2, 255
	vpsubq zmm24, zmm2, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4160]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm23
	vpternlogq zmm22, zmm2, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm3, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm3, 255
	vpsubq zmm24, zmm3, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4224]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm23
	vpternlogq zmm22, zmm3, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm4, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm4, 255
	vpsubq zmm24, zmm4, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4288]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm23
	vpternlogq zmm22, zmm4, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm5, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm5, 255
	vpsubq zmm24, zmm5, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4352]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm23
	vpternlogq zmm22, zmm5, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm6, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm6, 255
	vpsubq zmm24, zmm6, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4416]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm23
	vpternlogq zmm22, zmm6, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm7, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm7, 255
	vpsubq zmm24, zmm7, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm23
	vpternlogq zmm22, zmm7, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm8, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm8, 255
	vpsubq zmm24, zmm8, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm23
	vpternlogq zmm22, zmm8, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm9, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm9, 255
	vpsubq zmm24, zmm9, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm23
	vpternlogq zmm22, zmm9, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm10, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm10, 255
	vpsubq zmm24, zmm10, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm23
	vpternlogq zmm22, zmm10, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	cmp rbx, 70
	jb 223f
	jmp 224f
223:
	vmovdqu64 ymm0, YMMWORD PTR [rdi+7808]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+7840]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+7872]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+7904]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+7936]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+7968]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+8000]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+8032]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+8064]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+8096]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+8128]
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	add rbx, 10
	call {vg_p521_hcomb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 10
224:
	add rbx, 1
	cmp rbx, 72
	jne 220b
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vextracti64x4 YMMWORD PTR [rdi+4032], zmm0, 1
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vextracti64x4 YMMWORD PTR [rdi+4064], zmm1, 1
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vextracti64x4 YMMWORD PTR [rdi+4096], zmm2, 1
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vextracti64x4 YMMWORD PTR [rdi+4128], zmm3, 1
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vextracti64x4 YMMWORD PTR [rdi+4160], zmm4, 1
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vextracti64x4 YMMWORD PTR [rdi+4192], zmm5, 1
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vextracti64x4 YMMWORD PTR [rdi+4224], zmm6, 1
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vextracti64x4 YMMWORD PTR [rdi+4256], zmm7, 1
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vextracti64x4 YMMWORD PTR [rdi+4288], zmm8, 1
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vextracti64x4 YMMWORD PTR [rdi+4320], zmm9, 1
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vextracti64x4 YMMWORD PTR [rdi+4352], zmm10, 1
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpermq ymm11, ymm22, 68
	vpermq ymm23, ymm0, 68
	vpternlogq ymm11, ymm23, ymm31, 216
	vpermq ymm0, ymm0, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm0, ymm22, ymm31, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpermq ymm12, ymm22, 68
	vpermq ymm23, ymm1, 68
	vpternlogq ymm12, ymm23, ymm31, 216
	vpermq ymm1, ymm1, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm1, ymm22, ymm31, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpermq ymm13, ymm22, 68
	vpermq ymm23, ymm2, 68
	vpternlogq ymm13, ymm23, ymm31, 216
	vpermq ymm2, ymm2, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm2, ymm22, ymm31, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpermq ymm14, ymm22, 68
	vpermq ymm23, ymm3, 68
	vpternlogq ymm14, ymm23, ymm31, 216
	vpermq ymm3, ymm3, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm3, ymm22, ymm31, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpermq ymm15, ymm22, 68
	vpermq ymm23, ymm4, 68
	vpternlogq ymm15, ymm23, ymm31, 216
	vpermq ymm4, ymm4, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm4, ymm22, ymm31, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpermq ymm16, ymm22, 68
	vpermq ymm23, ymm5, 68
	vpternlogq ymm16, ymm23, ymm31, 216
	vpermq ymm5, ymm5, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm5, ymm22, ymm31, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpermq ymm17, ymm22, 68
	vpermq ymm23, ymm6, 68
	vpternlogq ymm17, ymm23, ymm31, 216
	vpermq ymm6, ymm6, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm6, ymm22, ymm31, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpermq ymm18, ymm22, 68
	vpermq ymm23, ymm7, 68
	vpternlogq ymm18, ymm23, ymm31, 216
	vpermq ymm7, ymm7, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm7, ymm22, ymm31, 216
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpermq ymm19, ymm22, 68
	vpermq ymm23, ymm8, 68
	vpternlogq ymm19, ymm23, ymm31, 216
	vpermq ymm8, ymm8, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm8, ymm22, ymm31, 216
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpermq ymm20, ymm22, 68
	vpermq ymm23, ymm9, 68
	vpternlogq ymm20, ymm23, ymm31, 216
	vpermq ymm9, ymm9, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm9, ymm22, ymm31, 216
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpermq ymm21, ymm22, 68
	vpermq ymm23, ymm10, 68
	vpternlogq ymm21, ymm23, ymm31, 216
	vpermq ymm10, ymm10, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm10, ymm22, ymm31, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpermq ymm22, ymm0, 238
	vpsubq ymm0, ymm22, ymm0
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm11, ymm0
	vpternlogq ymm11, ymm23, ymm31, 216
	vpternlogq ymm0, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpermq ymm22, ymm1, 238
	vpsubq ymm1, ymm22, ymm1
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm12, ymm1
	vpternlogq ymm12, ymm23, ymm31, 216
	vpternlogq ymm1, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpermq ymm22, ymm2, 238
	vpsubq ymm2, ymm22, ymm2
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm13, ymm2
	vpternlogq ymm13, ymm23, ymm31, 216
	vpternlogq ymm2, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpermq ymm22, ymm3, 238
	vpsubq ymm3, ymm22, ymm3
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm14, ymm3
	vpternlogq ymm14, ymm23, ymm31, 216
	vpternlogq ymm3, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpermq ymm22, ymm4, 238
	vpsubq ymm4, ymm22, ymm4
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm15, ymm4
	vpternlogq ymm15, ymm23, ymm31, 216
	vpternlogq ymm4, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpermq ymm22, ymm5, 238
	vpsubq ymm5, ymm22, ymm5
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm16, ymm5
	vpternlogq ymm16, ymm23, ymm31, 216
	vpternlogq ymm5, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpermq ymm22, ymm6, 238
	vpsubq ymm6, ymm22, ymm6
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm17, ymm6
	vpternlogq ymm17, ymm23, ymm31, 216
	vpternlogq ymm6, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpermq ymm22, ymm7, 238
	vpsubq ymm7, ymm22, ymm7
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm18, ymm7
	vpternlogq ymm18, ymm23, ymm31, 216
	vpternlogq ymm7, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpermq ymm22, ymm8, 238
	vpsubq ymm8, ymm22, ymm8
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm19, ymm8
	vpternlogq ymm19, ymm23, ymm31, 216
	vpternlogq ymm8, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpermq ymm22, ymm9, 238
	vpsubq ymm9, ymm22, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm20, ymm9
	vpternlogq ymm20, ymm23, ymm31, 216
	vpternlogq ymm9, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vpermq ymm22, ymm10, 238
	vpsubq ymm10, ymm22, ymm10
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm21, ymm10
	vpternlogq ymm21, ymm23, ymm31, 216
	vpternlogq ymm10, ymm22, ymm31, 216
	call {vg_p521_mul4_ifma}
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm22, ymm0, 0
	vpternlogq ymm22, ymm11, ymm30, 216
	vmovdqa64 ymm11, ymm22
	vpermq ymm0, ymm0, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3328]
	vpternlogq ymm0, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4384]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm0, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm22, ymm1, 0
	vpternlogq ymm22, ymm12, ymm30, 216
	vmovdqa64 ymm12, ymm22
	vpermq ymm1, ymm1, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3360]
	vpternlogq ymm1, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4416]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm1, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm22, ymm2, 0
	vpternlogq ymm22, ymm13, ymm30, 216
	vmovdqa64 ymm13, ymm22
	vpermq ymm2, ymm2, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3392]
	vpternlogq ymm2, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4448]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm2, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm22, ymm3, 0
	vpternlogq ymm22, ymm14, ymm30, 216
	vmovdqa64 ymm14, ymm22
	vpermq ymm3, ymm3, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3424]
	vpternlogq ymm3, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4480]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm3, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm22, ymm4, 0
	vpternlogq ymm22, ymm15, ymm30, 216
	vmovdqa64 ymm15, ymm22
	vpermq ymm4, ymm4, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3456]
	vpternlogq ymm4, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4512]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm4, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm22, ymm5, 0
	vpternlogq ymm22, ymm16, ymm30, 216
	vmovdqa64 ymm16, ymm22
	vpermq ymm5, ymm5, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3488]
	vpternlogq ymm5, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4544]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm5, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm22, ymm6, 0
	vpternlogq ymm22, ymm17, ymm30, 216
	vmovdqa64 ymm17, ymm22
	vpermq ymm6, ymm6, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3520]
	vpternlogq ymm6, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4576]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm6, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm22, ymm7, 0
	vpternlogq ymm22, ymm18, ymm30, 216
	vmovdqa64 ymm18, ymm22
	vpermq ymm7, ymm7, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3552]
	vpternlogq ymm7, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4608]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm7, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm22, ymm8, 0
	vpternlogq ymm22, ymm19, ymm30, 216
	vmovdqa64 ymm19, ymm22
	vpermq ymm8, ymm8, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3584]
	vpternlogq ymm8, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4640]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm8, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm22, ymm9, 0
	vpternlogq ymm22, ymm20, ymm30, 216
	vmovdqa64 ymm20, ymm22
	vpermq ymm9, ymm9, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3616]
	vpternlogq ymm9, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4672]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm9, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vpermq ymm22, ymm10, 0
	vpternlogq ymm22, ymm21, ymm30, 216
	vmovdqa64 ymm21, ymm22
	vpermq ymm10, ymm10, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3648]
	vpternlogq ymm10, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4704]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm10, ymm23, ymm31, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpermq ymm22, ymm0, 85
	vpermq ymm23, ymm0, 170
	vpermq ymm11, ymm0, 0
	vpsubq ymm22, ymm22, ymm11
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm11, ymm23, ymm29, 216
	vpternlogq ymm0, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vpternlogq ymm0, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3680]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm0, ymm23, ymm31, 216
	vpermq ymm22, ymm1, 85
	vpermq ymm23, ymm1, 170
	vpermq ymm12, ymm1, 0
	vpsubq ymm22, ymm22, ymm12
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm12, ymm23, ymm29, 216
	vpternlogq ymm1, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vpternlogq ymm1, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3712]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm1, ymm23, ymm31, 216
	vpermq ymm22, ymm2, 85
	vpermq ymm23, ymm2, 170
	vpermq ymm13, ymm2, 0
	vpsubq ymm22, ymm22, ymm13
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm13, ymm23, ymm29, 216
	vpternlogq ymm2, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vpternlogq ymm2, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3744]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm2, ymm23, ymm31, 216
	vpermq ymm22, ymm3, 85
	vpermq ymm23, ymm3, 170
	vpermq ymm14, ymm3, 0
	vpsubq ymm22, ymm22, ymm14
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm14, ymm23, ymm29, 216
	vpternlogq ymm3, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vpternlogq ymm3, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3776]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm3, ymm23, ymm31, 216
	vpermq ymm22, ymm4, 85
	vpermq ymm23, ymm4, 170
	vpermq ymm15, ymm4, 0
	vpsubq ymm22, ymm22, ymm15
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm15, ymm23, ymm29, 216
	vpternlogq ymm4, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vpternlogq ymm4, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3808]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm4, ymm23, ymm31, 216
	vpermq ymm22, ymm5, 85
	vpermq ymm23, ymm5, 170
	vpermq ymm16, ymm5, 0
	vpsubq ymm22, ymm22, ymm16
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm16, ymm23, ymm29, 216
	vpternlogq ymm5, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vpternlogq ymm5, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3840]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm5, ymm23, ymm31, 216
	vpermq ymm22, ymm6, 85
	vpermq ymm23, ymm6, 170
	vpermq ymm17, ymm6, 0
	vpsubq ymm22, ymm22, ymm17
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm17, ymm23, ymm29, 216
	vpternlogq ymm6, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vpternlogq ymm6, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3872]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm6, ymm23, ymm31, 216
	vpermq ymm22, ymm7, 85
	vpermq ymm23, ymm7, 170
	vpermq ymm18, ymm7, 0
	vpsubq ymm22, ymm22, ymm18
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm18, ymm23, ymm29, 216
	vpternlogq ymm7, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vpternlogq ymm7, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3904]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm7, ymm23, ymm31, 216
	vpermq ymm22, ymm8, 85
	vpermq ymm23, ymm8, 170
	vpermq ymm19, ymm8, 0
	vpsubq ymm22, ymm22, ymm19
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm19, ymm23, ymm29, 216
	vpternlogq ymm8, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vpternlogq ymm8, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3936]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm8, ymm23, ymm31, 216
	vpermq ymm22, ymm9, 85
	vpermq ymm23, ymm9, 170
	vpermq ymm20, ymm9, 0
	vpsubq ymm22, ymm22, ymm20
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm20, ymm23, ymm29, 216
	vpternlogq ymm9, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vpermq ymm9, ymm9, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vpternlogq ymm9, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3968]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm9, ymm23, ymm31, 216
	vpermq ymm22, ymm10, 85
	vpermq ymm23, ymm10, 170
	vpermq ymm21, ymm10, 0
	vpsubq ymm22, ymm22, ymm21
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm21, ymm23, ymm29, 216
	vpternlogq ymm10, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vpternlogq ymm10, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4000]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm10, ymm23, ymm31, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vpermq ymm22, ymm0, 0
	vpsubq ymm22, ymm22, ymm0
	vpermq ymm11, ymm0, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpermq ymm0, ymm23, 255
	vpternlogq ymm11, ymm0, ymm30, 216
	vpternlogq ymm0, ymm23, ymm29, 216
	vpternlogq ymm0, ymm22, ymm30, 216
	vpermq ymm22, ymm1, 0
	vpsubq ymm22, ymm22, ymm1
	vpermq ymm12, ymm1, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpermq ymm1, ymm23, 255
	vpternlogq ymm12, ymm1, ymm30, 216
	vpternlogq ymm1, ymm23, ymm29, 216
	vpternlogq ymm1, ymm22, ymm30, 216
	vpermq ymm22, ymm2, 0
	vpsubq ymm22, ymm22, ymm2
	vpermq ymm13, ymm2, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpermq ymm2, ymm23, 255
	vpternlogq ymm13, ymm2, ymm30, 216
	vpternlogq ymm2, ymm23, ymm29, 216
	vpternlogq ymm2, ymm22, ymm30, 216
	vpermq ymm22, ymm3, 0
	vpsubq ymm22, ymm22, ymm3
	vpermq ymm14, ymm3, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpermq ymm3, ymm23, 255
	vpternlogq ymm14, ymm3, ymm30, 216
	vpternlogq ymm3, ymm23, ymm29, 216
	vpternlogq ymm3, ymm22, ymm30, 216
	vpermq ymm22, ymm4, 0
	vpsubq ymm22, ymm22, ymm4
	vpermq ymm15, ymm4, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpermq ymm4, ymm23, 255
	vpternlogq ymm15, ymm4, ymm30, 216
	vpternlogq ymm4, ymm23, ymm29, 216
	vpternlogq ymm4, ymm22, ymm30, 216
	vpermq ymm22, ymm5, 0
	vpsubq ymm22, ymm22, ymm5
	vpermq ymm16, ymm5, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpermq ymm5, ymm23, 255
	vpternlogq ymm16, ymm5, ymm30, 216
	vpternlogq ymm5, ymm23, ymm29, 216
	vpternlogq ymm5, ymm22, ymm30, 216
	vpermq ymm22, ymm6, 0
	vpsubq ymm22, ymm22, ymm6
	vpermq ymm17, ymm6, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpermq ymm6, ymm23, 255
	vpternlogq ymm17, ymm6, ymm30, 216
	vpternlogq ymm6, ymm23, ymm29, 216
	vpternlogq ymm6, ymm22, ymm30, 216
	vpermq ymm22, ymm7, 0
	vpsubq ymm22, ymm22, ymm7
	vpermq ymm18, ymm7, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpermq ymm7, ymm23, 255
	vpternlogq ymm18, ymm7, ymm30, 216
	vpternlogq ymm7, ymm23, ymm29, 216
	vpternlogq ymm7, ymm22, ymm30, 216
	vpermq ymm22, ymm8, 0
	vpsubq ymm22, ymm22, ymm8
	vpermq ymm19, ymm8, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpermq ymm8, ymm23, 255
	vpternlogq ymm19, ymm8, ymm30, 216
	vpternlogq ymm8, ymm23, ymm29, 216
	vpternlogq ymm8, ymm22, ymm30, 216
	vpermq ymm22, ymm9, 0
	vpsubq ymm22, ymm22, ymm9
	vpermq ymm20, ymm9, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpermq ymm9, ymm23, 255
	vpternlogq ymm20, ymm9, ymm30, 216
	vpternlogq ymm9, ymm23, ymm29, 216
	vpternlogq ymm9, ymm22, ymm30, 216
	vpermq ymm22, ymm10, 0
	vpsubq ymm22, ymm22, ymm10
	vpermq ymm21, ymm10, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpermq ymm10, ymm23, 255
	vpternlogq ymm21, ymm10, ymm30, 216
	vpternlogq ymm10, ymm23, ymm29, 216
	vpternlogq ymm10, ymm22, ymm30, 216
	call {vg_p521_mul4_ifma}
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
	mov rbx, QWORD PTR [rdi+2152]
	mov rbp, QWORD PTR [rdi+2160]
	mov r12, QWORD PTR [rdi+2168]
	mov r13, QWORD PTR [rdi+2176]
	mov r14, QWORD PTR [rdi+2184]
	mov r15, QWORD PTR [rdi+2192]
	ret
	.p2align 6
