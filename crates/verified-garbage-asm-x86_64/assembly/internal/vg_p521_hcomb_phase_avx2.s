// The functions of `src/internal/vg_p521_hcomb_phase_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_phase_avx2:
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
	sub rbx, 2
	mov rax, rbx
	or rax, 1
	cmp rax, 43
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
	mov rax, rbx
	or rax, 1
	cmp rax, 43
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
	ret
	.p2align 6
