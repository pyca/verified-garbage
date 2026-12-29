// The functions of `src/internal/vg_p521_hcomb_dbl_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_dbl_avx2:
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vmovdqu ymm11, YMMWORD PTR [rdi+3904]
	vpermq ymm12, ymm10, 250
	vpermq ymm13, ymm11, 250
	vpblendd ymm12, ymm12, ymm13, 204
	vpermq ymm14, ymm10, 10
	vpermq ymm15, ymm11, 10
	vpblendd ymm14, ymm14, ymm15, 204
	vpaddq ymm9, ymm12, ymm14
	vpsubq ymm0, ymm12, ymm14
	vpblendd ymm0, ymm0, ymm9, 15
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vmovdqu ymm11, YMMWORD PTR [rdi+3936]
	vpermq ymm12, ymm10, 250
	vpermq ymm13, ymm11, 250
	vpblendd ymm12, ymm12, ymm13, 204
	vpermq ymm14, ymm10, 10
	vpermq ymm15, ymm11, 10
	vpblendd ymm14, ymm14, ymm15, 204
	vpaddq ymm9, ymm12, ymm14
	vpsubq ymm1, ymm12, ymm14
	vpblendd ymm1, ymm1, ymm9, 15
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vmovdqu ymm11, YMMWORD PTR [rdi+3968]
	vpermq ymm12, ymm10, 250
	vpermq ymm13, ymm11, 250
	vpblendd ymm12, ymm12, ymm13, 204
	vpermq ymm14, ymm10, 10
	vpermq ymm15, ymm11, 10
	vpblendd ymm14, ymm14, ymm15, 204
	vpaddq ymm9, ymm12, ymm14
	vpsubq ymm2, ymm12, ymm14
	vpblendd ymm2, ymm2, ymm9, 15
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vmovdqu ymm11, YMMWORD PTR [rdi+4000]
	vpermq ymm12, ymm10, 250
	vpermq ymm13, ymm11, 250
	vpblendd ymm12, ymm12, ymm13, 204
	vpermq ymm14, ymm10, 10
	vpermq ymm15, ymm11, 10
	vpblendd ymm14, ymm14, ymm15, 204
	vpaddq ymm9, ymm12, ymm14
	vpsubq ymm3, ymm12, ymm14
	vpblendd ymm3, ymm3, ymm9, 15
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vmovdqu ymm11, YMMWORD PTR [rdi+4032]
	vpermq ymm12, ymm10, 250
	vpermq ymm13, ymm11, 250
	vpblendd ymm12, ymm12, ymm13, 204
	vpermq ymm14, ymm10, 10
	vpermq ymm15, ymm11, 10
	vpblendd ymm14, ymm14, ymm15, 204
	vpaddq ymm9, ymm12, ymm14
	vpsubq ymm4, ymm12, ymm14
	vpblendd ymm4, ymm4, ymm9, 15
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vmovdqu ymm11, YMMWORD PTR [rdi+4064]
	vpermq ymm12, ymm10, 250
	vpermq ymm13, ymm11, 250
	vpblendd ymm12, ymm12, ymm13, 204
	vpermq ymm14, ymm10, 10
	vpermq ymm15, ymm11, 10
	vpblendd ymm14, ymm14, ymm15, 204
	vpaddq ymm9, ymm12, ymm14
	vpsubq ymm5, ymm12, ymm14
	vpblendd ymm5, ymm5, ymm9, 15
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vmovdqu ymm11, YMMWORD PTR [rdi+4096]
	vpermq ymm12, ymm10, 250
	vpermq ymm13, ymm11, 250
	vpblendd ymm12, ymm12, ymm13, 204
	vpermq ymm14, ymm10, 10
	vpermq ymm15, ymm11, 10
	vpblendd ymm14, ymm14, ymm15, 204
	vpaddq ymm9, ymm12, ymm14
	vpsubq ymm6, ymm12, ymm14
	vpblendd ymm6, ymm6, ymm9, 15
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vmovdqu ymm11, YMMWORD PTR [rdi+4128]
	vpermq ymm12, ymm10, 250
	vpermq ymm13, ymm11, 250
	vpblendd ymm12, ymm12, ymm13, 204
	vpermq ymm14, ymm10, 10
	vpermq ymm15, ymm11, 10
	vpblendd ymm14, ymm14, ymm15, 204
	vpaddq ymm9, ymm12, ymm14
	vpsubq ymm7, ymm12, ymm14
	vpblendd ymm7, ymm7, ymm9, 15
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vmovdqu ymm11, YMMWORD PTR [rdi+4160]
	vpermq ymm12, ymm10, 250
	vpermq ymm13, ymm11, 250
	vpblendd ymm12, ymm12, ymm13, 204
	vpermq ymm14, ymm10, 10
	vpermq ymm15, ymm11, 10
	vpblendd ymm14, ymm14, ymm15, 204
	vpaddq ymm9, ymm12, ymm14
	vpsubq ymm8, ymm12, ymm14
	vpblendd ymm8, ymm8, ymm9, 15
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+5888], ymm0
	vpermq ymm9, ymm0, 68
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vmovdqu ymm11, YMMWORD PTR [rdi+3904]
	vpermq ymm0, ymm10, 175
	vpermq ymm13, ymm11, 175
	vpblendd ymm0, ymm0, ymm13, 204
	vpaddq ymm14, ymm0, ymm0
	vpblendd ymm0, ymm0, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+5920], ymm1
	vpermq ymm9, ymm1, 68
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vmovdqu ymm11, YMMWORD PTR [rdi+3936]
	vpermq ymm1, ymm10, 175
	vpermq ymm13, ymm11, 175
	vpblendd ymm1, ymm1, ymm13, 204
	vpaddq ymm14, ymm1, ymm1
	vpblendd ymm1, ymm1, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu YMMWORD PTR [rdi+5952], ymm2
	vpermq ymm9, ymm2, 68
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vmovdqu ymm11, YMMWORD PTR [rdi+3968]
	vpermq ymm2, ymm10, 175
	vpermq ymm13, ymm11, 175
	vpblendd ymm2, ymm2, ymm13, 204
	vpaddq ymm14, ymm2, ymm2
	vpblendd ymm2, ymm2, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+5984], ymm3
	vpermq ymm9, ymm3, 68
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vmovdqu ymm11, YMMWORD PTR [rdi+4000]
	vpermq ymm3, ymm10, 175
	vpermq ymm13, ymm11, 175
	vpblendd ymm3, ymm3, ymm13, 204
	vpaddq ymm14, ymm3, ymm3
	vpblendd ymm3, ymm3, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu YMMWORD PTR [rdi+6016], ymm4
	vpermq ymm9, ymm4, 68
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vmovdqu ymm11, YMMWORD PTR [rdi+4032]
	vpermq ymm4, ymm10, 175
	vpermq ymm13, ymm11, 175
	vpblendd ymm4, ymm4, ymm13, 204
	vpaddq ymm14, ymm4, ymm4
	vpblendd ymm4, ymm4, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+6048], ymm5
	vpermq ymm9, ymm5, 68
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vmovdqu ymm11, YMMWORD PTR [rdi+4064]
	vpermq ymm5, ymm10, 175
	vpermq ymm13, ymm11, 175
	vpblendd ymm5, ymm5, ymm13, 204
	vpaddq ymm14, ymm5, ymm5
	vpblendd ymm5, ymm5, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu YMMWORD PTR [rdi+6080], ymm6
	vpermq ymm9, ymm6, 68
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vmovdqu ymm11, YMMWORD PTR [rdi+4096]
	vpermq ymm6, ymm10, 175
	vpermq ymm13, ymm11, 175
	vpblendd ymm6, ymm6, ymm13, 204
	vpaddq ymm14, ymm6, ymm6
	vpblendd ymm6, ymm6, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+6112], ymm7
	vpermq ymm9, ymm7, 68
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vmovdqu ymm11, YMMWORD PTR [rdi+4128]
	vpermq ymm7, ymm10, 175
	vpermq ymm13, ymm11, 175
	vpblendd ymm7, ymm7, ymm13, 204
	vpaddq ymm14, ymm7, ymm7
	vpblendd ymm7, ymm7, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu YMMWORD PTR [rdi+6144], ymm8
	vpermq ymm9, ymm8, 68
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vmovdqu ymm11, YMMWORD PTR [rdi+4160]
	vpermq ymm8, ymm10, 175
	vpermq ymm13, ymm11, 175
	vpblendd ymm8, ymm8, ymm13, 204
	vpaddq ymm14, ymm8, ymm8
	vpblendd ymm8, ymm8, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+6176], ymm0
	vmovdqu ymm10, YMMWORD PTR [rdi+5888]
	vpermq ymm9, ymm10, 78
	vpaddq ymm12, ymm9, ymm9
	vpaddq ymm12, ymm12, ymm9
	vmovdqu YMMWORD PTR [rdi+3328], ymm12
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3616]
	vmovdqu ymm14, YMMWORD PTR [rdi+3904]
	vpermq ymm0, ymm13, 0
	vpermq ymm14, ymm14, 0
	vpblendd ymm0, ymm0, ymm14, 204
	vpblendd ymm0, ymm0, ymm12, 15
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+6208], ymm1
	vmovdqu ymm10, YMMWORD PTR [rdi+5920]
	vpermq ymm9, ymm10, 78
	vpaddq ymm12, ymm9, ymm9
	vpaddq ymm12, ymm12, ymm9
	vmovdqu YMMWORD PTR [rdi+3360], ymm12
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3648]
	vmovdqu ymm14, YMMWORD PTR [rdi+3936]
	vpermq ymm1, ymm13, 0
	vpermq ymm14, ymm14, 0
	vpblendd ymm1, ymm1, ymm14, 204
	vpblendd ymm1, ymm1, ymm12, 15
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu YMMWORD PTR [rdi+6240], ymm2
	vmovdqu ymm10, YMMWORD PTR [rdi+5952]
	vpermq ymm9, ymm10, 78
	vpaddq ymm12, ymm9, ymm9
	vpaddq ymm12, ymm12, ymm9
	vmovdqu YMMWORD PTR [rdi+3392], ymm12
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3680]
	vmovdqu ymm14, YMMWORD PTR [rdi+3968]
	vpermq ymm2, ymm13, 0
	vpermq ymm14, ymm14, 0
	vpblendd ymm2, ymm2, ymm14, 204
	vpblendd ymm2, ymm2, ymm12, 15
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+6272], ymm3
	vmovdqu ymm10, YMMWORD PTR [rdi+5984]
	vpermq ymm9, ymm10, 78
	vpaddq ymm12, ymm9, ymm9
	vpaddq ymm12, ymm12, ymm9
	vmovdqu YMMWORD PTR [rdi+3424], ymm12
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3712]
	vmovdqu ymm14, YMMWORD PTR [rdi+4000]
	vpermq ymm3, ymm13, 0
	vpermq ymm14, ymm14, 0
	vpblendd ymm3, ymm3, ymm14, 204
	vpblendd ymm3, ymm3, ymm12, 15
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu YMMWORD PTR [rdi+6304], ymm4
	vmovdqu ymm10, YMMWORD PTR [rdi+6016]
	vpermq ymm9, ymm10, 78
	vpaddq ymm12, ymm9, ymm9
	vpaddq ymm12, ymm12, ymm9
	vmovdqu YMMWORD PTR [rdi+3456], ymm12
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3744]
	vmovdqu ymm14, YMMWORD PTR [rdi+4032]
	vpermq ymm4, ymm13, 0
	vpermq ymm14, ymm14, 0
	vpblendd ymm4, ymm4, ymm14, 204
	vpblendd ymm4, ymm4, ymm12, 15
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+6336], ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+6048]
	vpermq ymm9, ymm10, 78
	vpaddq ymm12, ymm9, ymm9
	vpaddq ymm12, ymm12, ymm9
	vmovdqu YMMWORD PTR [rdi+3488], ymm12
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3776]
	vmovdqu ymm14, YMMWORD PTR [rdi+4064]
	vpermq ymm5, ymm13, 0
	vpermq ymm14, ymm14, 0
	vpblendd ymm5, ymm5, ymm14, 204
	vpblendd ymm5, ymm5, ymm12, 15
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu YMMWORD PTR [rdi+6368], ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+6080]
	vpermq ymm9, ymm10, 78
	vpaddq ymm12, ymm9, ymm9
	vpaddq ymm12, ymm12, ymm9
	vmovdqu YMMWORD PTR [rdi+3520], ymm12
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3808]
	vmovdqu ymm14, YMMWORD PTR [rdi+4096]
	vpermq ymm6, ymm13, 0
	vpermq ymm14, ymm14, 0
	vpblendd ymm6, ymm6, ymm14, 204
	vpblendd ymm6, ymm6, ymm12, 15
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+6400], ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+6112]
	vpermq ymm9, ymm10, 78
	vpaddq ymm12, ymm9, ymm9
	vpaddq ymm12, ymm12, ymm9
	vmovdqu YMMWORD PTR [rdi+3552], ymm12
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3840]
	vmovdqu ymm14, YMMWORD PTR [rdi+4128]
	vpermq ymm7, ymm13, 0
	vpermq ymm14, ymm14, 0
	vpblendd ymm7, ymm7, ymm14, 204
	vpblendd ymm7, ymm7, ymm12, 15
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu YMMWORD PTR [rdi+6432], ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+6144]
	vpermq ymm9, ymm10, 78
	vpaddq ymm12, ymm9, ymm9
	vpaddq ymm12, ymm12, ymm9
	vmovdqu YMMWORD PTR [rdi+3584], ymm12
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3872]
	vmovdqu ymm14, YMMWORD PTR [rdi+4160]
	vpermq ymm8, ymm13, 0
	vpermq ymm14, ymm14, 0
	vpblendd ymm8, ymm8, ymm14, 204
	vpblendd ymm8, ymm8, ymm12, 15
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+6176]
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm0, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3616]
	vmovdqu ymm14, YMMWORD PTR [rdi+3904]
	vpermq ymm15, ymm13, 85
	vpermq ymm12, ymm14, 85
	vpblendd ymm15, ymm15, ymm12, 204
	vpermq ymm12, ymm0, 170
	vpblendd ymm13, ymm13, ymm12, 3
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3616], ymm13
	vpermq ymm12, ymm0, 255
	vpblendd ymm14, ymm14, ymm12, 3
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3904], ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vpblendd ymm0, ymm0, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+6208]
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm1, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3648]
	vmovdqu ymm14, YMMWORD PTR [rdi+3936]
	vpermq ymm15, ymm13, 85
	vpermq ymm12, ymm14, 85
	vpblendd ymm15, ymm15, ymm12, 204
	vpermq ymm12, ymm1, 170
	vpblendd ymm13, ymm13, ymm12, 3
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3648], ymm13
	vpermq ymm12, ymm1, 255
	vpblendd ymm14, ymm14, ymm12, 3
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3936], ymm14
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vpblendd ymm1, ymm1, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+6240]
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm2, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3680]
	vmovdqu ymm14, YMMWORD PTR [rdi+3968]
	vpermq ymm15, ymm13, 85
	vpermq ymm12, ymm14, 85
	vpblendd ymm15, ymm15, ymm12, 204
	vpermq ymm12, ymm2, 170
	vpblendd ymm13, ymm13, ymm12, 3
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3680], ymm13
	vpermq ymm12, ymm2, 255
	vpblendd ymm14, ymm14, ymm12, 3
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3968], ymm14
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vpblendd ymm2, ymm2, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+6272]
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm3, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3712]
	vmovdqu ymm14, YMMWORD PTR [rdi+4000]
	vpermq ymm15, ymm13, 85
	vpermq ymm12, ymm14, 85
	vpblendd ymm15, ymm15, ymm12, 204
	vpermq ymm12, ymm3, 170
	vpblendd ymm13, ymm13, ymm12, 3
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3712], ymm13
	vpermq ymm12, ymm3, 255
	vpblendd ymm14, ymm14, ymm12, 3
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+4000], ymm14
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vpblendd ymm3, ymm3, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+6304]
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm4, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3744]
	vmovdqu ymm14, YMMWORD PTR [rdi+4032]
	vpermq ymm15, ymm13, 85
	vpermq ymm12, ymm14, 85
	vpblendd ymm15, ymm15, ymm12, 204
	vpermq ymm12, ymm4, 170
	vpblendd ymm13, ymm13, ymm12, 3
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3744], ymm13
	vpermq ymm12, ymm4, 255
	vpblendd ymm14, ymm14, ymm12, 3
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+4032], ymm14
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vpblendd ymm4, ymm4, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+6336]
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm5, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3776]
	vmovdqu ymm14, YMMWORD PTR [rdi+4064]
	vpermq ymm15, ymm13, 85
	vpermq ymm12, ymm14, 85
	vpblendd ymm15, ymm15, ymm12, 204
	vpermq ymm12, ymm5, 170
	vpblendd ymm13, ymm13, ymm12, 3
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3776], ymm13
	vpermq ymm12, ymm5, 255
	vpblendd ymm14, ymm14, ymm12, 3
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+4064], ymm14
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vpblendd ymm5, ymm5, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+6368]
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm6, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3808]
	vmovdqu ymm14, YMMWORD PTR [rdi+4096]
	vpermq ymm15, ymm13, 85
	vpermq ymm12, ymm14, 85
	vpblendd ymm15, ymm15, ymm12, 204
	vpermq ymm12, ymm6, 170
	vpblendd ymm13, ymm13, ymm12, 3
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3808], ymm13
	vpermq ymm12, ymm6, 255
	vpblendd ymm14, ymm14, ymm12, 3
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+4096], ymm14
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vpblendd ymm6, ymm6, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+6400]
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm7, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3840]
	vmovdqu ymm14, YMMWORD PTR [rdi+4128]
	vpermq ymm15, ymm13, 85
	vpermq ymm12, ymm14, 85
	vpblendd ymm15, ymm15, ymm12, 204
	vpermq ymm12, ymm7, 170
	vpblendd ymm13, ymm13, ymm12, 3
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3840], ymm13
	vpermq ymm12, ymm7, 255
	vpblendd ymm14, ymm14, ymm12, 3
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+4128], ymm14
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vpblendd ymm7, ymm7, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+6432]
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm8, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm9, ymm9, ymm12, 15
	vmovdqu ymm13, YMMWORD PTR [rdi+3872]
	vmovdqu ymm14, YMMWORD PTR [rdi+4160]
	vpermq ymm15, ymm13, 85
	vpermq ymm12, ymm14, 85
	vpblendd ymm15, ymm15, ymm12, 204
	vpermq ymm12, ymm8, 170
	vpblendd ymm13, ymm13, ymm12, 3
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+3872], ymm13
	vpermq ymm12, ymm8, 255
	vpblendd ymm14, ymm14, ymm12, 3
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+4160], ymm14
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	vpblendd ymm8, ymm8, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+5888], ymm0
	vmovdqu ymm10, YMMWORD PTR [rdi+6176]
	vpermq ymm9, ymm10, 238
	vmovdqu ymm11, YMMWORD PTR [rdi+3616]
	vmovdqu ymm12, YMMWORD PTR [rdi+3904]
	vpermq ymm0, ymm11, 170
	vpermq ymm12, ymm12, 170
	vpblendd ymm0, ymm0, ymm12, 204
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+5920], ymm1
	vmovdqu ymm10, YMMWORD PTR [rdi+6208]
	vpermq ymm9, ymm10, 238
	vmovdqu ymm11, YMMWORD PTR [rdi+3648]
	vmovdqu ymm12, YMMWORD PTR [rdi+3936]
	vpermq ymm1, ymm11, 170
	vpermq ymm12, ymm12, 170
	vpblendd ymm1, ymm1, ymm12, 204
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu YMMWORD PTR [rdi+5952], ymm2
	vmovdqu ymm10, YMMWORD PTR [rdi+6240]
	vpermq ymm9, ymm10, 238
	vmovdqu ymm11, YMMWORD PTR [rdi+3680]
	vmovdqu ymm12, YMMWORD PTR [rdi+3968]
	vpermq ymm2, ymm11, 170
	vpermq ymm12, ymm12, 170
	vpblendd ymm2, ymm2, ymm12, 204
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+5984], ymm3
	vmovdqu ymm10, YMMWORD PTR [rdi+6272]
	vpermq ymm9, ymm10, 238
	vmovdqu ymm11, YMMWORD PTR [rdi+3712]
	vmovdqu ymm12, YMMWORD PTR [rdi+4000]
	vpermq ymm3, ymm11, 170
	vpermq ymm12, ymm12, 170
	vpblendd ymm3, ymm3, ymm12, 204
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu YMMWORD PTR [rdi+6016], ymm4
	vmovdqu ymm10, YMMWORD PTR [rdi+6304]
	vpermq ymm9, ymm10, 238
	vmovdqu ymm11, YMMWORD PTR [rdi+3744]
	vmovdqu ymm12, YMMWORD PTR [rdi+4032]
	vpermq ymm4, ymm11, 170
	vpermq ymm12, ymm12, 170
	vpblendd ymm4, ymm4, ymm12, 204
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+6048], ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+6336]
	vpermq ymm9, ymm10, 238
	vmovdqu ymm11, YMMWORD PTR [rdi+3776]
	vmovdqu ymm12, YMMWORD PTR [rdi+4064]
	vpermq ymm5, ymm11, 170
	vpermq ymm12, ymm12, 170
	vpblendd ymm5, ymm5, ymm12, 204
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu YMMWORD PTR [rdi+6080], ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+6368]
	vpermq ymm9, ymm10, 238
	vmovdqu ymm11, YMMWORD PTR [rdi+3808]
	vmovdqu ymm12, YMMWORD PTR [rdi+4096]
	vpermq ymm6, ymm11, 170
	vpermq ymm12, ymm12, 170
	vpblendd ymm6, ymm6, ymm12, 204
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+6112], ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+6400]
	vpermq ymm9, ymm10, 238
	vmovdqu ymm11, YMMWORD PTR [rdi+3840]
	vmovdqu ymm12, YMMWORD PTR [rdi+4128]
	vpermq ymm7, ymm11, 170
	vpermq ymm12, ymm12, 170
	vpblendd ymm7, ymm7, ymm12, 204
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu YMMWORD PTR [rdi+6144], ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+6432]
	vpermq ymm9, ymm10, 238
	vmovdqu ymm11, YMMWORD PTR [rdi+3872]
	vmovdqu ymm12, YMMWORD PTR [rdi+4160]
	vpermq ymm8, ymm11, 170
	vpermq ymm12, ymm12, 170
	vpblendd ymm8, ymm8, ymm12, 204
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+5888]
	vpsubq ymm11, ymm10, ymm0
	vmovdqu ymm13, YMMWORD PTR [rdi+3616]
	vpermq ymm12, ymm10, 170
	vpblendd ymm13, ymm13, ymm12, 12
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3616], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3904]
	vpermq ymm12, ymm10, 255
	vpblendd ymm14, ymm14, ymm12, 12
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3904], ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+5920]
	vpsubq ymm11, ymm10, ymm1
	vmovdqu ymm13, YMMWORD PTR [rdi+3648]
	vpermq ymm12, ymm10, 170
	vpblendd ymm13, ymm13, ymm12, 12
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3648], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3936]
	vpermq ymm12, ymm10, 255
	vpblendd ymm14, ymm14, ymm12, 12
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3936], ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+5952]
	vpsubq ymm11, ymm10, ymm2
	vmovdqu ymm13, YMMWORD PTR [rdi+3680]
	vpermq ymm12, ymm10, 170
	vpblendd ymm13, ymm13, ymm12, 12
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3680], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3968]
	vpermq ymm12, ymm10, 255
	vpblendd ymm14, ymm14, ymm12, 12
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3968], ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+5984]
	vpsubq ymm11, ymm10, ymm3
	vmovdqu ymm13, YMMWORD PTR [rdi+3712]
	vpermq ymm12, ymm10, 170
	vpblendd ymm13, ymm13, ymm12, 12
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3712], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+4000]
	vpermq ymm12, ymm10, 255
	vpblendd ymm14, ymm14, ymm12, 12
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+4000], ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+6016]
	vpsubq ymm11, ymm10, ymm4
	vmovdqu ymm13, YMMWORD PTR [rdi+3744]
	vpermq ymm12, ymm10, 170
	vpblendd ymm13, ymm13, ymm12, 12
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3744], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+4032]
	vpermq ymm12, ymm10, 255
	vpblendd ymm14, ymm14, ymm12, 12
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+4032], ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+6048]
	vpsubq ymm11, ymm10, ymm5
	vmovdqu ymm13, YMMWORD PTR [rdi+3776]
	vpermq ymm12, ymm10, 170
	vpblendd ymm13, ymm13, ymm12, 12
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3776], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+4064]
	vpermq ymm12, ymm10, 255
	vpblendd ymm14, ymm14, ymm12, 12
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+4064], ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+6080]
	vpsubq ymm11, ymm10, ymm6
	vmovdqu ymm13, YMMWORD PTR [rdi+3808]
	vpermq ymm12, ymm10, 170
	vpblendd ymm13, ymm13, ymm12, 12
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3808], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+4096]
	vpermq ymm12, ymm10, 255
	vpblendd ymm14, ymm14, ymm12, 12
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+4096], ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+6112]
	vpsubq ymm11, ymm10, ymm7
	vmovdqu ymm13, YMMWORD PTR [rdi+3840]
	vpermq ymm12, ymm10, 170
	vpblendd ymm13, ymm13, ymm12, 12
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3840], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+4128]
	vpermq ymm12, ymm10, 255
	vpblendd ymm14, ymm14, ymm12, 12
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+4128], ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+6144]
	vpsubq ymm11, ymm10, ymm8
	vmovdqu ymm13, YMMWORD PTR [rdi+3872]
	vpermq ymm12, ymm10, 170
	vpblendd ymm13, ymm13, ymm12, 12
	vpermq ymm12, ymm11, 0
	vpblendd ymm13, ymm13, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+3872], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+4160]
	vpermq ymm12, ymm10, 255
	vpblendd ymm14, ymm14, ymm12, 12
	vpermq ymm12, ymm11, 85
	vpblendd ymm14, ymm14, ymm12, 48
	vmovdqu YMMWORD PTR [rdi+4160], ymm14
	ret
	.p2align 6
