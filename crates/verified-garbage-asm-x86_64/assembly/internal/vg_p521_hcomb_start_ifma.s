// The functions of `src/internal/vg_p521_hcomb_start_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_start_ifma:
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
	ret
	.p2align 6
