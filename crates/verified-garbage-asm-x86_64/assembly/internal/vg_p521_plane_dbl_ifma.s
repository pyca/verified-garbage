// The functions of `src/internal/vg_p521_plane_dbl_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_plane_dbl_ifma:
	mov eax, 5
	kmovw k6, eax
	vmovdqu64 ymm0, YMMWORD PTR [rdi+7648]
	vpaddq ymm0 {k6}, ymm0, QWORD PTR [rdi+4056]{1to4}
	vpsubq ymm0 {k6}, ymm0, QWORD PTR [rdi+4032]{1to4}
	vpsubq ymm0 {k2}, ymm0, QWORD PTR [rdi+4048]{1to4}
	vpaddq ymm0 {k3}, ymm0, QWORD PTR [rdi+4032]{1to4}
	vpaddq ymm0 {k5}, ymm0, QWORD PTR [rdi+4048]{1to4}
	vmovdqu64 ymm1, YMMWORD PTR [rdi+7680]
	vpaddq ymm1 {k6}, ymm1, QWORD PTR [rdi+4088]{1to4}
	vpsubq ymm1 {k6}, ymm1, QWORD PTR [rdi+4064]{1to4}
	vpsubq ymm1 {k2}, ymm1, QWORD PTR [rdi+4080]{1to4}
	vpaddq ymm1 {k3}, ymm1, QWORD PTR [rdi+4064]{1to4}
	vpaddq ymm1 {k5}, ymm1, QWORD PTR [rdi+4080]{1to4}
	vmovdqu64 ymm2, YMMWORD PTR [rdi+7712]
	vpaddq ymm2 {k6}, ymm2, QWORD PTR [rdi+4120]{1to4}
	vpsubq ymm2 {k6}, ymm2, QWORD PTR [rdi+4096]{1to4}
	vpsubq ymm2 {k2}, ymm2, QWORD PTR [rdi+4112]{1to4}
	vpaddq ymm2 {k3}, ymm2, QWORD PTR [rdi+4096]{1to4}
	vpaddq ymm2 {k5}, ymm2, QWORD PTR [rdi+4112]{1to4}
	vmovdqu64 ymm3, YMMWORD PTR [rdi+7744]
	vpaddq ymm3 {k6}, ymm3, QWORD PTR [rdi+4152]{1to4}
	vpsubq ymm3 {k6}, ymm3, QWORD PTR [rdi+4128]{1to4}
	vpsubq ymm3 {k2}, ymm3, QWORD PTR [rdi+4144]{1to4}
	vpaddq ymm3 {k3}, ymm3, QWORD PTR [rdi+4128]{1to4}
	vpaddq ymm3 {k5}, ymm3, QWORD PTR [rdi+4144]{1to4}
	vmovdqu64 ymm4, YMMWORD PTR [rdi+7776]
	vpaddq ymm4 {k6}, ymm4, QWORD PTR [rdi+4184]{1to4}
	vpsubq ymm4 {k6}, ymm4, QWORD PTR [rdi+4160]{1to4}
	vpsubq ymm4 {k2}, ymm4, QWORD PTR [rdi+4176]{1to4}
	vpaddq ymm4 {k3}, ymm4, QWORD PTR [rdi+4160]{1to4}
	vpaddq ymm4 {k5}, ymm4, QWORD PTR [rdi+4176]{1to4}
	vmovdqu64 ymm5, YMMWORD PTR [rdi+7808]
	vpaddq ymm5 {k6}, ymm5, QWORD PTR [rdi+4216]{1to4}
	vpsubq ymm5 {k6}, ymm5, QWORD PTR [rdi+4192]{1to4}
	vpsubq ymm5 {k2}, ymm5, QWORD PTR [rdi+4208]{1to4}
	vpaddq ymm5 {k3}, ymm5, QWORD PTR [rdi+4192]{1to4}
	vpaddq ymm5 {k5}, ymm5, QWORD PTR [rdi+4208]{1to4}
	vmovdqu64 ymm6, YMMWORD PTR [rdi+7840]
	vpaddq ymm6 {k6}, ymm6, QWORD PTR [rdi+4248]{1to4}
	vpsubq ymm6 {k6}, ymm6, QWORD PTR [rdi+4224]{1to4}
	vpsubq ymm6 {k2}, ymm6, QWORD PTR [rdi+4240]{1to4}
	vpaddq ymm6 {k3}, ymm6, QWORD PTR [rdi+4224]{1to4}
	vpaddq ymm6 {k5}, ymm6, QWORD PTR [rdi+4240]{1to4}
	vmovdqu64 ymm7, YMMWORD PTR [rdi+7872]
	vpaddq ymm7 {k6}, ymm7, QWORD PTR [rdi+4280]{1to4}
	vpsubq ymm7 {k6}, ymm7, QWORD PTR [rdi+4256]{1to4}
	vpsubq ymm7 {k2}, ymm7, QWORD PTR [rdi+4272]{1to4}
	vpaddq ymm7 {k3}, ymm7, QWORD PTR [rdi+4256]{1to4}
	vpaddq ymm7 {k5}, ymm7, QWORD PTR [rdi+4272]{1to4}
	vmovdqu64 ymm8, YMMWORD PTR [rdi+7904]
	vpaddq ymm8 {k6}, ymm8, QWORD PTR [rdi+4312]{1to4}
	vpsubq ymm8 {k6}, ymm8, QWORD PTR [rdi+4288]{1to4}
	vpsubq ymm8 {k2}, ymm8, QWORD PTR [rdi+4304]{1to4}
	vpaddq ymm8 {k3}, ymm8, QWORD PTR [rdi+4288]{1to4}
	vpaddq ymm8 {k5}, ymm8, QWORD PTR [rdi+4304]{1to4}
	vmovdqu64 ymm9, YMMWORD PTR [rdi+7936]
	vpaddq ymm9 {k6}, ymm9, QWORD PTR [rdi+4344]{1to4}
	vpsubq ymm9 {k6}, ymm9, QWORD PTR [rdi+4320]{1to4}
	vpsubq ymm9 {k2}, ymm9, QWORD PTR [rdi+4336]{1to4}
	vpaddq ymm9 {k3}, ymm9, QWORD PTR [rdi+4320]{1to4}
	vpaddq ymm9 {k5}, ymm9, QWORD PTR [rdi+4336]{1to4}
	vmovdqu64 ymm10, YMMWORD PTR [rdi+7968]
	vpaddq ymm10 {k6}, ymm10, QWORD PTR [rdi+4376]{1to4}
	vpsubq ymm10 {k6}, ymm10, QWORD PTR [rdi+4352]{1to4}
	vpsubq ymm10 {k2}, ymm10, QWORD PTR [rdi+4368]{1to4}
	vpaddq ymm10 {k3}, ymm10, QWORD PTR [rdi+4352]{1to4}
	vpaddq ymm10 {k5}, ymm10, QWORD PTR [rdi+4368]{1to4}
	vmovdqu64 ymm28, YMMWORD PTR [r10+448]
	vmovdqu64 ymm29, YMMWORD PTR [r10+160]
	vpsrlq ymm30, ymm0, 48
	vpandq ymm0, ymm0, ymm28
	vpsrlq ymm31, ymm1, 47
	vpandq ymm1, ymm1, ymm29
	vpaddq ymm1, ymm1, ymm30
	vpsrlq ymm30, ymm2, 48
	vpandq ymm2, ymm2, ymm28
	vpaddq ymm2, ymm2, ymm31
	vpsrlq ymm31, ymm3, 47
	vpandq ymm3, ymm3, ymm29
	vpaddq ymm3, ymm3, ymm30
	vpsrlq ymm30, ymm4, 47
	vpandq ymm4, ymm4, ymm29
	vpaddq ymm4, ymm4, ymm31
	vpsrlq ymm31, ymm5, 48
	vpandq ymm5, ymm5, ymm28
	vpaddq ymm5, ymm5, ymm30
	vpsrlq ymm30, ymm6, 47
	vpandq ymm6, ymm6, ymm29
	vpaddq ymm6, ymm6, ymm31
	vpsrlq ymm31, ymm7, 47
	vpandq ymm7, ymm7, ymm29
	vpaddq ymm7, ymm7, ymm30
	vpsrlq ymm30, ymm8, 48
	vpandq ymm8, ymm8, ymm28
	vpaddq ymm8, ymm8, ymm31
	vpsrlq ymm31, ymm9, 47
	vpandq ymm9, ymm9, ymm29
	vpaddq ymm9, ymm9, ymm30
	vpsrlq ymm30, ymm10, 47
	vpandq ymm10, ymm10, ymm29
	vpaddq ymm10, ymm10, ymm31
	vpaddq ymm0, ymm0, ymm30
	vpermq ymm11, ymm0, 224
	vpermq ymm12, ymm1, 224
	vpermq ymm13, ymm2, 224
	vpermq ymm14, ymm3, 224
	vpermq ymm15, ymm4, 224
	vpermq ymm16, ymm5, 224
	vpermq ymm17, ymm6, 224
	vpermq ymm18, ymm7, 224
	vpermq ymm19, ymm8, 224
	vpermq ymm20, ymm9, 224
	vpermq ymm21, ymm10, 224
	call {vg_p521_mulk_ifma}
	vpxorq ymm26, ymm26, ymm26
	vpermq ymm22, ymm0, 85
	vpermq ymm11, ymm0, 170
	vpsubq ymm11, ymm22, ymm11
	vpbroadcastq ymm24, QWORD PTR [rdi+7664]
	vpaddq ymm11, ymm11, ymm24
	vpaddq ymm0 {k3}, ymm26, QWORD PTR [rdi+4040]{1to4}
	vpaddq ymm0 {k4}, ymm11, ymm26
	vpaddq ymm11 {k2}, ymm22, ymm26
	vpermq ymm22, ymm1, 85
	vpermq ymm12, ymm1, 170
	vpsubq ymm12, ymm22, ymm12
	vpbroadcastq ymm24, QWORD PTR [rdi+7696]
	vpaddq ymm12, ymm12, ymm24
	vpaddq ymm1 {k3}, ymm26, QWORD PTR [rdi+4072]{1to4}
	vpaddq ymm1 {k4}, ymm12, ymm26
	vpaddq ymm12 {k2}, ymm22, ymm26
	vpermq ymm22, ymm2, 85
	vpermq ymm13, ymm2, 170
	vpsubq ymm13, ymm22, ymm13
	vpbroadcastq ymm24, QWORD PTR [rdi+7728]
	vpaddq ymm13, ymm13, ymm24
	vpaddq ymm2 {k3}, ymm26, QWORD PTR [rdi+4104]{1to4}
	vpaddq ymm2 {k4}, ymm13, ymm26
	vpaddq ymm13 {k2}, ymm22, ymm26
	vpermq ymm22, ymm3, 85
	vpermq ymm14, ymm3, 170
	vpsubq ymm14, ymm22, ymm14
	vpbroadcastq ymm24, QWORD PTR [rdi+7760]
	vpaddq ymm14, ymm14, ymm24
	vpaddq ymm3 {k3}, ymm26, QWORD PTR [rdi+4136]{1to4}
	vpaddq ymm3 {k4}, ymm14, ymm26
	vpaddq ymm14 {k2}, ymm22, ymm26
	vpermq ymm22, ymm4, 85
	vpermq ymm15, ymm4, 170
	vpsubq ymm15, ymm22, ymm15
	vpbroadcastq ymm24, QWORD PTR [rdi+7792]
	vpaddq ymm15, ymm15, ymm24
	vpaddq ymm4 {k3}, ymm26, QWORD PTR [rdi+4168]{1to4}
	vpaddq ymm4 {k4}, ymm15, ymm26
	vpaddq ymm15 {k2}, ymm22, ymm26
	vpermq ymm22, ymm5, 85
	vpermq ymm16, ymm5, 170
	vpsubq ymm16, ymm22, ymm16
	vpbroadcastq ymm24, QWORD PTR [rdi+7824]
	vpaddq ymm16, ymm16, ymm24
	vpaddq ymm5 {k3}, ymm26, QWORD PTR [rdi+4200]{1to4}
	vpaddq ymm5 {k4}, ymm16, ymm26
	vpaddq ymm16 {k2}, ymm22, ymm26
	vpermq ymm22, ymm6, 85
	vpermq ymm17, ymm6, 170
	vpsubq ymm17, ymm22, ymm17
	vpbroadcastq ymm24, QWORD PTR [rdi+7856]
	vpaddq ymm17, ymm17, ymm24
	vpaddq ymm6 {k3}, ymm26, QWORD PTR [rdi+4232]{1to4}
	vpaddq ymm6 {k4}, ymm17, ymm26
	vpaddq ymm17 {k2}, ymm22, ymm26
	vpermq ymm22, ymm7, 85
	vpermq ymm18, ymm7, 170
	vpsubq ymm18, ymm22, ymm18
	vpbroadcastq ymm24, QWORD PTR [rdi+7888]
	vpaddq ymm18, ymm18, ymm24
	vpaddq ymm7 {k3}, ymm26, QWORD PTR [rdi+4264]{1to4}
	vpaddq ymm7 {k4}, ymm18, ymm26
	vpaddq ymm18 {k2}, ymm22, ymm26
	vpermq ymm22, ymm8, 85
	vpermq ymm19, ymm8, 170
	vpsubq ymm19, ymm22, ymm19
	vpbroadcastq ymm24, QWORD PTR [rdi+7920]
	vpaddq ymm19, ymm19, ymm24
	vpaddq ymm8 {k3}, ymm26, QWORD PTR [rdi+4296]{1to4}
	vpaddq ymm8 {k4}, ymm19, ymm26
	vpaddq ymm19 {k2}, ymm22, ymm26
	vpermq ymm22, ymm9, 85
	vpermq ymm20, ymm9, 170
	vpsubq ymm20, ymm22, ymm20
	vpbroadcastq ymm24, QWORD PTR [rdi+7952]
	vpaddq ymm20, ymm20, ymm24
	vpaddq ymm9 {k3}, ymm26, QWORD PTR [rdi+4328]{1to4}
	vpaddq ymm9 {k4}, ymm20, ymm26
	vpaddq ymm20 {k2}, ymm22, ymm26
	vpermq ymm22, ymm10, 85
	vpermq ymm21, ymm10, 170
	vpsubq ymm21, ymm22, ymm21
	vpbroadcastq ymm24, QWORD PTR [rdi+7984]
	vpaddq ymm21, ymm21, ymm24
	vpaddq ymm10 {k3}, ymm26, QWORD PTR [rdi+4360]{1to4}
	vpaddq ymm10 {k4}, ymm21, ymm26
	vpaddq ymm21 {k2}, ymm22, ymm26
	vmovdqu64 ymm28, YMMWORD PTR [r10+448]
	vmovdqu64 ymm29, YMMWORD PTR [r10+160]
	vpsrlq ymm30, ymm0, 48
	vpandq ymm0, ymm0, ymm28
	vpsrlq ymm31, ymm1, 47
	vpandq ymm1, ymm1, ymm29
	vpaddq ymm1, ymm1, ymm30
	vpsrlq ymm30, ymm2, 48
	vpandq ymm2, ymm2, ymm28
	vpaddq ymm2, ymm2, ymm31
	vpsrlq ymm31, ymm3, 47
	vpandq ymm3, ymm3, ymm29
	vpaddq ymm3, ymm3, ymm30
	vpsrlq ymm30, ymm4, 47
	vpandq ymm4, ymm4, ymm29
	vpaddq ymm4, ymm4, ymm31
	vpsrlq ymm31, ymm5, 48
	vpandq ymm5, ymm5, ymm28
	vpaddq ymm5, ymm5, ymm30
	vpsrlq ymm30, ymm6, 47
	vpandq ymm6, ymm6, ymm29
	vpaddq ymm6, ymm6, ymm31
	vpsrlq ymm31, ymm7, 47
	vpandq ymm7, ymm7, ymm29
	vpaddq ymm7, ymm7, ymm30
	vpsrlq ymm30, ymm8, 48
	vpandq ymm8, ymm8, ymm28
	vpaddq ymm8, ymm8, ymm31
	vpsrlq ymm31, ymm9, 47
	vpandq ymm9, ymm9, ymm29
	vpaddq ymm9, ymm9, ymm30
	vpsrlq ymm30, ymm10, 47
	vpandq ymm10, ymm10, ymm29
	vpaddq ymm10, ymm10, ymm31
	vpaddq ymm0, ymm0, ymm30
	call {vg_p521_mulk_ifma}
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	ret
	.p2align 6
