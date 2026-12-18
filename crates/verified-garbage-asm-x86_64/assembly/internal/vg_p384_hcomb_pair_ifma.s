// The functions of `src/internal/vg_p384_hcomb_pair_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_hcomb_pair_ifma:
	.cfi_startproc
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+3696]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vpbroadcastq ymm0, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3008]
	vinserti64x4 zmm0, zmm0, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3184]
	vpbroadcastq ymm18, QWORD PTR [rdi+3056]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm0, zmm17, zmm29, 216
	vpandq zmm0, zmm0, QWORD PTR [r10+96]{1to8}
	vpxorq zmm0, zmm0, zmm30
	vpsubq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [r11], zmm0
	vpbroadcastq ymm1, QWORD PTR [rdi+3142]
	vpbroadcastq ymm16, QWORD PTR [rdi+3014]
	vinserti64x4 zmm1, zmm1, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3190]
	vpbroadcastq ymm18, QWORD PTR [rdi+3062]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm1, zmm17, zmm29, 216
	vpandq zmm1, zmm1, QWORD PTR [r10+96]{1to8}
	vpxorq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm30
	vmovdqu64 ZMMWORD PTR [r11+64], zmm1
	vpbroadcastq ymm2, QWORD PTR [rdi+3148]
	vpbroadcastq ymm16, QWORD PTR [rdi+3020]
	vinserti64x4 zmm2, zmm2, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3196]
	vpbroadcastq ymm18, QWORD PTR [rdi+3068]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm2, zmm17, zmm29, 216
	vpandq zmm2, zmm2, QWORD PTR [r10+96]{1to8}
	vpxorq zmm2, zmm2, zmm30
	vpsubq zmm2, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [r11+128], zmm2
	vpbroadcastq ymm3, QWORD PTR [rdi+3154]
	vpbroadcastq ymm16, QWORD PTR [rdi+3026]
	vinserti64x4 zmm3, zmm3, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3202]
	vpbroadcastq ymm18, QWORD PTR [rdi+3074]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm3, zmm17, zmm29, 216
	vpandq zmm3, zmm3, QWORD PTR [r10+96]{1to8}
	vpxorq zmm3, zmm3, zmm30
	vpsubq zmm3, zmm3, zmm30
	vmovdqu64 ZMMWORD PTR [r11+192], zmm3
	vpbroadcastq ymm4, QWORD PTR [rdi+3160]
	vpbroadcastq ymm16, QWORD PTR [rdi+3032]
	vinserti64x4 zmm4, zmm4, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3208]
	vpbroadcastq ymm18, QWORD PTR [rdi+3080]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm4, zmm17, zmm29, 216
	vpandq zmm4, zmm4, QWORD PTR [r10+96]{1to8}
	vpxorq zmm4, zmm4, zmm30
	vpsubq zmm4, zmm4, zmm30
	vmovdqu64 ZMMWORD PTR [r11+256], zmm4
	vpbroadcastq ymm5, QWORD PTR [rdi+3166]
	vpbroadcastq ymm16, QWORD PTR [rdi+3038]
	vinserti64x4 zmm5, zmm5, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3214]
	vpbroadcastq ymm18, QWORD PTR [rdi+3086]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm5, zmm17, zmm29, 216
	vpandq zmm5, zmm5, QWORD PTR [r10+96]{1to8}
	vpxorq zmm5, zmm5, zmm30
	vpsubq zmm5, zmm5, zmm30
	vmovdqu64 ZMMWORD PTR [r11+320], zmm5
	vpbroadcastq ymm6, QWORD PTR [rdi+3172]
	vpbroadcastq ymm16, QWORD PTR [rdi+3044]
	vinserti64x4 zmm6, zmm6, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3220]
	vpbroadcastq ymm18, QWORD PTR [rdi+3092]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm6, zmm17, zmm29, 216
	vpandq zmm6, zmm6, QWORD PTR [r10+96]{1to8}
	vpxorq zmm6, zmm6, zmm30
	vpsubq zmm6, zmm6, zmm30
	vmovdqu64 ZMMWORD PTR [r11+384], zmm6
	vpbroadcastq ymm7, QWORD PTR [rdi+3176]
	vpbroadcastq ymm16, QWORD PTR [rdi+3048]
	vinserti64x4 zmm7, zmm7, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3224]
	vpbroadcastq ymm18, QWORD PTR [rdi+3096]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm7, zmm17, zmm29, 216
	vpsrlq zmm7, zmm7, 16
	vpxorq zmm7, zmm7, zmm30
	vpsubq zmm7, zmm7, zmm30
	vmovdqu64 ZMMWORD PTR [r11+448], zmm7
	ret
	.cfi_endproc
	.p2align 6
