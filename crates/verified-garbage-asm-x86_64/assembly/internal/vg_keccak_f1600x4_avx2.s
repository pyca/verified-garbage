// The functions of `src/internal/vg_keccak_f1600x4_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_f1600x4_avx2:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpxor ymm0, ymm0, YMMWORD PTR [rdi+160]
	vpxor ymm0, ymm0, YMMWORD PTR [rdi+320]
	vpxor ymm0, ymm0, YMMWORD PTR [rdi+480]
	vpxor ymm0, ymm0, YMMWORD PTR [rdi+640]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+192]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+352]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+512]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+672]
	vmovdqu ymm2, YMMWORD PTR [rdi+64]
	vpxor ymm2, ymm2, YMMWORD PTR [rdi+224]
	vpxor ymm2, ymm2, YMMWORD PTR [rdi+384]
	vpxor ymm2, ymm2, YMMWORD PTR [rdi+544]
	vpxor ymm2, ymm2, YMMWORD PTR [rdi+704]
	vmovdqu ymm3, YMMWORD PTR [rdi+96]
	vpxor ymm3, ymm3, YMMWORD PTR [rdi+256]
	vpxor ymm3, ymm3, YMMWORD PTR [rdi+416]
	vpxor ymm3, ymm3, YMMWORD PTR [rdi+576]
	vpxor ymm3, ymm3, YMMWORD PTR [rdi+736]
	vmovdqu ymm4, YMMWORD PTR [rdi+128]
	vpxor ymm4, ymm4, YMMWORD PTR [rdi+288]
	vpxor ymm4, ymm4, YMMWORD PTR [rdi+448]
	vpxor ymm4, ymm4, YMMWORD PTR [rdi+608]
	vpxor ymm4, ymm4, YMMWORD PTR [rdi+768]
	vmovdqu ymm5, YMMWORD PTR [rdi+640]
	vmovdqu ymm6, YMMWORD PTR [rdi+672]
	vmovdqu ymm7, YMMWORD PTR [rdi+704]
	vmovdqu ymm8, YMMWORD PTR [rdi+736]
	vmovdqu ymm9, YMMWORD PTR [rdi+768]
20:
	vpsrlq ymm12, ymm2, 63
	vpsrlq ymm10, ymm3, 63
	vpaddq ymm11, ymm3, ymm3
	vpaddq ymm14, ymm2, ymm2
	vpxor ymm13, ymm10, ymm1
	vpxor ymm12, ymm12, ymm0
	vpsrlq ymm15, ymm4, 63
	vpsrlq ymm10, ymm1, 63
	vpxor ymm15, ymm15, ymm2
	vpxor ymm13, ymm13, ymm11
	vpxor ymm11, ymm12, ymm14
	vpaddq ymm12, ymm1, ymm1
	vpxor ymm10, ymm10, ymm4
	vpaddq ymm14, ymm4, ymm4
	vpxor ymm4, ymm11, YMMWORD PTR [rdi+192]
	vpsrlq ymm1, ymm0, 63
	vpxor ymm14, ymm15, ymm14
	vpxor ymm15, ymm1, ymm3
	vpxor ymm10, ymm10, ymm12
	vpaddq ymm12, ymm0, ymm0
	vpxor ymm12, ymm15, ymm12
	vpxor ymm15, ymm13, YMMWORD PTR [rdi+384]
	vpxor ymm1, ymm14, YMMWORD PTR [rdi+576]
	vpsllq ymm2, ymm4, 44
	vpxor ymm9, ymm12, ymm9
	vpsrlq ymm3, ymm4, 20
	vpxor ymm4, ymm10, YMMWORD PTR [rdi]
	vpor ymm0, ymm3, ymm2
	vpsrlq ymm3, ymm15, 21
	vpsllq ymm15, ymm15, 43
	vpor ymm15, ymm3, ymm15
	vpxor ymm2, ymm14, YMMWORD PTR [rdi+96]
	vpsllq ymm3, ymm1, 21
	vpsrlq ymm1, ymm1, 43
	vpor ymm1, ymm1, ymm3
	vpsllq ymm3, ymm9, 14
	vpsrlq ymm9, ymm9, 50
	vpor ymm3, ymm9, ymm3
	vpandn ymm9, ymm0, ymm15
	vpxor ymm9, ymm9, ymm4
	vpxor ymm9, ymm9, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rsi], ymm9
	vpandn ymm9, ymm15, ymm1
	vpxor ymm9, ymm9, ymm0
	vmovdqu YMMWORD PTR [rsi+32], ymm9
	vpandn ymm9, ymm1, ymm3
	vpxor ymm15, ymm9, ymm15
	vmovdqu YMMWORD PTR [rsi+64], ymm15
	vpxor ymm15, ymm13, ymm7
	vpandn ymm7, ymm4, ymm0
	vpandn ymm0, ymm3, ymm4
	vpxor ymm9, ymm11, YMMWORD PTR [rdi+512]
	vpxor ymm4, ymm0, ymm1
	vpxor ymm3, ymm7, ymm3
	vpxor ymm7, ymm12, YMMWORD PTR [rdi+288]
	vpsrlq ymm1, ymm15, 3
	vmovdqu YMMWORD PTR [rsi+96], ymm4
	vpsllq ymm15, ymm15, 61
	vpxor ymm0, ymm10, YMMWORD PTR [rdi+320]
	vpor ymm15, ymm1, ymm15
	vmovdqu YMMWORD PTR [rsi+128], ymm3
	vpsllq ymm1, ymm2, 28
	vpsrlq ymm4, ymm2, 36
	vpor ymm1, ymm4, ymm1
	vpsllq ymm3, ymm9, 45
	vpsrlq ymm2, ymm9, 19
	vpor ymm2, ymm2, ymm3
	vpsllq ymm9, ymm0, 3
	vpsrlq ymm0, ymm0, 61
	vpandn ymm4, ymm15, ymm1
	vpor ymm9, ymm0, ymm9
	vpxor ymm3, ymm4, ymm2
	vpsrlq ymm4, ymm7, 44
	vpsllq ymm0, ymm7, 20
	vpor ymm7, ymm4, ymm0
	vmovdqu YMMWORD PTR [rsi+256], ymm3
	vpxor ymm4, ymm14, YMMWORD PTR [rdi+416]
	vpxor ymm0, ymm12, YMMWORD PTR [rdi+608]
	vpandn ymm3, ymm7, ymm9
	vpxor ymm3, ymm3, ymm1
	vmovdqu YMMWORD PTR [rsi+160], ymm3
	vpandn ymm3, ymm9, ymm2
	vpxor ymm3, ymm3, ymm7
	vpandn ymm7, ymm1, ymm7
	vmovdqu YMMWORD PTR [rsi+192], ymm3
	vpandn ymm1, ymm2, ymm15
	vpxor ymm15, ymm7, ymm15
	vpxor ymm5, ymm10, ymm5
	vpxor ymm3, ymm13, YMMWORD PTR [rdi+224]
	vpxor ymm7, ymm1, ymm9
	vmovdqu YMMWORD PTR [rsi+288], ymm15
	vpxor ymm15, ymm11, YMMWORD PTR [rdi+32]
	vpsllq ymm2, ymm0, 8
	vpsrlq ymm0, ymm0, 56
	vmovdqu YMMWORD PTR [rsi+224], ymm7
	vpor ymm1, ymm0, ymm2
	vpsllq ymm7, ymm5, 18
	vpsrlq ymm2, ymm5, 46
	vpor ymm0, ymm2, ymm7
	vpaddq ymm7, ymm15, ymm15
	vpsrlq ymm15, ymm15, 63
	vpsllq ymm9, ymm4, 25
	vpor ymm15, ymm15, ymm7
	vpsrlq ymm5, ymm4, 39
	vpsrlq ymm4, ymm3, 58
	vpandn ymm7, ymm1, ymm0
	vpor ymm5, ymm5, ymm9
	vpsllq ymm9, ymm3, 6
	vpxor ymm3, ymm12, YMMWORD PTR [rdi+128]
	vpor ymm2, ymm4, ymm9
	vpxor ymm9, ymm7, ymm5
	vpxor ymm7, ymm13, YMMWORD PTR [rdi+544]
	vmovdqu YMMWORD PTR [rsi+384], ymm9
	vpxor ymm4, ymm11, YMMWORD PTR [rdi+352]
	vpandn ymm9, ymm2, ymm5
	vpxor ymm9, ymm9, ymm15
	vmovdqu YMMWORD PTR [rsi+320], ymm9
	vpandn ymm5, ymm5, ymm1
	vpxor ymm5, ymm5, ymm2
	vmovdqu YMMWORD PTR [rsi+352], ymm5
	vpxor ymm8, ymm14, ymm8
	vpandn ymm2, ymm15, ymm2
	vpandn ymm15, ymm0, ymm15
	vpxor ymm9, ymm10, YMMWORD PTR [rdi+160]
	vpxor ymm15, ymm15, ymm1
	vpxor ymm0, ymm2, ymm0
	vpsllq ymm2, ymm7, 15
	vpsrlq ymm7, ymm7, 49
	vpor ymm7, ymm7, ymm2
	vmovdqu YMMWORD PTR [rsi+416], ymm15
	vpsrlq ymm15, ymm3, 37
	vpsllq ymm3, ymm3, 27
	vpor ymm15, ymm15, ymm3
	vpsrlq ymm5, ymm8, 8
	vmovdqu YMMWORD PTR [rsi+448], ymm0
	vpsllq ymm8, ymm8, 56
	vpor ymm3, ymm5, ymm8
	vpsrlq ymm5, ymm4, 54
	vpsllq ymm1, ymm4, 10
	vpor ymm8, ymm5, ymm1
	vpsrlq ymm4, ymm9, 28
	vpsllq ymm1, ymm9, 36
	vpandn ymm9, ymm3, ymm15
	vpor ymm1, ymm4, ymm1
	vpxor ymm2, ymm9, ymm7
	vpandn ymm0, ymm7, ymm3
	vpandn ymm5, ymm8, ymm7
	vpxor ymm0, ymm0, ymm8
	vpandn ymm9, ymm1, ymm8
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+64]
	vpxor ymm8, ymm5, ymm1
	vmovdqu YMMWORD PTR [rsi+576], ymm2
	vpandn ymm7, ymm15, ymm1
	vpxor ymm15, ymm9, ymm15
	vpxor ymm4, ymm2, YMMWORD PTR [rsi+96]
	vpxor ymm5, ymm8, YMMWORD PTR [rsi+32]
	vmovdqu YMMWORD PTR [rsi+512], ymm8
	vpxor ymm1, ymm7, ymm3
	vpxor ymm3, ymm0, YMMWORD PTR [rsi+64]
	vpxor ymm9, ymm15, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rsi+544], ymm0
	vpsllq ymm8, ymm13, 62
	vpxor ymm0, ymm4, YMMWORD PTR [rsi+256]
	vpxor ymm5, ymm5, YMMWORD PTR [rsi+192]
	vmovdqu YMMWORD PTR [rsi+608], ymm1
	vpxor ymm2, ymm1, YMMWORD PTR [rsi+128]
	vpxor ymm4, ymm3, YMMWORD PTR [rsi+224]
	vmovdqu YMMWORD PTR [rsi+480], ymm15
	vpxor ymm15, ymm11, ymm6
	vpsrlq ymm11, ymm13, 2
	vpxor ymm10, ymm10, YMMWORD PTR [rdi+480]
	vpsllq ymm13, ymm15, 2
	vpsrlq ymm15, ymm15, 62
	vpor ymm11, ymm11, ymm8
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+448]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+256]
	vpor ymm15, ymm15, ymm13
	vpsrlq ymm13, ymm10, 23
	vpsllq ymm10, ymm10, 41
	vpxor ymm3, ymm4, YMMWORD PTR [rsi+384]
	vpxor ymm8, ymm9, YMMWORD PTR [rsi+160]
	vpsrlq ymm7, ymm14, 9
	vpor ymm13, ymm13, ymm10
	vpsllq ymm10, ymm14, 55
	vpxor ymm14, ymm0, YMMWORD PTR [rsi+416]
	vpsrlq ymm4, ymm12, 25
	vpor ymm10, ymm7, ymm10
	vpsllq ymm12, ymm12, 39
	vpxor ymm6, ymm2, YMMWORD PTR [rsi+288]
	vpor ymm12, ymm4, ymm12
	vpandn ymm4, ymm13, ymm15
	vpxor ymm2, ymm5, YMMWORD PTR [rsi+352]
	vpxor ymm9, ymm8, YMMWORD PTR [rsi+320]
	vpxor ymm7, ymm4, ymm12
	vpandn ymm8, ymm10, ymm12
	vpxor ymm1, ymm6, YMMWORD PTR [rsi+448]
	vpandn ymm12, ymm12, ymm13
	vpxor ymm6, ymm3, ymm7
	vpxor ymm4, ymm12, ymm10
	vpandn ymm10, ymm11, ymm10
	vpxor ymm12, ymm8, ymm11
	vpandn ymm11, ymm15, ymm11
	vpxor ymm15, ymm10, ymm15
	vpxor ymm10, ymm9, ymm12
	vpxor ymm5, ymm2, ymm4
	vpxor ymm13, ymm11, ymm13
	vpsrlq ymm9, ymm6, 63
	vpaddq ymm11, ymm6, ymm6
	vpxor ymm2, ymm1, ymm15
	vpxor ymm14, ymm14, ymm13
	vpxor ymm1, ymm9, ymm10
	vpsrlq ymm3, ymm2, 63
	vpsrlq ymm0, ymm10, 63
	vpxor ymm11, ymm1, ymm11
	vpxor ymm8, ymm3, ymm6
	vpaddq ymm10, ymm10, ymm10
	vpaddq ymm6, ymm14, ymm14
	vpxor ymm3, ymm0, ymm14
	vpsrlq ymm14, ymm14, 63
	vpxor ymm9, ymm11, YMMWORD PTR [rsi+192]
	vpsrlq ymm0, ymm5, 63
	vpxor ymm10, ymm3, ymm10
	vpxor ymm14, ymm14, ymm5
	vpaddq ymm1, ymm5, ymm5
	vpxor ymm5, ymm0, ymm2
	vpxor ymm14, ymm14, ymm6
	vpxor ymm1, ymm5, ymm1
	vpaddq ymm2, ymm2, ymm2
	vpxor ymm15, ymm10, ymm15
	vpxor ymm6, ymm8, ymm2
	vpxor ymm3, ymm14, YMMWORD PTR [rsi+384]
	vpsrlq ymm2, ymm9, 20
	vpsllq ymm9, ymm9, 44
	vpor ymm2, ymm2, ymm9
	vpxor ymm9, ymm6, YMMWORD PTR [rsi+576]
	vpsllq ymm5, ymm15, 14
	vpsrlq ymm15, ymm15, 50
	vpor ymm15, ymm15, ymm5
	vpsrlq ymm8, ymm3, 21
	vpsllq ymm3, ymm3, 43
	vpxor ymm0, ymm1, YMMWORD PTR [rsi]
	vpor ymm8, ymm8, ymm3
	vpxor ymm5, ymm6, YMMWORD PTR [rsi+96]
	vpsllq ymm3, ymm9, 21
	vpsrlq ymm9, ymm9, 43
	vpor ymm3, ymm9, ymm3
	vpandn ymm9, ymm2, ymm8
	vpxor ymm9, ymm9, ymm0
	vpxor ymm9, ymm9, YMMWORD PTR [rdx+32]
	vmovdqu YMMWORD PTR [rdi], ymm9
	vpandn ymm9, ymm8, ymm3
	vpxor ymm9, ymm9, ymm2
	vmovdqu YMMWORD PTR [rdi+32], ymm9
	vpandn ymm9, ymm3, ymm15
	vpxor ymm8, ymm9, ymm8
	vmovdqu YMMWORD PTR [rdi+64], ymm8
	vpxor ymm7, ymm14, ymm7
	vpandn ymm2, ymm0, ymm2
	vpandn ymm0, ymm15, ymm0
	vpxor ymm9, ymm11, YMMWORD PTR [rsi+512]
	vpxor ymm8, ymm0, ymm3
	vpxor ymm15, ymm2, ymm15
	vpxor ymm0, ymm1, YMMWORD PTR [rsi+320]
	vpxor ymm2, ymm10, YMMWORD PTR [rsi+288]
	vmovdqu YMMWORD PTR [rdi+96], ymm8
	vpsllq ymm8, ymm9, 45
	vmovdqu YMMWORD PTR [rdi+128], ymm15
	vpsrlq ymm15, ymm9, 19
	vpsrlq ymm9, ymm2, 44
	vpor ymm15, ymm15, ymm8
	vpsllq ymm8, ymm2, 20
	vpsllq ymm2, ymm0, 3
	vpor ymm8, ymm9, ymm8
	vpsrlq ymm3, ymm0, 61
	vpsrlq ymm0, ymm7, 3
	vpor ymm9, ymm3, ymm2
	vpsllq ymm2, ymm7, 61
	vpsllq ymm3, ymm5, 28
	vpor ymm2, ymm0, ymm2
	vpsrlq ymm0, ymm5, 36
	vpandn ymm7, ymm8, ymm9
	vpor ymm3, ymm0, ymm3
	vpxor ymm5, ymm6, YMMWORD PTR [rsi+416]
	vpxor ymm7, ymm7, ymm3
	vmovdqu YMMWORD PTR [rdi+160], ymm7
	vpxor ymm12, ymm1, ymm12
	vpxor ymm0, ymm11, YMMWORD PTR [rsi+32]
	vpandn ymm7, ymm9, ymm15
	vpxor ymm7, ymm7, ymm8
	vmovdqu YMMWORD PTR [rdi+192], ymm7
	vpandn ymm7, ymm15, ymm2
	vpxor ymm7, ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+224], ymm7
	vpandn ymm7, ymm3, ymm8
	vpandn ymm8, ymm2, ymm3
	vpxor ymm9, ymm14, YMMWORD PTR [rsi+224]
	vpxor ymm15, ymm8, ymm15
	vpxor ymm3, ymm7, ymm2
	vpaddq ymm8, ymm0, ymm0
	vpsrlq ymm2, ymm0, 63
	vpor ymm7, ymm2, ymm8
	vmovdqu YMMWORD PTR [rdi+256], ymm15
	vpxor ymm15, ymm10, YMMWORD PTR [rsi+608]
	vpsrlq ymm2, ymm12, 46
	vpsllq ymm12, ymm12, 18
	vpor ymm12, ymm2, ymm12
	vmovdqu YMMWORD PTR [rdi+288], ymm3
	vpsrlq ymm3, ymm9, 58
	vpsllq ymm8, ymm9, 6
	vpxor ymm2, ymm10, YMMWORD PTR [rsi+128]
	vpor ymm3, ymm3, ymm8
	vpsllq ymm9, ymm15, 8
	vpsrlq ymm15, ymm15, 56
	vpandn ymm0, ymm12, ymm7
	vpor ymm15, ymm15, ymm9
	vpsllq ymm8, ymm5, 25
	vpsrlq ymm5, ymm5, 39
	vpor ymm5, ymm5, ymm8
	vpxor ymm9, ymm0, ymm15
	vpxor ymm8, ymm14, YMMWORD PTR [rsi+544]
	vmovdqu YMMWORD PTR [rdi+416], ymm9
	vpxor ymm9, ymm1, YMMWORD PTR [rsi+160]
	vpandn ymm0, ymm3, ymm5
	vpxor ymm0, ymm0, ymm7
	vmovdqu YMMWORD PTR [rdi+320], ymm0
	vpandn ymm0, ymm5, ymm15
	vpxor ymm0, ymm0, ymm3
	vpandn ymm3, ymm7, ymm3
	vmovdqu YMMWORD PTR [rdi+352], ymm0
	vpxor ymm13, ymm6, ymm13
	vpandn ymm15, ymm15, ymm12
	vpxor ymm12, ymm3, ymm12
	vpxor ymm7, ymm11, YMMWORD PTR [rsi+352]
	vmovdqu YMMWORD PTR [rdi+448], ymm12
	vpxor ymm15, ymm15, ymm5
	vpsllq ymm12, ymm8, 15
	vpsrlq ymm8, ymm8, 49
	vpor ymm12, ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+384], ymm15
	vpsllq ymm15, ymm13, 56
	vpsrlq ymm13, ymm13, 8
	vpor ymm15, ymm13, ymm15
	vpsllq ymm13, ymm9, 36
	vpsrlq ymm0, ymm9, 28
	vpor ymm13, ymm0, ymm13
	vpsrlq ymm9, ymm2, 37
	vpsllq ymm5, ymm2, 27
	vpandn ymm2, ymm12, ymm15
	vpor ymm0, ymm9, ymm5
	vpsllq ymm9, ymm7, 10
	vpsrlq ymm3, ymm7, 54
	vpor ymm7, ymm3, ymm9
	vpandn ymm8, ymm15, ymm0
	vpandn ymm5, ymm0, ymm13
	vpxor ymm15, ymm5, ymm15
	vpxor ymm3, ymm8, ymm12
	vpandn ymm12, ymm7, ymm12
	vpxor ymm5, ymm2, ymm7
	vpandn ymm2, ymm13, ymm7
	vpxor ymm12, ymm12, ymm13
	vpxor ymm13, ymm14, YMMWORD PTR [rsi+64]
	vpxor ymm14, ymm15, YMMWORD PTR [rdi+128]
	vmovdqu YMMWORD PTR [rdi+608], ymm15
	vpxor ymm15, ymm2, ymm0
	vpxor ymm0, ymm3, YMMWORD PTR [rdi+96]
	vmovdqu YMMWORD PTR [rdi+576], ymm3
	vpxor ymm3, ymm5, YMMWORD PTR [rdi+64]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+288]
	vpxor ymm8, ymm12, YMMWORD PTR [rdi+32]
	vmovdqu YMMWORD PTR [rdi+512], ymm12
	vpsllq ymm12, ymm13, 62
	vmovdqu YMMWORD PTR [rdi+544], ymm5
	vpxor ymm9, ymm15, YMMWORD PTR [rdi]
	vpxor ymm7, ymm0, YMMWORD PTR [rdi+256]
	vmovdqu YMMWORD PTR [rdi+480], ymm15
	vpxor ymm11, ymm11, ymm4
	vpxor ymm15, ymm1, YMMWORD PTR [rsi+480]
	vpxor ymm4, ymm6, YMMWORD PTR [rsi+256]
	vpsrlq ymm13, ymm13, 2
	vpxor ymm10, ymm10, YMMWORD PTR [rsi+448]
	vpsllq ymm6, ymm11, 2
	vpor ymm12, ymm13, ymm12
	vpxor ymm13, ymm8, YMMWORD PTR [rdi+192]
	vpxor ymm3, ymm3, YMMWORD PTR [rdi+224]
	vpsrlq ymm8, ymm15, 23
	vpxor ymm0, ymm9, YMMWORD PTR [rdi+160]
	vpsllq ymm15, ymm15, 41
	vpor ymm15, ymm8, ymm15
	vpsrlq ymm1, ymm4, 9
	vpsllq ymm4, ymm4, 55
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+448]
	vpor ymm5, ymm1, ymm4
	vpsrlq ymm11, ymm11, 62
	vpsrlq ymm2, ymm10, 25
	vpxor ymm4, ymm3, YMMWORD PTR [rdi+384]
	vpor ymm11, ymm11, ymm6
	vpsllq ymm10, ymm10, 39
	vpxor ymm0, ymm0, YMMWORD PTR [rdi+320]
	vpxor ymm1, ymm7, YMMWORD PTR [rdi+416]
	vpor ymm10, ymm2, ymm10
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+352]
	vpandn ymm6, ymm11, ymm12
	vpandn ymm2, ymm12, ymm5
	vpxor ymm9, ymm2, ymm11
	vpandn ymm11, ymm15, ymm11
	vpxor ymm8, ymm6, ymm15
	vpandn ymm15, ymm10, ymm15
	vpxor ymm7, ymm11, ymm10
	vpxor ymm6, ymm15, ymm5
	vpandn ymm10, ymm5, ymm10
	vpxor ymm3, ymm1, ymm8
	vpxor ymm1, ymm13, ymm6
	vpxor ymm5, ymm10, ymm12
	vpxor ymm2, ymm4, ymm7
	vpxor ymm4, ymm14, ymm9
	vpxor ymm0, ymm0, ymm5
	add rdx, 64
	cmp rdx, rcx
	jne 20b
	vmovdqu YMMWORD PTR [rdi+640], ymm5
	vmovdqu YMMWORD PTR [rdi+672], ymm6
	vmovdqu YMMWORD PTR [rdi+704], ymm7
	vmovdqu YMMWORD PTR [rdi+736], ymm8
	vmovdqu YMMWORD PTR [rdi+768], ymm9
	ret
	.p2align 6
