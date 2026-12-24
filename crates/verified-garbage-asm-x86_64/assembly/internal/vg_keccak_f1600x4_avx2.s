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
	lea rdx, {VG_KECCAK_RC_X8}
	mov rax, -1536
20:
	vpsrlq ymm13, ymm3, 63
	vpsrlq ymm10, ymm2, 63
	vpaddq ymm14, ymm2, ymm2
	vpaddq ymm11, ymm4, ymm4
	vpxor ymm13, ymm13, ymm1
	vpxor ymm12, ymm10, ymm0
	vpsrlq ymm10, ymm0, 63
	vpsrlq ymm15, ymm1, 63
	vpxor ymm12, ymm12, ymm14
	vpxor ymm14, ymm15, ymm4
	vpaddq ymm15, ymm1, ymm1
	vpxor ymm15, ymm14, ymm15
	vpsrlq ymm14, ymm4, 63
	vpxor ymm10, ymm10, ymm3
	vpaddq ymm3, ymm3, ymm3
	vpxor ymm13, ymm13, ymm3
	vpxor ymm14, ymm14, ymm2
	vpaddq ymm1, ymm0, ymm0
	vpxor ymm3, ymm12, YMMWORD PTR [rdi+192]
	vpxor ymm14, ymm14, ymm11
	vpxor ymm11, ymm10, ymm1
	vpxor ymm10, ymm13, YMMWORD PTR [rdi+384]
	vpxor ymm1, ymm15, YMMWORD PTR [rdi]
	vpxor ymm2, ymm11, ymm9
	vpxor ymm0, ymm14, YMMWORD PTR [rdi+576]
	vpsrlq ymm9, ymm3, 20
	vpsllq ymm4, ymm3, 44
	vpor ymm3, ymm9, ymm4
	vpsllq ymm9, ymm10, 43
	vpsrlq ymm10, ymm10, 21
	vpor ymm4, ymm10, ymm9
	vpsllq ymm10, ymm0, 21
	vpsrlq ymm9, ymm0, 43
	vpor ymm10, ymm9, ymm10
	vpsrlq ymm9, ymm2, 50
	vpsllq ymm2, ymm2, 14
	vpor ymm2, ymm9, ymm2
	vpxor ymm9, ymm14, YMMWORD PTR [rdi+96]
	vpandn ymm0, ymm4, ymm10
	vpxor ymm0, ymm0, ymm3
	vmovdqu YMMWORD PTR [rsi+32], ymm0
	vpandn ymm0, ymm10, ymm2
	vpxor ymm0, ymm0, ymm4
	vmovdqu YMMWORD PTR [rsi+64], ymm0
	vpandn ymm0, ymm2, ymm1
	vpxor ymm10, ymm0, ymm10
	vmovdqu YMMWORD PTR [rsi+96], ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm7, ymm13, ymm7
	vpandn ymm4, ymm1, ymm3
	vpxor ymm0, ymm12, YMMWORD PTR [rdi+512]
	vpxor ymm10, ymm10, ymm1
	vpxor ymm1, ymm4, ymm2
	vpxor ymm3, ymm15, YMMWORD PTR [rdi+320]
	vpsllq ymm4, ymm7, 61
	vmovdqu YMMWORD PTR [rsi+128], ymm1
	vpsrlq ymm2, ymm7, 3
	vpsrlq ymm1, ymm9, 36
	vmovdqu ymm7, YMMWORD PTR [rdx+rax*1+1536]
	vpor ymm4, ymm2, ymm4
	vpxor ymm10, ymm10, ymm7
	vpsllq ymm2, ymm9, 28
	vpsllq ymm7, ymm0, 45
	vpor ymm2, ymm1, ymm2
	vmovdqu YMMWORD PTR [rsi], ymm10
	vpsrlq ymm10, ymm0, 19
	vpxor ymm1, ymm11, YMMWORD PTR [rdi+288]
	vpsllq ymm9, ymm3, 3
	vpor ymm10, ymm10, ymm7
	vpsrlq ymm3, ymm3, 61
	vpandn ymm0, ymm4, ymm2
	vpor ymm9, ymm3, ymm9
	vpxor ymm0, ymm0, ymm10
	vpsllq ymm7, ymm1, 20
	vpsrlq ymm3, ymm1, 44
	vpor ymm1, ymm3, ymm7
	vmovdqu YMMWORD PTR [rsi+256], ymm0
	vpxor ymm0, ymm12, YMMWORD PTR [rdi+32]
	vpxor ymm7, ymm11, YMMWORD PTR [rdi+608]
	vpandn ymm3, ymm1, ymm9
	vpxor ymm3, ymm3, ymm2
	vmovdqu YMMWORD PTR [rsi+160], ymm3
	vpandn ymm3, ymm9, ymm10
	vpxor ymm3, ymm3, ymm1
	vpandn ymm2, ymm2, ymm1
	vmovdqu YMMWORD PTR [rsi+192], ymm3
	vpandn ymm10, ymm10, ymm4
	vpxor ymm3, ymm2, ymm4
	vpxor ymm4, ymm15, ymm5
	vpxor ymm2, ymm13, YMMWORD PTR [rdi+224]
	vpxor ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rsi+288], ymm3
	vpxor ymm3, ymm14, YMMWORD PTR [rdi+416]
	vpsllq ymm5, ymm4, 18
	vpsrlq ymm4, ymm4, 46
	vmovdqu YMMWORD PTR [rsi+224], ymm10
	vpor ymm10, ymm4, ymm5
	vpsllq ymm9, ymm2, 6
	vpsrlq ymm1, ymm2, 58
	vpaddq ymm4, ymm0, ymm0
	vpor ymm1, ymm1, ymm9
	vpsrlq ymm2, ymm0, 63
	vpsllq ymm5, ymm7, 8
	vpor ymm4, ymm2, ymm4
	vpsrlq ymm9, ymm7, 56
	vpxor ymm7, ymm11, YMMWORD PTR [rdi+128]
	vpsrlq ymm0, ymm3, 39
	vpor ymm2, ymm9, ymm5
	vpsllq ymm9, ymm3, 25
	vpxor ymm5, ymm15, YMMWORD PTR [rdi+160]
	vpor ymm9, ymm0, ymm9
	vpxor ymm0, ymm13, YMMWORD PTR [rdi+544]
	vpandn ymm3, ymm1, ymm9
	vpxor ymm3, ymm3, ymm4
	vmovdqu YMMWORD PTR [rsi+320], ymm3
	vpandn ymm3, ymm9, ymm2
	vpxor ymm3, ymm3, ymm1
	vmovdqu YMMWORD PTR [rsi+352], ymm3
	vpandn ymm3, ymm2, ymm10
	vpxor ymm3, ymm3, ymm9
	vmovdqu YMMWORD PTR [rsi+384], ymm3
	vpxor ymm9, ymm14, ymm8
	vpandn ymm8, ymm4, ymm1
	vpandn ymm3, ymm10, ymm4
	vpsrlq ymm4, ymm7, 37
	vpxor ymm3, ymm3, ymm2
	vpxor ymm10, ymm8, ymm10
	vpsllq ymm8, ymm7, 27
	vpsllq ymm2, ymm9, 56
	vpor ymm8, ymm4, ymm8
	vmovdqu YMMWORD PTR [rsi+416], ymm3
	vpsrlq ymm3, ymm9, 8
	vpxor ymm9, ymm12, YMMWORD PTR [rdi+352]
	vpsllq ymm4, ymm0, 15
	vpor ymm3, ymm3, ymm2
	vmovdqu YMMWORD PTR [rsi+448], ymm10
	vpsrlq ymm10, ymm0, 49
	vpsrlq ymm0, ymm5, 28
	vpor ymm10, ymm10, ymm4
	vpsllq ymm5, ymm5, 36
	vpsrlq ymm4, ymm9, 54
	vpandn ymm2, ymm3, ymm8
	vpor ymm5, ymm0, ymm5
	vpsllq ymm1, ymm9, 10
	vpxor ymm9, ymm2, ymm10
	vpandn ymm0, ymm10, ymm3
	vpor ymm4, ymm4, ymm1
	vpandn ymm7, ymm8, ymm5
	vmovdqu YMMWORD PTR [rsi+576], ymm9
	vpxor ymm1, ymm9, YMMWORD PTR [rsi+96]
	vpxor ymm2, ymm7, ymm3
	vpxor ymm3, ymm0, ymm4
	vpandn ymm10, ymm4, ymm10
	vpandn ymm0, ymm5, ymm4
	vpxor ymm10, ymm10, ymm5
	vpxor ymm5, ymm0, ymm8
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+64]
	vpxor ymm1, ymm1, YMMWORD PTR [rsi+256]
	vmovdqu YMMWORD PTR [rsi+608], ymm2
	vpxor ymm4, ymm3, YMMWORD PTR [rsi+64]
	vpxor ymm8, ymm2, YMMWORD PTR [rsi+128]
	vmovdqu YMMWORD PTR [rsi+512], ymm10
	vpxor ymm10, ymm10, YMMWORD PTR [rsi+32]
	vpxor ymm0, ymm1, YMMWORD PTR [rsi+416]
	vpsllq ymm1, ymm13, 62
	vmovdqu YMMWORD PTR [rsi+544], ymm3
	vpxor ymm3, ymm4, YMMWORD PTR [rsi+224]
	vpxor ymm4, ymm8, YMMWORD PTR [rsi+288]
	vmovdqu YMMWORD PTR [rsi+480], ymm5
	vpsrlq ymm13, ymm13, 2
	vpxor ymm8, ymm15, YMMWORD PTR [rdi+480]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+256]
	vpor ymm15, ymm13, ymm1
	vpxor ymm13, ymm5, YMMWORD PTR [rsi]
	vpxor ymm12, ymm12, ymm6
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+448]
	vpsrlq ymm9, ymm8, 23
	vpsllq ymm2, ymm12, 2
	vpxor ymm10, ymm10, YMMWORD PTR [rsi+192]
	vpxor ymm5, ymm3, YMMWORD PTR [rsi+384]
	vpsrlq ymm12, ymm12, 62
	vpsllq ymm7, ymm8, 41
	vpxor ymm13, ymm13, YMMWORD PTR [rsi+160]
	vpxor ymm8, ymm4, YMMWORD PTR [rsi+448]
	vpor ymm12, ymm12, ymm2
	vpsllq ymm3, ymm11, 39
	vpor ymm4, ymm9, ymm7
	vpsrlq ymm6, ymm14, 9
	vpxor ymm13, ymm13, YMMWORD PTR [rsi+320]
	vpsllq ymm14, ymm14, 55
	vpsrlq ymm11, ymm11, 25
	vpxor ymm10, ymm10, YMMWORD PTR [rsi+352]
	vpor ymm14, ymm6, ymm14
	vpor ymm2, ymm11, ymm3
	vpandn ymm11, ymm12, ymm15
	vpandn ymm9, ymm4, ymm12
	vpxor ymm3, ymm9, ymm2
	vpxor ymm11, ymm11, ymm4
	vpandn ymm9, ymm2, ymm4
	vpandn ymm7, ymm14, ymm2
	vpxor ymm0, ymm0, ymm11
	vpxor ymm6, ymm9, ymm14
	vpandn ymm14, ymm15, ymm14
	vpxor ymm15, ymm7, ymm15
	vpxor ymm14, ymm14, ymm12
	vpxor ymm12, ymm5, ymm3
	vpsrlq ymm9, ymm0, 63
	vpxor ymm10, ymm10, ymm6
	vpxor ymm1, ymm13, ymm15
	vpsrlq ymm13, ymm12, 63
	vpxor ymm5, ymm8, ymm14
	vpxor ymm7, ymm9, ymm10
	vpxor ymm13, ymm13, ymm1
	vpaddq ymm2, ymm0, ymm0
	vpaddq ymm9, ymm5, ymm5
	vpaddq ymm4, ymm12, ymm12
	vpxor ymm2, ymm7, ymm2
	vpxor ymm13, ymm13, ymm4
	vpsrlq ymm8, ymm5, 63
	vpsrlq ymm7, ymm1, 63
	vpxor ymm12, ymm8, ymm12
	vpxor ymm4, ymm7, ymm0
	vpaddq ymm8, ymm1, ymm1
	vpsrlq ymm0, ymm10, 63
	vpxor ymm12, ymm12, ymm9
	vpxor ymm9, ymm4, ymm8
	vpxor ymm1, ymm0, ymm5
	vpxor ymm0, ymm2, YMMWORD PTR [rsi+384]
	vpaddq ymm10, ymm10, ymm10
	vpxor ymm5, ymm13, YMMWORD PTR [rsi+192]
	vpxor ymm4, ymm12, YMMWORD PTR [rsi+576]
	vpxor ymm10, ymm1, ymm10
	vpxor ymm14, ymm9, ymm14
	vpsllq ymm8, ymm0, 43
	vpsrlq ymm1, ymm0, 21
	vpor ymm7, ymm1, ymm8
	vpsllq ymm1, ymm5, 44
	vpsrlq ymm8, ymm5, 20
	vpxor ymm0, ymm10, YMMWORD PTR [rsi]
	vpor ymm5, ymm8, ymm1
	vpxor ymm1, ymm9, YMMWORD PTR [rsi+288]
	vpsllq ymm8, ymm4, 21
	vpsrlq ymm4, ymm4, 43
	vpor ymm4, ymm4, ymm8
	vpsllq ymm8, ymm14, 14
	vpsrlq ymm14, ymm14, 50
	vpor ymm14, ymm14, ymm8
	vpandn ymm8, ymm7, ymm4
	vpxor ymm8, ymm8, ymm5
	vmovdqu YMMWORD PTR [rdi+32], ymm8
	vpandn ymm8, ymm4, ymm14
	vpxor ymm8, ymm8, ymm7
	vmovdqu YMMWORD PTR [rdi+64], ymm8
	vpandn ymm8, ymm14, ymm0
	vpxor ymm4, ymm8, ymm4
	vmovdqu YMMWORD PTR [rdi+96], ymm4
	vpandn ymm8, ymm5, ymm7
	vpxor ymm4, ymm2, ymm3
	vpandn ymm5, ymm0, ymm5
	vpxor ymm7, ymm12, YMMWORD PTR [rsi+96]
	vpxor ymm8, ymm8, ymm0
	vpxor ymm14, ymm5, ymm14
	vpxor ymm5, ymm13, YMMWORD PTR [rsi+512]
	vpxor ymm0, ymm10, YMMWORD PTR [rsi+320]
	vmovdqu YMMWORD PTR [rdi+128], ymm14
	vpsrlq ymm14, ymm7, 36
	vmovdqu ymm3, YMMWORD PTR [rdx+rax*1+1600]
	vpxor ymm3, ymm8, ymm3
	vmovdqu YMMWORD PTR [rdi], ymm3
	vpsllq ymm7, ymm7, 28
	vpsllq ymm3, ymm1, 20
	vpor ymm14, ymm14, ymm7
	vpsrlq ymm7, ymm1, 44
	vpsllq ymm8, ymm5, 45
	vpor ymm1, ymm7, ymm3
	vpsrlq ymm3, ymm5, 19
	vpsrlq ymm7, ymm4, 3
	vpor ymm3, ymm3, ymm8
	vpsllq ymm4, ymm4, 61
	vpsllq ymm8, ymm0, 3
	vpor ymm4, ymm7, ymm4
	vpsrlq ymm0, ymm0, 61
	vpxor ymm5, ymm2, YMMWORD PTR [rsi+224]
	vpor ymm8, ymm0, ymm8
	vpxor ymm7, ymm9, YMMWORD PTR [rsi+608]
	vpandn ymm0, ymm1, ymm8
	vpxor ymm0, ymm0, ymm14
	vmovdqu YMMWORD PTR [rdi+160], ymm0
	vpandn ymm0, ymm8, ymm3
	vpxor ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+192], ymm0
	vpandn ymm0, ymm3, ymm4
	vpxor ymm8, ymm0, ymm8
	vmovdqu YMMWORD PTR [rdi+224], ymm8
	vpxor ymm15, ymm10, ymm15
	vpandn ymm8, ymm14, ymm1
	vpandn ymm14, ymm4, ymm14
	vpxor ymm1, ymm12, YMMWORD PTR [rsi+416]
	vpxor ymm14, ymm14, ymm3
	vpxor ymm4, ymm8, ymm4
	vpsllq ymm3, ymm15, 18
	vpsrlq ymm15, ymm15, 46
	vpor ymm15, ymm15, ymm3
	vmovdqu YMMWORD PTR [rdi+256], ymm14
	vpxor ymm14, ymm13, YMMWORD PTR [rsi+32]
	vpsllq ymm3, ymm1, 25
	vpsrlq ymm1, ymm1, 39
	vpor ymm0, ymm1, ymm3
	vmovdqu YMMWORD PTR [rdi+288], ymm4
	vpsllq ymm8, ymm7, 8
	vpsrlq ymm4, ymm7, 56
	vpor ymm7, ymm4, ymm8
	vpsrlq ymm3, ymm5, 58
	vpsllq ymm8, ymm5, 6
	vpaddq ymm4, ymm14, ymm14
	vpor ymm5, ymm3, ymm8
	vpsrlq ymm14, ymm14, 63
	vpandn ymm1, ymm7, ymm15
	vpandn ymm3, ymm0, ymm7
	vpor ymm14, ymm14, ymm4
	vpxor ymm8, ymm1, ymm0
	vpandn ymm0, ymm5, ymm0
	vpxor ymm1, ymm3, ymm5
	vmovdqu YMMWORD PTR [rdi+384], ymm8
	vpandn ymm8, ymm14, ymm5
	vpxor ymm0, ymm0, ymm14
	vpxor ymm11, ymm12, ymm11
	vpandn ymm14, ymm15, ymm14
	vpxor ymm15, ymm8, ymm15
	vpxor ymm14, ymm14, ymm7
	vpxor ymm5, ymm9, YMMWORD PTR [rsi+128]
	vmovdqu YMMWORD PTR [rdi+352], ymm1
	vpxor ymm7, ymm10, YMMWORD PTR [rsi+160]
	vmovdqu YMMWORD PTR [rdi+416], ymm14
	vpxor ymm14, ymm13, YMMWORD PTR [rsi+352]
	vpxor ymm8, ymm2, YMMWORD PTR [rsi+544]
	vmovdqu YMMWORD PTR [rdi+320], ymm0
	vpsrlq ymm0, ymm5, 37
	vpsllq ymm3, ymm5, 27
	vpor ymm1, ymm0, ymm3
	vmovdqu YMMWORD PTR [rdi+448], ymm15
	vpsllq ymm15, ymm8, 15
	vpsrlq ymm3, ymm8, 49
	vpor ymm15, ymm3, ymm15
	vpsrlq ymm8, ymm14, 54
	vpsllq ymm14, ymm14, 10
	vpor ymm14, ymm8, ymm14
	vpsllq ymm3, ymm7, 36
	vpsrlq ymm7, ymm7, 28
	vpor ymm7, ymm7, ymm3
	vpsllq ymm0, ymm11, 56
	vpsrlq ymm11, ymm11, 8
	vpandn ymm5, ymm14, ymm15
	vpor ymm11, ymm11, ymm0
	vpxor ymm5, ymm5, ymm7
	vpandn ymm4, ymm7, ymm14
	vpandn ymm7, ymm1, ymm7
	vpxor ymm8, ymm2, YMMWORD PTR [rsi+64]
	vpxor ymm7, ymm7, ymm11
	vpxor ymm4, ymm4, ymm1
	vpandn ymm2, ymm11, ymm1
	vmovdqu YMMWORD PTR [rdi+512], ymm5
	vpxor ymm2, ymm2, ymm15
	vpandn ymm11, ymm15, ymm11
	vpxor ymm15, ymm5, YMMWORD PTR [rdi+32]
	vpxor ymm0, ymm4, YMMWORD PTR [rdi]
	vmovdqu YMMWORD PTR [rdi+480], ymm4
	vpxor ymm14, ymm11, ymm14
	vpxor ymm12, ymm12, YMMWORD PTR [rsi+256]
	vpxor ymm11, ymm7, YMMWORD PTR [rdi+128]
	vmovdqu YMMWORD PTR [rdi+608], ymm7
	vpsrlq ymm1, ymm8, 2
	vpsllq ymm4, ymm8, 62
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+192]
	vpxor ymm5, ymm2, YMMWORD PTR [rdi+96]
	vmovdqu YMMWORD PTR [rdi+576], ymm2
	vpor ymm8, ymm1, ymm4
	vpxor ymm7, ymm14, YMMWORD PTR [rdi+64]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+288]
	vmovdqu YMMWORD PTR [rdi+544], ymm14
	vpxor ymm14, ymm13, ymm6
	vpxor ymm13, ymm9, YMMWORD PTR [rsi+448]
	vpxor ymm10, ymm10, YMMWORD PTR [rsi+480]
	vpsrlq ymm6, ymm12, 9
	vpsrlq ymm2, ymm14, 62
	vpxor ymm9, ymm7, YMMWORD PTR [rdi+224]
	vpsllq ymm14, ymm14, 2
	vpsllq ymm12, ymm12, 55
	vpxor ymm5, ymm5, YMMWORD PTR [rdi+256]
	vpor ymm12, ymm6, ymm12
	vpsrlq ymm6, ymm10, 23
	vpor ymm14, ymm2, ymm14
	vpsllq ymm7, ymm13, 39
	vpxor ymm0, ymm0, YMMWORD PTR [rdi+160]
	vpsllq ymm10, ymm10, 41
	vpsrlq ymm13, ymm13, 25
	vpxor ymm4, ymm9, YMMWORD PTR [rdi+384]
	vpor ymm10, ymm6, ymm10
	vpor ymm13, ymm13, ymm7
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+448]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+352]
	vpandn ymm9, ymm10, ymm14
	vpxor ymm0, ymm0, YMMWORD PTR [rdi+320]
	vpxor ymm3, ymm5, YMMWORD PTR [rdi+416]
	vpandn ymm2, ymm13, ymm10
	vpxor ymm6, ymm2, ymm12
	vpxor ymm7, ymm9, ymm13
	vpandn ymm13, ymm12, ymm13
	vpandn ymm12, ymm8, ymm12
	vpxor ymm2, ymm4, ymm7
	vpxor ymm9, ymm12, ymm14
	vpandn ymm14, ymm14, ymm8
	vpxor ymm5, ymm13, ymm8
	vpxor ymm8, ymm14, ymm10
	vpxor ymm1, ymm15, ymm6
	vpxor ymm4, ymm11, ymm9
	vpxor ymm0, ymm0, ymm5
	vpxor ymm3, ymm3, ymm8
	add rax, 128
	jne 20b
	vmovdqu YMMWORD PTR [rdi+640], ymm5
	vmovdqu YMMWORD PTR [rdi+672], ymm6
	vmovdqu YMMWORD PTR [rdi+704], ymm7
	vmovdqu YMMWORD PTR [rdi+736], ymm8
	vmovdqu YMMWORD PTR [rdi+768], ymm9
	ret
	.p2align 6
