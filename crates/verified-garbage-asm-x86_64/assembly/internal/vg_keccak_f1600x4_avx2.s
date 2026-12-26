// The functions of `src/internal/vg_keccak_f1600x4_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_f1600x4_avx2:
	.cfi_startproc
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
	lea rdx, {VG_KECCAK_RC_X4}
	mov rax, -768
	vmovdqu ymm10, YMMWORD PTR [rdx+768]
	vmovdqu YMMWORD PTR [rsi+640], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdx+800]
	vmovdqu YMMWORD PTR [rsi+672], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdx+832]
	vmovdqu YMMWORD PTR [rsi+704], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdx+864]
	vmovdqu YMMWORD PTR [rsi+736], ymm10
20:
	vpsrlq ymm12, ymm3, 63
	vpsrlq ymm14, ymm4, 63
	vpaddq ymm13, ymm4, ymm4
	vpaddq ymm15, ymm3, ymm3
	vpxor ymm14, ymm14, ymm2
	vpxor ymm12, ymm12, ymm1
	vpsrlq ymm11, ymm1, 63
	vpxor ymm11, ymm11, ymm4
	vpxor ymm15, ymm12, ymm15
	vpxor ymm10, ymm14, ymm13
	vpaddq ymm14, ymm1, ymm1
	vpxor ymm12, ymm11, ymm14
	vpsrlq ymm11, ymm2, 63
	vpaddq ymm14, ymm2, ymm2
	vpsrlq ymm13, ymm0, 63
	vpxor ymm13, ymm13, ymm3
	vpxor ymm11, ymm11, ymm0
	vpaddq ymm0, ymm0, ymm0
	vpxor ymm3, ymm12, YMMWORD PTR [rdi]
	vpxor ymm14, ymm11, ymm14
	vpxor ymm13, ymm13, ymm0
	vpxor ymm11, ymm10, YMMWORD PTR [rdi+576]
	vpxor ymm0, ymm15, YMMWORD PTR [rdi+384]
	vpxor ymm2, ymm13, ymm9
	vpxor ymm9, ymm14, YMMWORD PTR [rdi+192]
	vpsrlq ymm1, ymm3, 28
	vpsllq ymm4, ymm3, 36
	vpor ymm4, ymm1, ymm4
	vpxor ymm1, ymm15, ymm7
	vpsrlq ymm3, ymm11, 7
	vpshufb ymm9, ymm9, YMMWORD PTR [rsi+704]
	vpsllq ymm7, ymm0, 15
	vpsrlq ymm0, ymm0, 49
	vpor ymm7, ymm0, ymm7
	vpsllq ymm11, ymm11, 57
	vpor ymm11, ymm3, ymm11
	vpsrlq ymm0, ymm2, 14
	vpsllq ymm3, ymm2, 50
	vpor ymm0, ymm0, ymm3
	vpxor ymm3, ymm14, YMMWORD PTR [rdi+512]
	vpandn ymm2, ymm7, ymm11
	vpxor ymm2, ymm2, ymm9
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpandn ymm2, ymm11, ymm0
	vpxor ymm2, ymm2, ymm7
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpandn ymm2, ymm0, ymm4
	vpxor ymm11, ymm2, ymm11
	vmovdqu YMMWORD PTR [rsi+96], ymm11
	vpandn ymm11, ymm9, ymm7
	vpandn ymm9, ymm4, ymm9
	vpxor ymm2, ymm13, YMMWORD PTR [rdi+288]
	vpxor ymm11, ymm11, ymm4
	vpxor ymm0, ymm9, ymm0
	vpxor ymm4, ymm12, YMMWORD PTR [rdi+320]
	vpsllq ymm9, ymm1, 33
	vmovdqu YMMWORD PTR [rsi+128], ymm0
	vpsrlq ymm0, ymm1, 31
	vpshufb ymm1, ymm2, YMMWORD PTR [rsi+672]
	vpsrlq ymm2, ymm3, 47
	vmovdqu ymm7, YMMWORD PTR [rdx+rax*1+768]
	vpor ymm9, ymm0, ymm9
	vpxor ymm11, ymm11, ymm7
	vpsllq ymm7, ymm3, 17
	vpxor ymm3, ymm10, YMMWORD PTR [rdi+96]
	vpor ymm0, ymm2, ymm7
	vmovdqu YMMWORD PTR [rsi], ymm11
	vpxor ymm11, ymm12, ymm5
	vpxor ymm7, ymm13, YMMWORD PTR [rdi+608]
	vpxor ymm5, ymm14, YMMWORD PTR [rdi+32]
	vpsllq ymm2, ymm4, 39
	vpsrlq ymm4, ymm4, 25
	vpor ymm4, ymm4, ymm2
	vpandn ymm2, ymm1, ymm4
	vpxor ymm2, ymm2, ymm3
	vmovdqu YMMWORD PTR [rsi+160], ymm2
	vpandn ymm2, ymm4, ymm0
	vpxor ymm2, ymm2, ymm1
	vmovdqu YMMWORD PTR [rsi+192], ymm2
	vpandn ymm2, ymm0, ymm9
	vpxor ymm4, ymm2, ymm4
	vmovdqu YMMWORD PTR [rsi+224], ymm4
	vpandn ymm1, ymm3, ymm1
	vpandn ymm2, ymm9, ymm3
	vpxor ymm3, ymm10, YMMWORD PTR [rdi+416]
	vpxor ymm4, ymm2, ymm0
	vpxor ymm2, ymm1, ymm9
	vpxor ymm1, ymm13, YMMWORD PTR [rdi+128]
	vpxor ymm9, ymm15, YMMWORD PTR [rdi+224]
	vmovdqu YMMWORD PTR [rsi+256], ymm4
	vpsrlq ymm0, ymm7, 20
	vmovdqu YMMWORD PTR [rsi+288], ymm2
	vpsllq ymm4, ymm7, 44
	vpxor ymm7, ymm15, YMMWORD PTR [rdi+544]
	vpsllq ymm2, ymm5, 37
	vpor ymm4, ymm0, ymm4
	vpsrlq ymm5, ymm5, 27
	vpor ymm2, ymm5, ymm2
	vpxor ymm5, ymm10, ymm8
	vpsrlq ymm8, ymm11, 10
	vpsllq ymm0, ymm9, 42
	vpsrlq ymm9, ymm9, 22
	vpor ymm9, ymm9, ymm0
	vpsllq ymm0, ymm3, 61
	vpsrlq ymm3, ymm3, 3
	vpor ymm0, ymm3, ymm0
	vpsllq ymm11, ymm11, 54
	vpor ymm11, ymm8, ymm11
	vpxor ymm3, ymm14, YMMWORD PTR [rdi+352]
	vpandn ymm8, ymm9, ymm0
	vpxor ymm8, ymm8, ymm2
	vmovdqu YMMWORD PTR [rsi+320], ymm8
	vpandn ymm8, ymm0, ymm4
	vpxor ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rsi+352], ymm8
	vpandn ymm8, ymm4, ymm11
	vpxor ymm8, ymm8, ymm0
	vmovdqu YMMWORD PTR [rsi+384], ymm8
	vpandn ymm0, ymm2, ymm9
	vpandn ymm2, ymm11, ymm2
	vpxor ymm8, ymm12, YMMWORD PTR [rdi+160]
	vpxor ymm2, ymm2, ymm4
	vpxor ymm11, ymm0, ymm11
	vpsllq ymm9, ymm7, 51
	vpsrlq ymm4, ymm7, 13
	vpor ymm9, ymm4, ymm9
	vmovdqu YMMWORD PTR [rsi+416], ymm2
	vpshufb ymm4, ymm8, YMMWORD PTR [rsi+640]
	vpsllq ymm0, ymm5, 28
	vpsrlq ymm2, ymm5, 36
	vpor ymm0, ymm2, ymm0
	vmovdqu YMMWORD PTR [rsi+448], ymm11
	vpsrlq ymm11, ymm1, 1
	vpsllq ymm5, ymm1, 63
	vpor ymm11, ymm11, ymm5
	vpsrlq ymm5, ymm3, 18
	vpsllq ymm3, ymm3, 46
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+64]
	vpor ymm2, ymm5, ymm3
	vpandn ymm3, ymm9, ymm0
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+480]
	vpxor ymm10, ymm10, YMMWORD PTR [rdi+256]
	vpxor ymm8, ymm3, ymm2
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+448]
	vpandn ymm5, ymm0, ymm11
	vpandn ymm7, ymm4, ymm2
	vpxor ymm1, ymm5, ymm9
	vpandn ymm5, ymm2, ymm9
	vpxor ymm9, ymm7, ymm11
	vpxor ymm14, ymm14, ymm6
	vmovdqu YMMWORD PTR [rsi+544], ymm8
	vpandn ymm11, ymm11, ymm4
	vpxor ymm3, ymm5, ymm4
	vpxor ymm4, ymm8, YMMWORD PTR [rsi+64]
	vpxor ymm8, ymm1, YMMWORD PTR [rsi+96]
	vmovdqu YMMWORD PTR [rsi+576], ymm1
	vpxor ymm11, ymm11, ymm0
	vpxor ymm6, ymm9, YMMWORD PTR [rsi]
	vpxor ymm1, ymm3, YMMWORD PTR [rsi+32]
	vpsllq ymm0, ymm15, 34
	vmovdqu YMMWORD PTR [rsi+512], ymm3
	vpxor ymm7, ymm4, YMMWORD PTR [rsi+224]
	vpxor ymm3, ymm8, YMMWORD PTR [rsi+256]
	vpsrlq ymm15, ymm15, 30
	vpsrlq ymm5, ymm12, 51
	vmovdqu YMMWORD PTR [rsi+608], ymm11
	vpor ymm15, ymm15, ymm0
	vpxor ymm11, ymm11, YMMWORD PTR [rsi+128]
	vpsllq ymm12, ymm12, 13
	vpxor ymm1, ymm1, YMMWORD PTR [rsi+192]
	vmovdqu YMMWORD PTR [rsi+480], ymm9
	vpsllq ymm9, ymm14, 38
	vpor ymm12, ymm5, ymm12
	vpsrlq ymm14, ymm14, 26
	vpxor ymm8, ymm6, YMMWORD PTR [rsi+160]
	vpsrlq ymm5, ymm13, 53
	vpor ymm14, ymm14, ymm9
	vpsllq ymm13, ymm13, 11
	vpxor ymm11, ymm11, YMMWORD PTR [rsi+288]
	vpsllq ymm0, ymm10, 27
	vpor ymm13, ymm5, ymm13
	vpsrlq ymm10, ymm10, 37
	vpandn ymm4, ymm12, ymm14
	vpor ymm10, ymm10, ymm0
	vpxor ymm9, ymm7, YMMWORD PTR [rsi+384]
	vpandn ymm0, ymm14, ymm15
	vpxor ymm7, ymm3, YMMWORD PTR [rsi+416]
	vpxor ymm2, ymm1, YMMWORD PTR [rsi+352]
	vpxor ymm4, ymm4, ymm13
	vpxor ymm6, ymm8, YMMWORD PTR [rsi+320]
	vpxor ymm3, ymm0, ymm12
	vpandn ymm12, ymm13, ymm12
	vpxor ymm11, ymm11, YMMWORD PTR [rsi+448]
	vpandn ymm13, ymm10, ymm13
	vpxor ymm5, ymm7, ymm3
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm15, ymm10
	vpxor ymm15, ymm13, ymm15
	vpxor ymm13, ymm9, ymm4
	vpxor ymm14, ymm10, ymm14
	vpxor ymm10, ymm6, ymm15
	vpsrlq ymm9, ymm5, 63
	vpsrlq ymm0, ymm13, 63
	vpxor ymm2, ymm2, ymm12
	vpxor ymm11, ymm11, ymm14
	vpxor ymm0, ymm0, ymm10
	vpaddq ymm8, ymm5, ymm5
	vpxor ymm6, ymm9, ymm2
	vpaddq ymm1, ymm13, ymm13
	vpsrlq ymm7, ymm2, 63
	vpxor ymm8, ymm6, ymm8
	vpxor ymm0, ymm0, ymm1
	vpxor ymm7, ymm7, ymm11
	vpaddq ymm6, ymm2, ymm2
	vpxor ymm7, ymm7, ymm6
	vpsrlq ymm9, ymm11, 63
	vpaddq ymm11, ymm11, ymm11
	vpsrlq ymm2, ymm10, 63
	vpxor ymm13, ymm9, ymm13
	vpxor ymm9, ymm2, ymm5
	vpaddq ymm10, ymm10, ymm10
	vpxor ymm5, ymm8, YMMWORD PTR [rsi+384]
	vpxor ymm2, ymm13, ymm11
	vpxor ymm11, ymm9, ymm10
	vpxor ymm10, ymm0, YMMWORD PTR [rsi+192]
	vpxor ymm13, ymm7, YMMWORD PTR [rsi]
	vpxor ymm14, ymm11, ymm14
	vpxor ymm6, ymm2, YMMWORD PTR [rsi+576]
	vpsrlq ymm1, ymm5, 57
	vpsllq ymm9, ymm13, 28
	vpsrlq ymm13, ymm13, 36
	vpor ymm13, ymm13, ymm9
	vpshufb ymm10, ymm10, YMMWORD PTR [rsi+640]
	vpsllq ymm5, ymm5, 7
	vpor ymm5, ymm1, ymm5
	vpxor ymm9, ymm8, ymm4
	vpsllq ymm4, ymm6, 49
	vpsrlq ymm6, ymm6, 15
	vpor ymm6, ymm6, ymm4
	vpsllq ymm1, ymm14, 42
	vpsrlq ymm14, ymm14, 22
	vpor ymm14, ymm14, ymm1
	vpxor ymm1, ymm0, YMMWORD PTR [rsi+512]
	vpandn ymm4, ymm5, ymm6
	vpxor ymm4, ymm4, ymm10
	vmovdqu YMMWORD PTR [rdi+32], ymm4
	vpandn ymm4, ymm6, ymm14
	vpxor ymm4, ymm4, ymm5
	vmovdqu YMMWORD PTR [rdi+64], ymm4
	vpandn ymm4, ymm14, ymm13
	vpxor ymm6, ymm4, ymm6
	vmovdqu YMMWORD PTR [rdi+96], ymm6
	vpandn ymm6, ymm10, ymm5
	vpandn ymm10, ymm13, ymm10
	vpxor ymm4, ymm2, YMMWORD PTR [rsi+96]
	vpxor ymm13, ymm6, ymm13
	vpxor ymm10, ymm10, ymm14
	vpxor ymm14, ymm11, YMMWORD PTR [rsi+288]
	vpxor ymm5, ymm7, YMMWORD PTR [rsi+320]
	vmovdqu YMMWORD PTR [rdi+128], ymm10
	vpshufb ymm10, ymm4, YMMWORD PTR [rsi+672]
	vpsllq ymm6, ymm1, 9
	vmovdqu ymm4, YMMWORD PTR [rdx+rax*1+800]
	vpxor ymm13, ymm13, ymm4
	vmovdqu YMMWORD PTR [rdi], ymm13
	vpshufb ymm13, ymm14, YMMWORD PTR [rsi+736]
	vpsrlq ymm14, ymm1, 55
	vpxor ymm15, ymm7, ymm15
	vpxor ymm4, ymm11, YMMWORD PTR [rsi+608]
	vpor ymm14, ymm14, ymm6
	vpxor ymm1, ymm8, YMMWORD PTR [rsi+224]
	vpsllq ymm6, ymm5, 31
	vpsrlq ymm5, ymm5, 33
	vpor ymm5, ymm5, ymm6
	vpsllq ymm6, ymm9, 25
	vpsrlq ymm9, ymm9, 39
	vpor ymm9, ymm9, ymm6
	vpandn ymm6, ymm13, ymm5
	vpxor ymm6, ymm6, ymm10
	vmovdqu YMMWORD PTR [rdi+160], ymm6
	vpandn ymm6, ymm5, ymm14
	vpxor ymm6, ymm6, ymm13
	vmovdqu YMMWORD PTR [rdi+192], ymm6
	vpandn ymm6, ymm14, ymm9
	vpxor ymm5, ymm6, ymm5
	vmovdqu YMMWORD PTR [rdi+224], ymm5
	vpandn ymm13, ymm10, ymm13
	vpandn ymm10, ymm9, ymm10
	vpxor ymm6, ymm2, YMMWORD PTR [rsi+416]
	vpxor ymm10, ymm10, ymm14
	vpxor ymm13, ymm13, ymm9
	vpxor ymm14, ymm0, YMMWORD PTR [rsi+32]
	vpxor ymm9, ymm0, YMMWORD PTR [rsi+352]
	vmovdqu YMMWORD PTR [rdi+256], ymm10
	vpxor ymm10, ymm11, YMMWORD PTR [rsi+128]
	vmovdqu YMMWORD PTR [rdi+288], ymm13
	vpxor ymm13, ymm8, YMMWORD PTR [rsi+544]
	vpsllq ymm5, ymm14, 29
	vpsrlq ymm14, ymm14, 35
	vpor ymm14, ymm14, ymm5
	vpsllq ymm5, ymm1, 34
	vpsrlq ymm1, ymm1, 30
	vpor ymm1, ymm1, ymm5
	vpsllq ymm5, ymm6, 53
	vpsrlq ymm6, ymm6, 11
	vpor ymm6, ymm6, ymm5
	vpsllq ymm5, ymm4, 36
	vpsrlq ymm4, ymm4, 28
	vpor ymm5, ymm4, ymm5
	vpsllq ymm4, ymm15, 46
	vpsrlq ymm15, ymm15, 18
	vpor ymm15, ymm15, ymm4
	vpandn ymm4, ymm1, ymm6
	vpxor ymm4, ymm4, ymm14
	vmovdqu YMMWORD PTR [rdi+320], ymm4
	vpandn ymm4, ymm6, ymm5
	vpxor ymm4, ymm4, ymm1
	vmovdqu YMMWORD PTR [rdi+352], ymm4
	vpandn ymm4, ymm5, ymm15
	vpxor ymm6, ymm4, ymm6
	vmovdqu YMMWORD PTR [rdi+384], ymm6
	vpxor ymm3, ymm2, ymm3
	vpandn ymm4, ymm14, ymm1
	vpandn ymm14, ymm15, ymm14
	vpxor ymm6, ymm7, YMMWORD PTR [rsi+160]
	vpxor ymm15, ymm4, ymm15
	vpxor ymm14, ymm14, ymm5
	vpsllq ymm4, ymm9, 38
	vpsrlq ymm5, ymm9, 26
	vpor ymm9, ymm5, ymm4
	vmovdqu YMMWORD PTR [rdi+448], ymm15
	vpsrlq ymm15, ymm10, 9
	vpsllq ymm10, ymm10, 55
	vpor ymm15, ymm15, ymm10
	vmovdqu YMMWORD PTR [rdi+416], ymm14
	vpsrlq ymm10, ymm3, 44
	vpsllq ymm14, ymm3, 20
	vpxor ymm5, ymm8, YMMWORD PTR [rsi+64]
	vpor ymm14, ymm10, ymm14
	vpsllq ymm10, ymm13, 43
	vpsrlq ymm13, ymm13, 21
	vpxor ymm11, ymm11, YMMWORD PTR [rsi+448]
	vpor ymm10, ymm13, ymm10
	vpandn ymm13, ymm14, ymm15
	vpxor ymm3, ymm7, YMMWORD PTR [rsi+480]
	vpxor ymm2, ymm2, YMMWORD PTR [rsi+256]
	vpxor ymm13, ymm13, ymm10
	vpandn ymm4, ymm10, ymm14
	vpandn ymm10, ymm9, ymm10
	vpandn ymm8, ymm6, ymm9
	vpxor ymm4, ymm4, ymm9
	vpxor ymm10, ymm10, ymm6
	vpandn ymm7, ymm15, ymm6
	vpxor ymm15, ymm8, ymm15
	vmovdqu YMMWORD PTR [rdi+576], ymm13
	vpxor ymm14, ymm7, ymm14
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+96]
	vpxor ymm6, ymm4, YMMWORD PTR [rdi+64]
	vpxor ymm12, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+512], ymm10
	vpxor ymm9, ymm14, YMMWORD PTR [rdi+128]
	vpxor ymm10, ymm10, YMMWORD PTR [rdi+32]
	vmovdqu YMMWORD PTR [rdi+544], ymm4
	vpsllq ymm8, ymm11, 3
	vpsrlq ymm11, ymm11, 61
	vpor ymm11, ymm11, ymm8
	vpxor ymm1, ymm15, YMMWORD PTR [rdi]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+256]
	vmovdqu YMMWORD PTR [rdi+608], ymm14
	vpsllq ymm14, ymm5, 26
	vpxor ymm10, ymm10, YMMWORD PTR [rdi+192]
	vpsrlq ymm5, ymm5, 38
	vpxor ymm7, ymm6, YMMWORD PTR [rdi+224]
	vmovdqu YMMWORD PTR [rdi+480], ymm15
	vpsrlq ymm15, ymm3, 59
	vpor ymm14, ymm5, ymm14
	vpsllq ymm6, ymm12, 30
	vpsrlq ymm12, ymm12, 34
	vpxor ymm0, ymm1, YMMWORD PTR [rdi+160]
	vpor ymm12, ymm12, ymm6
	vpsrlq ymm4, ymm2, 45
	vpxor ymm6, ymm9, YMMWORD PTR [rdi+288]
	vpsllq ymm1, ymm3, 5
	vpor ymm15, ymm15, ymm1
	vpsllq ymm9, ymm2, 19
	vpxor ymm10, ymm10, YMMWORD PTR [rdi+352]
	vpandn ymm2, ymm12, ymm14
	vpor ymm9, ymm4, ymm9
	vpandn ymm5, ymm15, ymm12
	vpxor ymm0, ymm0, YMMWORD PTR [rdi+320]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+416]
	vpxor ymm1, ymm7, YMMWORD PTR [rdi+384]
	vpxor ymm4, ymm6, YMMWORD PTR [rdi+448]
	vpxor ymm8, ymm2, ymm15
	vpandn ymm15, ymm11, ymm15
	vpxor ymm6, ymm15, ymm9
	vpxor ymm7, ymm5, ymm11
	vpandn ymm15, ymm9, ymm11
	vpandn ymm11, ymm14, ymm9
	vpxor ymm9, ymm11, ymm12
	vpxor ymm5, ymm15, ymm14
	vpxor ymm3, ymm13, ymm8
	vpxor ymm2, ymm1, ymm7
	vpxor ymm1, ymm10, ymm6
	vpxor ymm0, ymm0, ymm5
	vpxor ymm4, ymm4, ymm9
	add rax, 64
	jne 20b
	vmovdqu YMMWORD PTR [rdi+640], ymm5
	vmovdqu YMMWORD PTR [rdi+672], ymm6
	vmovdqu YMMWORD PTR [rdi+704], ymm7
	vmovdqu YMMWORD PTR [rdi+736], ymm8
	vmovdqu YMMWORD PTR [rdi+768], ymm9
	ret
	.cfi_endproc
	.p2align 6
