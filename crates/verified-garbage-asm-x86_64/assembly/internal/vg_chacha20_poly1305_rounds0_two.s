// The functions of `src/internal/vg_chacha20_poly1305_rounds0_two.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_rounds0_two:
	.cfi_startproc
20:
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm4, ymm4, ymm5
	vpxor ymm3, ymm3, ymm0
	vpxor ymm7, ymm7, ymm4
	vpshufb ymm3, ymm3, ymm8
	vpshufb ymm7, ymm7, ymm8
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm6, ymm6, ymm7
	vpxor ymm1, ymm1, ymm2
	vpxor ymm5, ymm5, ymm6
	vpslld ymm10, ymm1, 12
	vpsrld ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vpslld ymm11, ymm5, 12
	vpsrld ymm5, ymm5, 20
	vpor ymm5, ymm5, ymm11
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm4, ymm4, ymm5
	vpxor ymm3, ymm3, ymm0
	vpxor ymm7, ymm7, ymm4
	vpshufb ymm3, ymm3, ymm9
	vpshufb ymm7, ymm7, ymm9
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm6, ymm6, ymm7
	vpxor ymm1, ymm1, ymm2
	vpxor ymm5, ymm5, ymm6
	vpslld ymm10, ymm1, 7
	vpsrld ymm1, ymm1, 25
	vpor ymm1, ymm1, ymm10
	vpslld ymm11, ymm5, 7
	vpsrld ymm5, ymm5, 25
	vpor ymm5, ymm5, ymm11
	vpshufd ymm1, ymm1, 57
	vpshufd ymm2, ymm2, 78
	vpshufd ymm3, ymm3, 147
	vpshufd ymm5, ymm5, 57
	vpshufd ymm6, ymm6, 78
	vpshufd ymm7, ymm7, 147
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm4, ymm4, ymm5
	vpxor ymm3, ymm3, ymm0
	vpxor ymm7, ymm7, ymm4
	vpshufb ymm3, ymm3, ymm8
	vpshufb ymm7, ymm7, ymm8
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm6, ymm6, ymm7
	vpxor ymm1, ymm1, ymm2
	vpxor ymm5, ymm5, ymm6
	vpslld ymm10, ymm1, 12
	vpsrld ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vpslld ymm11, ymm5, 12
	vpsrld ymm5, ymm5, 20
	vpor ymm5, ymm5, ymm11
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm4, ymm4, ymm5
	vpxor ymm3, ymm3, ymm0
	vpxor ymm7, ymm7, ymm4
	vpshufb ymm3, ymm3, ymm9
	vpshufb ymm7, ymm7, ymm9
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm6, ymm6, ymm7
	vpxor ymm1, ymm1, ymm2
	vpxor ymm5, ymm5, ymm6
	vpslld ymm10, ymm1, 7
	vpsrld ymm1, ymm1, 25
	vpor ymm1, ymm1, ymm10
	vpslld ymm11, ymm5, 7
	vpsrld ymm5, ymm5, 25
	vpor ymm5, ymm5, ymm11
	vpshufd ymm1, ymm1, 147
	vpshufd ymm2, ymm2, 78
	vpshufd ymm3, ymm3, 57
	vpshufd ymm5, ymm5, 147
	vpshufd ymm6, ymm6, 78
	vpshufd ymm7, ymm7, 57
	sub rdi, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
