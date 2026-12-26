// The functions of `src/internal/vg_p521_table_entry_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_table_entry_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rbx, 1
	mov rax, rbx
	shl rax, 5
	mov rdx, rax
	shl rdx, 3
	add rdx, rax
	add rdx, rdi
	add rdx, 6176
	vmovdqu ymm15, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rdi+4192], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+32]
	vmovdqu YMMWORD PTR [rdi+4224], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+64]
	vmovdqu YMMWORD PTR [rdi+4256], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+96]
	vmovdqu YMMWORD PTR [rdi+4288], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+128]
	vmovdqu YMMWORD PTR [rdi+4320], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+160]
	vmovdqu YMMWORD PTR [rdi+4352], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+192]
	vmovdqu YMMWORD PTR [rdi+4384], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+224]
	vmovdqu YMMWORD PTR [rdi+4416], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+256]
	vmovdqu YMMWORD PTR [rdi+4448], ymm15
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4192]
	vpblendd ymm9, ymm9, ymm0, 3
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4224]
	vpblendd ymm9, ymm9, ymm1, 3
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4256]
	vpblendd ymm9, ymm9, ymm2, 3
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4288]
	vpblendd ymm9, ymm9, ymm3, 3
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4320]
	vpblendd ymm9, ymm9, ymm4, 3
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4352]
	vpblendd ymm9, ymm9, ymm5, 3
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4384]
	vpblendd ymm9, ymm9, ymm6, 3
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4416]
	vpblendd ymm9, ymm9, ymm7, 3
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4448]
	vpblendd ymm9, ymm9, ymm8, 3
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 170
	vmovdqu YMMWORD PTR [rdi+3328], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4192]
	vpermq ymm9, ymm0, 0
	vpblendd ymm0, ymm0, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 170
	vmovdqu YMMWORD PTR [rdi+3360], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4224]
	vpermq ymm9, ymm1, 0
	vpblendd ymm1, ymm1, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 170
	vmovdqu YMMWORD PTR [rdi+3392], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4256]
	vpermq ymm9, ymm2, 0
	vpblendd ymm2, ymm2, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 170
	vmovdqu YMMWORD PTR [rdi+3424], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4288]
	vpermq ymm9, ymm3, 0
	vpblendd ymm3, ymm3, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 170
	vmovdqu YMMWORD PTR [rdi+3456], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4320]
	vpermq ymm9, ymm4, 0
	vpblendd ymm4, ymm4, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 170
	vmovdqu YMMWORD PTR [rdi+3488], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4352]
	vpermq ymm9, ymm5, 0
	vpblendd ymm5, ymm5, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 170
	vmovdqu YMMWORD PTR [rdi+3520], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4384]
	vpermq ymm9, ymm6, 0
	vpblendd ymm6, ymm6, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 170
	vmovdqu YMMWORD PTR [rdi+3552], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4416]
	vpermq ymm9, ymm7, 0
	vpblendd ymm7, ymm7, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 170
	vmovdqu YMMWORD PTR [rdi+3584], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4448]
	vpermq ymm9, ymm8, 0
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpblendd ymm0, ymm15, ymm0, 15
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vpblendd ymm1, ymm15, ymm1, 15
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vpblendd ymm2, ymm15, ymm2, 15
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vpblendd ymm3, ymm15, ymm3, 15
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vpblendd ymm4, ymm15, ymm4, 15
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vpblendd ymm5, ymm15, ymm5, 15
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vpblendd ymm6, ymm15, ymm6, 15
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vpblendd ymm7, ymm15, ymm7, 15
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vpblendd ymm8, ymm15, ymm8, 15
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vmovdqu ymm15, YMMWORD PTR [rdi+4192]
	vmovdqu YMMWORD PTR [rdx], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4224]
	vmovdqu YMMWORD PTR [rdx+32], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4256]
	vmovdqu YMMWORD PTR [rdx+64], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4288]
	vmovdqu YMMWORD PTR [rdx+96], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4320]
	vmovdqu YMMWORD PTR [rdx+128], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4352]
	vmovdqu YMMWORD PTR [rdx+160], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4384]
	vmovdqu YMMWORD PTR [rdx+192], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4416]
	vmovdqu YMMWORD PTR [rdx+224], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4448]
	vmovdqu YMMWORD PTR [rdx+256], ymm15
	test rbx, rbx
	ret
	.cfi_endproc
	.p2align 6
