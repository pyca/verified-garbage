// The functions of `src/internal/vg_p521_table_entry_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_table_entry_ifma:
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
	shl rdx, 1
	add rax, rdx
	shl rdx, 2
	add rdx, rax
	add rdx, rdi
	add rdx, 5728
	vmovdqu64 ymm22, YMMWORD PTR [rdx]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+32]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+64]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+96]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+128]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+160]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+192]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+224]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+256]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+288]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+320]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm22
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 0
	vmovdqu64 ymm11, YMMWORD PTR [rdi+4384]
	vpternlogq ymm11, ymm0, ymm29, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 0
	vmovdqu64 ymm12, YMMWORD PTR [rdi+4416]
	vpternlogq ymm12, ymm1, ymm29, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 0
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4448]
	vpternlogq ymm13, ymm2, ymm29, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 0
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4480]
	vpternlogq ymm14, ymm3, ymm29, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 0
	vmovdqu64 ymm15, YMMWORD PTR [rdi+4512]
	vpternlogq ymm15, ymm4, ymm29, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+4544]
	vpternlogq ymm16, ymm5, ymm29, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 0
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4576]
	vpternlogq ymm17, ymm6, ymm29, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 0
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4608]
	vpternlogq ymm18, ymm7, ymm29, 216
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 0
	vmovdqu64 ymm19, YMMWORD PTR [rdi+4640]
	vpternlogq ymm19, ymm8, ymm29, 216
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vpermq ymm9, ymm9, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+4672]
	vpternlogq ymm20, ymm9, ymm29, 216
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 0
	vmovdqu64 ymm21, YMMWORD PTR [rdi+4704]
	vpternlogq ymm21, ymm10, ymm29, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vpermq ymm22, ymm0, 170
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4384]
	vpermq ymm11, ymm0, 0
	vpternlogq ymm0, ymm23, ymm29, 216
	vpermq ymm22, ymm1, 170
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4416]
	vpermq ymm12, ymm1, 0
	vpternlogq ymm1, ymm23, ymm29, 216
	vpermq ymm22, ymm2, 170
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4448]
	vpermq ymm13, ymm2, 0
	vpternlogq ymm2, ymm23, ymm29, 216
	vpermq ymm22, ymm3, 170
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4480]
	vpermq ymm14, ymm3, 0
	vpternlogq ymm3, ymm23, ymm29, 216
	vpermq ymm22, ymm4, 170
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4512]
	vpermq ymm15, ymm4, 0
	vpternlogq ymm4, ymm23, ymm29, 216
	vpermq ymm22, ymm5, 170
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4544]
	vpermq ymm16, ymm5, 0
	vpternlogq ymm5, ymm23, ymm29, 216
	vpermq ymm22, ymm6, 170
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4576]
	vpermq ymm17, ymm6, 0
	vpternlogq ymm6, ymm23, ymm29, 216
	vpermq ymm22, ymm7, 170
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4608]
	vpermq ymm18, ymm7, 0
	vpternlogq ymm7, ymm23, ymm29, 216
	vpermq ymm22, ymm8, 170
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4640]
	vpermq ymm19, ymm8, 0
	vpternlogq ymm8, ymm23, ymm29, 216
	vpermq ymm22, ymm9, 170
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4672]
	vpermq ymm20, ymm9, 0
	vpternlogq ymm9, ymm23, ymm29, 216
	vpermq ymm22, ymm10, 170
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4704]
	vpermq ymm21, ymm10, 0
	vpternlogq ymm10, ymm23, ymm29, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10+176]
	vpandq ymm0, ymm0, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpandq ymm1, ymm1, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpandq ymm2, ymm2, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpandq ymm3, ymm3, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpandq ymm4, ymm4, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpandq ymm5, ymm5, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpandq ymm6, ymm6, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpandq ymm7, ymm7, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpandq ymm8, ymm8, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpandq ymm9, ymm9, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpandq ymm10, ymm10, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vmovdqu64 YMMWORD PTR [rdx], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vmovdqu64 YMMWORD PTR [rdx+32], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vmovdqu64 YMMWORD PTR [rdx+64], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vmovdqu64 YMMWORD PTR [rdx+96], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vmovdqu64 YMMWORD PTR [rdx+128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vmovdqu64 YMMWORD PTR [rdx+160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vmovdqu64 YMMWORD PTR [rdx+192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vmovdqu64 YMMWORD PTR [rdx+224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vmovdqu64 YMMWORD PTR [rdx+256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdx+288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vmovdqu64 YMMWORD PTR [rdx+320], ymm22
	test rbx, rbx
	ret
	.cfi_endproc
	.p2align 6
