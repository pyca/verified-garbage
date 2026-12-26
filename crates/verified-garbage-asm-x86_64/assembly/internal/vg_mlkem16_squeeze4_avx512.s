// The functions of `src/internal/vg_mlkem16_squeeze4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_squeeze4_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rdi, rbx
	mov rsi, rbx
	add rsi, 800
	call {vg_keccak_f1600x4_avx512vl}
	vmovdqu ymm0, YMMWORD PTR [rbx]
	vmovdqu ymm1, YMMWORD PTR [rbx+64]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rbx+32]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rbx+32]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rbx+96]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rbx+96]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r15], ymm4
	vmovdqu YMMWORD PTR [r15+1008], ymm2
	vmovdqu YMMWORD PTR [r15+504], ymm3
	vmovdqu YMMWORD PTR [r15+1512], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+128]
	vmovdqu ymm1, YMMWORD PTR [rbx+192]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rbx+160]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rbx+160]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rbx+224]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rbx+224]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r15+32], ymm4
	vmovdqu YMMWORD PTR [r15+1040], ymm2
	vmovdqu YMMWORD PTR [r15+536], ymm3
	vmovdqu YMMWORD PTR [r15+1544], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+256]
	vmovdqu ymm1, YMMWORD PTR [rbx+320]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rbx+288]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rbx+288]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rbx+352]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rbx+352]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r15+64], ymm4
	vmovdqu YMMWORD PTR [r15+1072], ymm2
	vmovdqu YMMWORD PTR [r15+568], ymm3
	vmovdqu YMMWORD PTR [r15+1576], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+384]
	vmovdqu ymm1, YMMWORD PTR [rbx+448]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rbx+416]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rbx+416]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rbx+480]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rbx+480]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r15+96], ymm4
	vmovdqu YMMWORD PTR [r15+1104], ymm2
	vmovdqu YMMWORD PTR [r15+600], ymm3
	vmovdqu YMMWORD PTR [r15+1608], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+512]
	vmovdqu ymm1, YMMWORD PTR [rbx+576]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rbx+544]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rbx+544]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rbx+608]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rbx+608]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r15+128], ymm4
	vmovdqu YMMWORD PTR [r15+1136], ymm2
	vmovdqu YMMWORD PTR [r15+632], ymm3
	vmovdqu YMMWORD PTR [r15+1640], ymm0
	mov rax, QWORD PTR [rbx+640]
	mov QWORD PTR [r15+160], rax
	mov rax, QWORD PTR [rbx+648]
	mov QWORD PTR [r15+664], rax
	mov rax, QWORD PTR [rbx+656]
	mov QWORD PTR [r15+1168], rax
	mov rax, QWORD PTR [rbx+664]
	mov QWORD PTR [r15+1672], rax
	ret
	.cfi_endproc
	.p2align 6
