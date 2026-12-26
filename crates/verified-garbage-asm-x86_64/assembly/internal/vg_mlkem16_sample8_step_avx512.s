// The functions of `src/internal/vg_mlkem16_sample8_step_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_sample8_step_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_keccak_f1600x8_avx512}
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+64]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+32]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+32]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+96]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+96]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8], ymm4
	vmovdqu YMMWORD PTR [r8+1008], ymm2
	vmovdqu YMMWORD PTR [r8+504], ymm3
	vmovdqu YMMWORD PTR [r8+1512], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+128]
	vmovdqu ymm1, YMMWORD PTR [rdi+192]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+160]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+160]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+224]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+224]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+32], ymm4
	vmovdqu YMMWORD PTR [r8+1040], ymm2
	vmovdqu YMMWORD PTR [r8+536], ymm3
	vmovdqu YMMWORD PTR [r8+1544], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+256]
	vmovdqu ymm1, YMMWORD PTR [rdi+320]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+288]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+288]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+352]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+352]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+64], ymm4
	vmovdqu YMMWORD PTR [r8+1072], ymm2
	vmovdqu YMMWORD PTR [r8+568], ymm3
	vmovdqu YMMWORD PTR [r8+1576], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+384]
	vmovdqu ymm1, YMMWORD PTR [rdi+448]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+416]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+416]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+480]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+480]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+96], ymm4
	vmovdqu YMMWORD PTR [r8+1104], ymm2
	vmovdqu YMMWORD PTR [r8+600], ymm3
	vmovdqu YMMWORD PTR [r8+1608], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+512]
	vmovdqu ymm1, YMMWORD PTR [rdi+576]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+544]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+544]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+608]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+608]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+128], ymm4
	vmovdqu YMMWORD PTR [r8+1136], ymm2
	vmovdqu YMMWORD PTR [r8+632], ymm3
	vmovdqu YMMWORD PTR [r8+1640], ymm0
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [r8+160], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [r8+664], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [r8+1168], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [r8+1672], rax
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+64]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rsi+32]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rsi+32]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rsi+96]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rsi+96]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r9], ymm4
	vmovdqu YMMWORD PTR [r9+1008], ymm2
	vmovdqu YMMWORD PTR [r9+504], ymm3
	vmovdqu YMMWORD PTR [r9+1512], ymm0
	vmovdqu ymm0, YMMWORD PTR [rsi+128]
	vmovdqu ymm1, YMMWORD PTR [rsi+192]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rsi+160]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rsi+160]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rsi+224]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rsi+224]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r9+32], ymm4
	vmovdqu YMMWORD PTR [r9+1040], ymm2
	vmovdqu YMMWORD PTR [r9+536], ymm3
	vmovdqu YMMWORD PTR [r9+1544], ymm0
	vmovdqu ymm0, YMMWORD PTR [rsi+256]
	vmovdqu ymm1, YMMWORD PTR [rsi+320]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rsi+288]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rsi+288]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rsi+352]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rsi+352]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r9+64], ymm4
	vmovdqu YMMWORD PTR [r9+1072], ymm2
	vmovdqu YMMWORD PTR [r9+568], ymm3
	vmovdqu YMMWORD PTR [r9+1576], ymm0
	vmovdqu ymm0, YMMWORD PTR [rsi+384]
	vmovdqu ymm1, YMMWORD PTR [rsi+448]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rsi+416]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rsi+416]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rsi+480]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rsi+480]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r9+96], ymm4
	vmovdqu YMMWORD PTR [r9+1104], ymm2
	vmovdqu YMMWORD PTR [r9+600], ymm3
	vmovdqu YMMWORD PTR [r9+1608], ymm0
	vmovdqu ymm0, YMMWORD PTR [rsi+512]
	vmovdqu ymm1, YMMWORD PTR [rsi+576]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rsi+544]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rsi+544]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rsi+608]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rsi+608]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r9+128], ymm4
	vmovdqu YMMWORD PTR [r9+1136], ymm2
	vmovdqu YMMWORD PTR [r9+632], ymm3
	vmovdqu YMMWORD PTR [r9+1640], ymm0
	mov rax, QWORD PTR [rsi+640]
	mov QWORD PTR [r9+160], rax
	mov rax, QWORD PTR [rsi+648]
	mov QWORD PTR [r9+664], rax
	mov rax, QWORD PTR [rsi+656]
	mov QWORD PTR [r9+1168], rax
	mov rax, QWORD PTR [rsi+664]
	mov QWORD PTR [r9+1672], rax
	add r8, 168
	add r9, 168
	ret
	.cfi_endproc
	.p2align 6
