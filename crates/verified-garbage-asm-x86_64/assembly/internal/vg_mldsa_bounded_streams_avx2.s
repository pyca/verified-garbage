// The functions of `src/internal/vg_mldsa_bounded_streams_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bounded_streams_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r8d, ecx
	mov r9d, esi
	mov r10, rdi
	mov r11, rdx
	mov rdi, rdx
	add rdi, 9216
20:
	mov rax, QWORD PTR [r10]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi], ymm0
	mov rax, QWORD PTR [r10+8]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	mov rax, QWORD PTR [r10+16]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+64], ymm0
	mov rax, QWORD PTR [r10+24]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+96], ymm0
	mov rax, QWORD PTR [r10+32]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+128], ymm0
	mov rax, QWORD PTR [r10+40]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+160], ymm0
	mov rax, QWORD PTR [r10+48]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+192], ymm0
	mov rax, QWORD PTR [r10+56]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+224], ymm0
	mov eax, r9d
	add eax, 2031616
	mov QWORD PTR [rdi+256], rax
	mov eax, r9d
	add eax, 2031615
	mov QWORD PTR [rdi+264], rax
	mov eax, r9d
	add eax, 2031614
	mov QWORD PTR [rdi+272], rax
	mov eax, r9d
	add eax, 2031613
	mov QWORD PTR [rdi+280], rax
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rdi+288], ymm0
	vmovdqu YMMWORD PTR [rdi+320], ymm0
	vmovdqu YMMWORD PTR [rdi+352], ymm0
	vmovdqu YMMWORD PTR [rdi+384], ymm0
	vmovdqu YMMWORD PTR [rdi+416], ymm0
	vmovdqu YMMWORD PTR [rdi+448], ymm0
	vmovdqu YMMWORD PTR [rdi+480], ymm0
	vmovdqu YMMWORD PTR [rdi+544], ymm0
	vmovdqu YMMWORD PTR [rdi+576], ymm0
	vmovdqu YMMWORD PTR [rdi+608], ymm0
	vmovdqu YMMWORD PTR [rdi+640], ymm0
	vmovdqu YMMWORD PTR [rdi+672], ymm0
	vmovdqu YMMWORD PTR [rdi+704], ymm0
	vmovdqu YMMWORD PTR [rdi+736], ymm0
	vmovdqu YMMWORD PTR [rdi+768], ymm0
	movabs rax, -9223372036854775808
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+512], ymm0
	mov rsi, rdi
	add rsi, 800
	call {vg_keccak_f1600x4_avx2}
	mov rsi, rdi
	mov rcx, r11
	add rcx, 840
	mov edx, 5
21:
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
	vmovdqu YMMWORD PTR [rcx], ymm4
	vmovdqu YMMWORD PTR [rcx+2304], ymm2
	vmovdqu YMMWORD PTR [rcx+1152], ymm3
	vmovdqu YMMWORD PTR [rcx+3456], ymm0
	add rsi, 128
	add rcx, 32
	sub rdx, 1
	jne 21b
	mov rsi, rdi
	add rsi, 800
	call {vg_keccak_f1600x4_avx2}
	mov rsi, rdi
	mov rcx, r11
	add rcx, 976
	mov edx, 5
22:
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
	vmovdqu YMMWORD PTR [rcx], ymm4
	vmovdqu YMMWORD PTR [rcx+2304], ymm2
	vmovdqu YMMWORD PTR [rcx+1152], ymm3
	vmovdqu YMMWORD PTR [rcx+3456], ymm0
	add rsi, 128
	add rcx, 32
	sub rdx, 1
	jne 22b
	mov rsi, rdi
	mov rcx, r11
	add rcx, 0
	mov edx, 7
23:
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
	vmovdqu YMMWORD PTR [rcx], ymm4
	vmovdqu YMMWORD PTR [rcx+2304], ymm2
	vmovdqu YMMWORD PTR [rcx+1152], ymm3
	vmovdqu YMMWORD PTR [rcx+3456], ymm0
	add rsi, 128
	add rcx, 32
	sub rdx, 1
	jne 23b
	add r11, 4608
	sub r9d, 4
	sub r8, 1
	jne 20b
	vzeroupper
	mov eax, 1
	ret
	.cfi_endproc
	.p2align 6
