// The functions of `src/internal/vg_inv6_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv6_avx2:
	add rdi, 2568
	mov QWORD PTR [rdi+1248], rbx
	mov QWORD PTR [rdi+1256], r12
	mov QWORD PTR [rdi+1264], r13
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+8], 18
	movabs rax, 8589934591
	mov QWORD PTR [rdi+160], rax
	movabs rax, 1152921504606846976
	mov QWORD PTR [rdi], rax
	movabs rax, 4611686018427387904
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+256], ymm0
	movabs rax, 4611686014132420608
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+288], ymm0
	mov edx, 1073741823
	vmovq xmm0, rdx
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+320], ymm0
	vmovq xmm0, rdx
	vpbroadcastq ymm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vinserti128 ymm0, ymm1, xmm0, 1
	vmovdqu YMMWORD PTR [rdi+352], ymm0
	mov rax, QWORD PTR [rdi+1480]
	and rax, rdx
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vinserti128 ymm0, ymm1, xmm0, 1
	vmovdqu YMMWORD PTR [rdi+384], ymm0
	vmovdqu ymm12, YMMWORD PTR [rdi+320]
	vmovq xmm0, QWORD PTR [rdi-1688]
	vmovq xmm8, QWORD PTR [rdi-1640]
	vpunpcklqdq xmm0, xmm0, xmm8
	vmovq xmm1, QWORD PTR [rdi-1064]
	vpxor xmm8, xmm8, xmm8
	vpunpcklqdq xmm1, xmm8, xmm1
	vinserti128 ymm2, ymm0, xmm1, 1
	vmovq xmm0, QWORD PTR [rdi-1680]
	vmovq xmm8, QWORD PTR [rdi-1632]
	vpunpcklqdq xmm0, xmm0, xmm8
	vmovq xmm1, QWORD PTR [rdi-1056]
	vpxor xmm8, xmm8, xmm8
	vpunpcklqdq xmm1, xmm8, xmm1
	vinserti128 ymm3, ymm0, xmm1, 1
	vmovq xmm0, QWORD PTR [rdi-1672]
	vmovq xmm8, QWORD PTR [rdi-1624]
	vpunpcklqdq xmm0, xmm0, xmm8
	vmovq xmm1, QWORD PTR [rdi-1048]
	vpxor xmm8, xmm8, xmm8
	vpunpcklqdq xmm1, xmm8, xmm1
	vinserti128 ymm4, ymm0, xmm1, 1
	vmovq xmm0, QWORD PTR [rdi-1664]
	vmovq xmm8, QWORD PTR [rdi-1616]
	vpunpcklqdq xmm0, xmm0, xmm8
	vmovq xmm1, QWORD PTR [rdi-1040]
	vpxor xmm8, xmm8, xmm8
	vpunpcklqdq xmm1, xmm8, xmm1
	vinserti128 ymm5, ymm0, xmm1, 1
	vmovq xmm0, QWORD PTR [rdi-1656]
	vmovq xmm8, QWORD PTR [rdi-1608]
	vpunpcklqdq xmm0, xmm0, xmm8
	vmovq xmm1, QWORD PTR [rdi-1032]
	vpxor xmm8, xmm8, xmm8
	vpunpcklqdq xmm1, xmm8, xmm1
	vinserti128 ymm6, ymm0, xmm1, 1
	vmovq xmm0, QWORD PTR [rdi-1648]
	vmovq xmm8, QWORD PTR [rdi-1600]
	vpunpcklqdq xmm0, xmm0, xmm8
	vmovq xmm1, QWORD PTR [rdi-1024]
	vpxor xmm8, xmm8, xmm8
	vpunpcklqdq xmm1, xmm8, xmm1
	vinserti128 ymm7, ymm0, xmm1, 1
	vpand ymm0, ymm2, ymm12
	vmovdqu YMMWORD PTR [rdi+416], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+832], ymm1
	vpsrlq ymm0, ymm2, 30
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+448], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+864], ymm1
	vpsrlq ymm0, ymm2, 60
	vpsllq ymm1, ymm3, 4
	vpor ymm0, ymm0, ymm1
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+480], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+896], ymm1
	vpsrlq ymm0, ymm3, 26
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+512], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+928], ymm1
	vpsrlq ymm0, ymm3, 56
	vpsllq ymm1, ymm4, 8
	vpor ymm0, ymm0, ymm1
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+544], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+960], ymm1
	vpsrlq ymm0, ymm4, 22
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+576], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+992], ymm1
	vpsrlq ymm0, ymm4, 52
	vpsllq ymm1, ymm5, 12
	vpor ymm0, ymm0, ymm1
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+608], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+1024], ymm1
	vpsrlq ymm0, ymm5, 18
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+640], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+1056], ymm1
	vpsrlq ymm0, ymm5, 48
	vpsllq ymm1, ymm6, 16
	vpor ymm0, ymm0, ymm1
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+672], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+1088], ymm1
	vpsrlq ymm0, ymm6, 14
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+704], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+1120], ymm1
	vpsrlq ymm0, ymm6, 44
	vpsllq ymm1, ymm7, 20
	vpor ymm0, ymm0, ymm1
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+736], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+1152], ymm1
	vpsrlq ymm0, ymm7, 10
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+768], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+1184], ymm1
	vpsrlq ymm0, ymm7, 40
	vpand ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+800], ymm0
	vpermq ymm1, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+1216], ymm1
	vpxor ymm0, ymm0, ymm0
	vpxor ymm1, ymm1, ymm1
	vpxor ymm3, ymm3, ymm3
	mov eax, 1073741824
	vmovq xmm2, rax
	vpbroadcastq ymm2, xmm2
	mov rax, QWORD PTR [rdi-1688]
	mov rdx, QWORD PTR [rdi-1640]
	mov r12, rax
	and r12d, 67108863
	lea r13, QWORD PTR [r12+r12*2]
	xor r13, 2
	mov r14, r12
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov r14, r12
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov r14, r12
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov QWORD PTR [rdi+48], r13
	mov r14, r12
	shl r14, 6
	mov QWORD PTR [rdi+120], r14
	mov r14, rdx
	and r14d, 67108863
	mov QWORD PTR [rdi+24], r14
	shl r14, 7
	or r14, QWORD PTR [rdi]
	mov QWORD PTR [rdi+128], r14
	mov r14, QWORD PTR [rdi-1680]
	shld r14, rax, 38
	mov QWORD PTR [rdi+32], r14
	mov r14, QWORD PTR [rdi-1632]
	shld r14, rdx, 38
	mov QWORD PTR [rdi+40], r14
	mov r15, rax
	and r15d, 33554431
	mov r9, r15
	shl r9, 6
	mov r14, rdx
	and r14d, 33554431
	mov QWORD PTR [rdi+72], r14
	shl r14, 7
	or r14, QWORD PTR [rdi]
	mov rcx, r14
	xor edx, edx
	xor r13d, r13d
	mov r14d, 67108864
	xor r10d, r10d
	vpxor ymm4, ymm4, ymm4
	vpxor ymm5, ymm5, ymm5
	vmovdqu ymm14, YMMWORD PTR [rdi+608]
	vpsllq ymm14, ymm14, 30
	vpaddq ymm14, ymm14, YMMWORD PTR [rdi+576]
	vpaddq ymm6, ymm14, YMMWORD PTR [rdi+256]
	vmovdqu ymm14, YMMWORD PTR [rdi+640]
	vpsllq ymm14, ymm14, 30
	vpaddq ymm7, ymm14, YMMWORD PTR [rdi+288]
20:
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	vmovdqu ymm8, YMMWORD PTR [rdi+672]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1088]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1056]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+608], ymm11
	mov QWORD PTR [rdi+104], r13
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	mov QWORD PTR [rdi+112], r14
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	mov r12, QWORD PTR [rdi+24]
	imul r13, r12
	mov r12, QWORD PTR [rdi+120]
	and r12, -64
	shl r12, 20
	sub r12, r13
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r13, QWORD PTR [rdi+48]
	imul r12, r13
	shl r12, 32
	sar r12, 32
	mov QWORD PTR [rdi+88], r12
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	vmovdqu ymm8, YMMWORD PTR [rdi+704]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1120]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1088]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+640], ymm11
	mov r12, QWORD PTR [rdi+24]
	imul r14, r12
	mov r12, QWORD PTR [rdi+128]
	and r12, -128
	shl r12, 19
	sub r12, r14
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov r13, QWORD PTR [rdi+48]
	imul r12, r13
	shl r12, 32
	sar r12, 32
	mov QWORD PTR [rdi+96], r12
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	vmovq xmm8, QWORD PTR [rdi+88]
	vmovq xmm9, QWORD PTR [rdi+104]
	vpunpcklqdq xmm8, xmm8, xmm9
	vmovdqu XMMWORD PTR [rdi+176], xmm8
	vpshufd xmm8, xmm8, 78
	vmovdqu XMMWORD PTR [rdi+208], xmm8
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	vmovq xmm8, QWORD PTR [rdi+96]
	vmovq xmm9, QWORD PTR [rdi+112]
	vpunpcklqdq xmm8, xmm8, xmm9
	vmovdqu XMMWORD PTR [rdi+192], xmm8
	vpshufd xmm8, xmm8, 78
	vmovdqu XMMWORD PTR [rdi+224], xmm8
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	vmovdqu ymm8, YMMWORD PTR [rdi+736]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1120]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+672], ymm11
	lea r13, QWORD PTR [r15+r15*2]
	xor r13, 2
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	vmovdqu ymm8, YMMWORD PTR [rdi+768]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1184]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1152]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+704], ymm11
	mov QWORD PTR [rdi+80], r13
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	mov r12, QWORD PTR [rdi+120]
	sar r12, 6
	mov r14, QWORD PTR [rdi+104]
	shl r14, 27
	sub r12, r14
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	mov r14, QWORD PTR [rdi+88]
	mov r15, QWORD PTR [rdi+32]
	imul r14, r15
	add r12, r14
	mov r14, QWORD PTR [rdi+104]
	mov r15, QWORD PTR [rdi+40]
	imul r14, r15
	add r12, r14
	sar r12, 25
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	imul r12, r13
	mov r14, r12
	shl r14, 25
	inc r14
	mov QWORD PTR [rdi+136], r14
	mov r14, QWORD PTR [rdi+72]
	imul r14, r12
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	vmovdqu ymm8, YMMWORD PTR [rdi+800]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1216]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1184]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+736], ymm11
	mov r15, QWORD PTR [rdi+128]
	sar r15, 7
	mov r13, QWORD PTR [rdi+112]
	shl r13, 27
	sub r15, r13
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov r12, QWORD PTR [rdi+96]
	mov r13, QWORD PTR [rdi+32]
	imul r12, r13
	add r15, r12
	mov r12, QWORD PTR [rdi+112]
	mov r13, QWORD PTR [rdi+40]
	imul r12, r13
	add r15, r12
	sar r15, 25
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	sub r15, r14
	shl r15, 6
	mov QWORD PTR [rdi+144], r15
	add r15, r15
	mov QWORD PTR [rdi+152], r15
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	vpxor ymm14, ymm14, ymm14
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1216]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+768], ymm11
	vpsrlq ymm11, ymm6, 30
	vmovdqu YMMWORD PTR [rdi+800], ymm11
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	movabs r12, 8589934592
	lea r13, QWORD PTR [r9+r12*1]
	sar r13, 34
	lea r14, QWORD PTR [rbx+r12*2]
	sar r14, 35
	mov r15, r9
	mov rax, rbx
	mov r11, r8
	mov rcx, QWORD PTR [rdi+136]
	and r9, -64
	imul r9, rcx
	mov rdx, QWORD PTR [rdi+144]
	imul rdx, r13
	add r9, rdx
	mov r9d, r9d
	mov rbx, rax
	and rbx, -128
	imul rbx, rcx
	mov rdx, QWORD PTR [rdi+152]
	imul rdx, r14
	add rbx, rdx
	and rbx, QWORD PTR [rdi+160]
	or rbx, QWORD PTR [rdi]
	mov r12, r9
	shr r12, 6
	mov rdx, rbx
	shr rdx, 7
	and edx, 67108863
	mov QWORD PTR [rdi+24], rdx
	mov rcx, QWORD PTR [rdi+72]
	mov rsi, rcx
	imul rcx, r13
	and r15, -64
	shl r15, 19
	sub r15, rcx
	mov rdx, QWORD PTR [rdi+80]
	imul r15, rdx
	shl r15, 32
	sar r15, 32
	imul rsi, r14
	and rax, -128
	shl rax, 18
	sub rax, rsi
	imul rax, rdx
	shl rax, 32
	sar rax, 32
	vmovq xmm8, r15
	vmovq xmm13, rax
	vpunpcklqdq xmm8, xmm8, xmm13
	vmovq xmm9, r13
	vmovq xmm13, r14
	vpunpcklqdq xmm9, xmm9, xmm13
	vpmuldq xmm14, xmm8, XMMWORD PTR [rdi+176]
	vpmuldq xmm11, xmm9, XMMWORD PTR [rdi+192]
	vpaddq xmm14, xmm14, xmm11
	vpmuldq xmm13, xmm8, XMMWORD PTR [rdi+208]
	vpmuldq xmm11, xmm9, XMMWORD PTR [rdi+224]
	vpaddq xmm13, xmm13, xmm11
	vinserti128 ymm14, ymm14, xmm14, 1
	vinserti128 ymm13, ymm13, xmm13, 1
	vpsllq ymm0, ymm14, 9
	vpand ymm0, ymm0, ymm12
	vpsrlq ymm2, ymm14, 21
	vpsllq ymm1, ymm13, 9
	vpand ymm1, ymm1, ymm12
	vpsrlq ymm3, ymm13, 21
	mov rax, QWORD PTR [rdi+8]
	sub rax, 1
	mov QWORD PTR [rdi+8], rax
	je 21f
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, r11
	sar rdx, 63
	lea rsi, QWORD PTR [r11+1]
	mov r8, r11
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	lea r13, QWORD PTR [r12+r12*2]
	xor r13, 2
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov r11, rcx
	sar r11, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, r11
	cmovb rdx, r8
	xor rbx, rax
	sub r11, rbx
	vmovdqu ymm8, YMMWORD PTR [rdi+416]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpaddq ymm6, ymm14, YMMWORD PTR [rdi+256]
	vpmuludq ymm4, ymm6, YMMWORD PTR [rdi+384]
	vpand ymm4, ymm4, YMMWORD PTR [rdi+352]
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+832]
	vpaddq ymm6, ymm6, ymm13
	mov r14, r12
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rcx, r9
	test r11, 128
	cmove rcx, r10
	mov rsi, r11
	sar rsi, 1
	mov rbx, rdx
	sar rbx, 63
	lea rax, QWORD PTR [rdx+1]
	mov r8, rdx
	neg r8
	cmp rbx, rcx
	cmovb r9, rsi
	cmovb rax, r8
	xor rcx, rbx
	sub rsi, rcx
	mov r14, r12
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov r11, r9
	test rsi, 128
	cmove r11, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, r11
	cmovb r9, rdx
	cmovb rbx, r8
	xor r11, rcx
	sub rdx, r11
	mov r14, r12
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov r11, rbx
	sar r11, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp r11, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, r11
	sub rax, rsi
	vmovdqu ymm8, YMMWORD PTR [rdi+448]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+864]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpmuludq ymm5, ymm6, YMMWORD PTR [rdi+384]
	vpand ymm5, ymm5, YMMWORD PTR [rdi+352]
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+832]
	vpaddq ymm6, ymm6, ymm13
	mov QWORD PTR [rdi+48], r13
	mov rdx, r9
	test rax, 128
	cmove rdx, r10
	mov rbx, rax
	sar rbx, 1
	mov rsi, rcx
	sar rsi, 63
	lea r11, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb r11, r8
	xor rdx, rsi
	sub rbx, rdx
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, r11
	sar rdx, 63
	lea rsi, QWORD PTR [r11+1]
	mov r8, r11
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov r11, rcx
	sar r11, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, r11
	cmovb rdx, r8
	xor rbx, rax
	sub r11, rbx
	vmovdqu ymm8, YMMWORD PTR [rdi+480]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+896]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+864]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+416], ymm11
	mov rcx, r9
	test r11, 128
	cmove rcx, r10
	mov rsi, r11
	sar rsi, 1
	mov rbx, rdx
	sar rbx, 63
	lea rax, QWORD PTR [rdx+1]
	mov r8, rdx
	neg r8
	cmp rbx, rcx
	cmovb r9, rsi
	cmovb rax, r8
	xor rcx, rbx
	sub rsi, rcx
	mov r11, r9
	test rsi, 128
	cmove r11, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, r11
	cmovb r9, rdx
	cmovb rbx, r8
	xor r11, rcx
	sub rdx, r11
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov r11, rbx
	sar r11, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp r11, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, r11
	sub rax, rsi
	vmovdqu ymm8, YMMWORD PTR [rdi+512]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+928]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+896]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+448], ymm11
	mov rdx, r9
	test rax, 128
	cmove rdx, r10
	mov rbx, rax
	sar rbx, 1
	mov rsi, rcx
	sar rsi, 63
	lea r11, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb r11, r8
	xor rdx, rsi
	sub rbx, rdx
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, r11
	sar rdx, 63
	lea rsi, QWORD PTR [r11+1]
	mov r8, r11
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov r11, rcx
	sar r11, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, r11
	cmovb rdx, r8
	xor rbx, rax
	sub r11, rbx
	vmovdqu ymm8, YMMWORD PTR [rdi+544]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+960]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+928]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+480], ymm11
	mov rcx, r9
	test r11, 128
	cmove rcx, r10
	mov rsi, r11
	sar rsi, 1
	mov rbx, rdx
	sar rbx, 63
	lea rax, QWORD PTR [rdx+1]
	mov r8, rdx
	neg r8
	cmp rbx, rcx
	cmovb r9, rsi
	cmovb rax, r8
	xor rcx, rbx
	sub rsi, rcx
	mov r11, r9
	test rsi, 128
	cmove r11, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, r11
	cmovb r9, rdx
	cmovb rbx, r8
	xor r11, rcx
	sub rdx, r11
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov r11, rbx
	sar r11, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp r11, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, r11
	sub rax, rsi
	vmovdqu ymm8, YMMWORD PTR [rdi+576]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+992]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+960]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+512], ymm11
	mov rdx, r9
	test rax, 128
	cmove rdx, r10
	mov rbx, rax
	sar rbx, 1
	mov rsi, rcx
	sar rsi, 63
	lea r11, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb r11, r8
	xor rdx, rsi
	sub rbx, rdx
	mov r14, QWORD PTR [rdi+416]
	shr r14, 26
	mov r15, QWORD PTR [rdi+448]
	shl r15, 4
	or r14, r15
	mov r15, QWORD PTR [rdi+480]
	shl r15, 34
	or r14, r15
	mov QWORD PTR [rdi+32], r14
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, r11
	sar rdx, 63
	lea rsi, QWORD PTR [r11+1]
	mov r8, r11
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov r14, QWORD PTR [rdi+424]
	shr r14, 26
	mov r15, QWORD PTR [rdi+456]
	shl r15, 4
	or r14, r15
	mov r15, QWORD PTR [rdi+488]
	shl r15, 34
	or r14, r15
	mov QWORD PTR [rdi+40], r14
	vmovdqu ymm8, YMMWORD PTR [rdi+608]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1024]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+992]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+544], ymm11
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov r11, rcx
	sar r11, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, r11
	cmovb rdx, r8
	xor rbx, rax
	sub r11, rbx
	mov r14, QWORD PTR [rdi+24]
	imul r14, r13
	mov r15, QWORD PTR [rdi+32]
	imul r14, r15
	mov rcx, r9
	test r11, 128
	cmove rcx, r10
	mov rsi, r11
	sar rsi, 1
	mov rbx, rdx
	sar rbx, 63
	lea rax, QWORD PTR [rdx+1]
	mov r8, rdx
	neg r8
	cmp rbx, rcx
	cmovb r9, rsi
	cmovb rax, r8
	xor rcx, rbx
	sub rsi, rcx
	mov r15, QWORD PTR [rdi+40]
	sub r15, r14
	and r15d, 33554431
	mov r11, r9
	test rsi, 128
	cmove r11, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, r11
	cmovb r9, rdx
	cmovb rbx, r8
	xor r11, rcx
	sub rdx, r11
	shl r15, 6
	mov QWORD PTR [rdi+56], r15
	add r15, r15
	mov QWORD PTR [rdi+64], r15
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov r11, rbx
	sar r11, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp r11, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, r11
	sub rax, rsi
	vmovdqu ymm8, YMMWORD PTR [rdi+640]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1056]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1024]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+576], ymm11
	mov rdx, r9
	test rax, 128
	cmove rdx, r10
	mov rbx, rax
	sar rbx, 1
	mov rsi, rcx
	sar rsi, 63
	lea r11, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb r11, r8
	xor rdx, rsi
	sub rbx, rdx
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, r11
	sar rdx, 63
	lea rsi, QWORD PTR [r11+1]
	mov r8, r11
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov r11, rcx
	sar r11, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, r11
	cmovb rdx, r8
	xor rbx, rax
	sub r11, rbx
	movabs r12, 4294967296
	lea r13, QWORD PTR [r9+r12*1]
	sar r13, 33
	lea r14, QWORD PTR [r11+r12*2]
	sar r14, 34
	mov QWORD PTR [rdi+120], r9
	mov QWORD PTR [rdi+128], r11
	mov r15, QWORD PTR [rdi+56]
	imul r15, r13
	add r15, r9
	and r15d, 2147483584
	mov r12, QWORD PTR [rdi+64]
	imul r12, r14
	add r12, r11
	and r12d, -128
	mov r9, r15
	mov rcx, r12
	or rcx, QWORD PTR [rdi]
	shr r15, 6
	shr r12, 7
	mov QWORD PTR [rdi+72], r12
	cmp QWORD PTR [rdi+8], 0
21:
	jne 20b
	vmovdqu ymm8, YMMWORD PTR [rdi+416]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpaddq ymm6, ymm14, YMMWORD PTR [rdi+256]
	vpmuludq ymm4, ymm6, YMMWORD PTR [rdi+384]
	vpand ymm4, ymm4, YMMWORD PTR [rdi+352]
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+832]
	vpaddq ymm6, ymm6, ymm13
	vmovdqu ymm8, YMMWORD PTR [rdi+448]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+864]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpmuludq ymm5, ymm6, YMMWORD PTR [rdi+384]
	vpand ymm5, ymm5, YMMWORD PTR [rdi+352]
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+832]
	vpaddq ymm6, ymm6, ymm13
	vmovdqu ymm8, YMMWORD PTR [rdi+480]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+896]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+864]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+416], ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+512]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+928]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+896]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+448], ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+544]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+960]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+928]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+480], ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+576]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+992]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+960]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+512], ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+608]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1024]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+992]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+544], ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+640]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1056]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1024]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+576], ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+672]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1088]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1056]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+608], ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+704]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1120]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1088]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+640], ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+736]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1120]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+672], ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+768]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1184]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1152]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+704], ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+800]
	vpshufd ymm9, ymm8, 78
	vpmuldq ymm14, ymm8, ymm0
	vpmuldq ymm11, ymm9, ymm1
	vpaddq ymm14, ymm14, ymm11
	vpmuldq ymm13, ymm4, YMMWORD PTR [rdi+1216]
	vpaddq ymm14, ymm14, ymm13
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1184]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpmuldq ymm7, ymm8, ymm2
	vpmuldq ymm11, ymm9, ymm3
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [rdi+288]
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+736], ymm11
	vpxor ymm14, ymm14, ymm14
	vpmuldq ymm13, ymm5, YMMWORD PTR [rdi+1216]
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm7
	vpsrlq ymm6, ymm6, 30
	vpaddq ymm6, ymm6, ymm14
	vpand ymm11, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+768], ymm11
	vpsrlq ymm11, ymm6, 30
	vmovdqu YMMWORD PTR [rdi+800], ymm11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	mov rax, QWORD PTR [rdi+432]
	add r8, rax
	mov rax, QWORD PTR [rdi+464]
	shl rax, 30
	add r8, rax
	mov rax, QWORD PTR [rdi+496]
	shl rax, 60
	add r8, rax
	mov rax, QWORD PTR [rdi+496]
	shr rax, 4
	add r9, rax
	mov rax, QWORD PTR [rdi+528]
	shl rax, 26
	add r9, rax
	mov rax, QWORD PTR [rdi+560]
	shl rax, 56
	add r9, rax
	mov rax, QWORD PTR [rdi+560]
	shr rax, 8
	add r10, rax
	mov rax, QWORD PTR [rdi+592]
	shl rax, 22
	add r10, rax
	mov rax, QWORD PTR [rdi+624]
	shl rax, 52
	add r10, rax
	mov rax, QWORD PTR [rdi+624]
	shr rax, 12
	add r11, rax
	mov rax, QWORD PTR [rdi+656]
	shl rax, 18
	add r11, rax
	mov rax, QWORD PTR [rdi+688]
	shl rax, 48
	add r11, rax
	mov rax, QWORD PTR [rdi+688]
	shr rax, 16
	add r12, rax
	mov rax, QWORD PTR [rdi+720]
	shl rax, 14
	add r12, rax
	mov rax, QWORD PTR [rdi+752]
	shl rax, 44
	add r12, rax
	mov rax, QWORD PTR [rdi+752]
	shr rax, 20
	add r13, rax
	mov rax, QWORD PTR [rdi+784]
	shl rax, 10
	add r13, rax
	mov rax, QWORD PTR [rdi+816]
	shl rax, 32
	sar rax, 32
	shl rax, 40
	add r13, rax
	mov rax, QWORD PTR [rdi+816]
	shl rax, 32
	sar rax, 32
	sar rax, 24
	add r14, rax
	mov rcx, QWORD PTR [rdi+416]
	shr ecx, 1
	and ecx, 1
	mov rdx, rcx
	neg rdx
	xor r8, rdx
	xor r9, rdx
	xor r10, rdx
	xor r11, rdx
	xor r12, rdx
	xor r13, rdx
	xor r14, rdx
	add r8, rcx
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov r15, QWORD PTR [rdi-1648]
	mov rsi, QWORD PTR [rdi-1656]
	shld r15, rsi, 5
	mov rdx, QWORD PTR [rdi-1664]
	shld rsi, rdx, 5
	mov rcx, QWORD PTR [rdi-1672]
	shld rdx, rcx, 5
	mov rbx, QWORD PTR [rdi-1680]
	shld rcx, rbx, 5
	mov rax, QWORD PTR [rdi-1688]
	shld rbx, rax, 5
	shl rax, 5
	add r8, rax
	adc r9, rbx
	adc r10, rcx
	adc r11, rdx
	adc r12, rsi
	adc r13, r15
	adc r14, 0
	mov r15, QWORD PTR [rdi-1648]
	shr r15, 59
	add r14, r15
	mov rdx, QWORD PTR [rdi+1480]
	imul rdx, r8
	and edx, 524287
	xor r15d, r15d
	mulx rcx, rax, QWORD PTR [rdi-1688]
	adcx r8, rax
	adox r9, rcx
	mulx rcx, rax, QWORD PTR [rdi-1680]
	adcx r9, rax
	adox r10, rcx
	mulx rcx, rax, QWORD PTR [rdi-1672]
	adcx r10, rax
	adox r11, rcx
	mulx rcx, rax, QWORD PTR [rdi-1664]
	adcx r11, rax
	adox r12, rcx
	mulx rcx, rax, QWORD PTR [rdi-1656]
	adcx r12, rax
	adox r13, rcx
	mulx rcx, rax, QWORD PTR [rdi-1648]
	adcx r13, rax
	adox r14, rcx
	mov eax, 0
	adcx r14, rax
	adox r15, rax
	adcx r15, rax
	shld r15, r14, 45
	shld r14, r13, 45
	shld r13, r12, 45
	shld r12, r11, 45
	shld r11, r10, 45
	shld r10, r9, 45
	shld r9, r8, 45
	mov rax, r9
	mov rbx, r10
	mov rcx, r11
	mov rdx, r12
	mov rsi, r13
	mov r8, r14
	sub rax, QWORD PTR [rdi-1688]
	sbb rbx, QWORD PTR [rdi-1680]
	sbb rcx, QWORD PTR [rdi-1672]
	sbb rdx, QWORD PTR [rdi-1664]
	sbb rsi, QWORD PTR [rdi-1656]
	sbb r8, QWORD PTR [rdi-1648]
	sbb r15, 0
	cmovb rax, r9
	mov QWORD PTR [rdi-1112], rax
	cmovb rbx, r10
	mov QWORD PTR [rdi-1104], rbx
	cmovb rcx, r11
	mov QWORD PTR [rdi-1096], rcx
	cmovb rdx, r12
	mov QWORD PTR [rdi-1088], rdx
	cmovb rsi, r13
	mov QWORD PTR [rdi-1080], rsi
	cmovb r8, r14
	mov QWORD PTR [rdi-1072], r8
	mov rbx, QWORD PTR [rdi+1248]
	mov r12, QWORD PTR [rdi+1256]
	mov r13, QWORD PTR [rdi+1264]
	mov r15, QWORD PTR [rdi+1272]
	sub rdi, 2568
	vzeroupper
	ret
	.p2align 6
