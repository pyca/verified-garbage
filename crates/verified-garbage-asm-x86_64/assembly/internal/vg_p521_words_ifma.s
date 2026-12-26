// The functions of `src/internal/vg_p521_words_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_words_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10]
	vpaddq ymm24, ymm7, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10]
	vpaddq ymm23, ymm8, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+32]
	vpaddq ymm22, ymm9, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10]
	vpaddq ymm21, ymm10, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm31, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+64]
	vpandq ymm19, ymm30, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm29, ymm18
	vmovdqu64 ymm17, YMMWORD PTR [r10+64]
	vpandq ymm17, ymm28, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [r10+64]
	vpandq ymm16, ymm27, ymm16
	vmovdqu64 ymm15, YMMWORD PTR [r10+96]
	vpandq ymm15, ymm26, ymm15
	vmovdqu64 ymm14, YMMWORD PTR [r10+64]
	vpandq ymm14, ymm25, ymm14
	vmovdqu64 ymm13, YMMWORD PTR [r10+64]
	vpandq ymm13, ymm24, ymm13
	vmovdqu64 ymm12, YMMWORD PTR [r10+96]
	vpandq ymm12, ymm23, ymm12
	vmovdqu64 ymm11, YMMWORD PTR [r10+64]
	vpandq ymm11, ymm22, ymm11
	vmovdqu64 ymm10, YMMWORD PTR [r10+64]
	vpandq ymm10, ymm21, ymm10
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 47
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 47
	vpsrlq ymm27, ymm27, 47
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 47
	vpsrlq ymm24, ymm24, 47
	vpsrlq ymm23, ymm23, 48
	vpsrlq ymm22, ymm22, 47
	vpsrlq ymm21, ymm21, 47
	vpaddq ymm0, ymm20, ymm21
	vpaddq ymm1, ymm19, ymm31
	vpaddq ymm2, ymm18, ymm30
	vpaddq ymm3, ymm17, ymm29
	vpaddq ymm4, ymm16, ymm28
	vpaddq ymm5, ymm15, ymm27
	vpaddq ymm6, ymm14, ymm26
	vpaddq ymm7, ymm13, ymm25
	vpaddq ymm8, ymm12, ymm24
	vpaddq ymm9, ymm11, ymm23
	vpaddq ymm10, ymm10, ymm22
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vzeroupper
	movq xmm10, rsi
	mov r8, QWORD PTR [rdi+4384]
	mov r9, QWORD PTR [rdi+4448]
	mov r10, r9
	shl r9, 31
	shr r10, 33
	mov r11, QWORD PTR [rdi+4512]
	mov rax, r11
	shl rax, 62
	shr r11, 2
	add r10, rax
	mov r12, QWORD PTR [rdi+4576]
	mov r13, r12
	shl r12, 29
	shr r13, 35
	mov r14, QWORD PTR [rdi+4640]
	mov rax, r14
	shl rax, 59
	shr r14, 5
	add r13, rax
	mov rcx, QWORD PTR [rdi+4704]
	shl rcx, 17
	shr rcx, 17
	mov rbx, rcx
	shl rcx, 26
	shr rbx, 38
	mov QWORD PTR [rdi+1072], r8
	mov QWORD PTR [rdi+1080], r9
	mov QWORD PTR [rdi+1088], r10
	mov QWORD PTR [rdi+1096], r11
	mov QWORD PTR [rdi+1104], r12
	mov QWORD PTR [rdi+1112], r13
	mov QWORD PTR [rdi+1120], r14
	mov QWORD PTR [rdi+1128], rcx
	mov QWORD PTR [rdi+1136], rbx
	mov r8, QWORD PTR [rdi+4416]
	mov r9, r8
	shl r8, 48
	shr r9, 16
	mov rax, QWORD PTR [rdi+4704]
	shr rax, 47
	add r8, rax
	mov r10, QWORD PTR [rdi+4480]
	shl r10, 15
	mov r11, QWORD PTR [rdi+4544]
	mov r12, r11
	shl r11, 45
	shr r12, 19
	mov r13, QWORD PTR [rdi+4608]
	shl r13, 12
	mov r14, QWORD PTR [rdi+4672]
	mov rcx, r14
	shl r14, 43
	shr rcx, 21
	xor ebx, ebx
	mov QWORD PTR [rdi+1992], r8
	mov QWORD PTR [rdi+2000], r9
	mov QWORD PTR [rdi+2008], r10
	mov QWORD PTR [rdi+2016], r11
	mov QWORD PTR [rdi+2024], r12
	mov QWORD PTR [rdi+2032], r13
	mov QWORD PTR [rdi+2040], r14
	mov QWORD PTR [rdi+2048], rcx
	mov QWORD PTR [rdi+2056], rbx
	mov r8, QWORD PTR [rdi+4392]
	mov r9, QWORD PTR [rdi+4456]
	mov r10, r9
	shl r9, 31
	shr r10, 33
	mov r11, QWORD PTR [rdi+4520]
	mov rax, r11
	shl rax, 62
	shr r11, 2
	add r10, rax
	mov r12, QWORD PTR [rdi+4584]
	mov r13, r12
	shl r12, 29
	shr r13, 35
	mov r14, QWORD PTR [rdi+4648]
	mov rax, r14
	shl rax, 59
	shr r14, 5
	add r13, rax
	mov rcx, QWORD PTR [rdi+4712]
	shl rcx, 17
	shr rcx, 17
	mov rbx, rcx
	shl rcx, 26
	shr rbx, 38
	mov QWORD PTR [rdi+1144], r8
	mov QWORD PTR [rdi+1152], r9
	mov QWORD PTR [rdi+1160], r10
	mov QWORD PTR [rdi+1168], r11
	mov QWORD PTR [rdi+1176], r12
	mov QWORD PTR [rdi+1184], r13
	mov QWORD PTR [rdi+1192], r14
	mov QWORD PTR [rdi+1200], rcx
	mov QWORD PTR [rdi+1208], rbx
	mov r8, QWORD PTR [rdi+4424]
	mov r9, r8
	shl r8, 48
	shr r9, 16
	mov rax, QWORD PTR [rdi+4712]
	shr rax, 47
	add r8, rax
	mov r10, QWORD PTR [rdi+4488]
	shl r10, 15
	mov r11, QWORD PTR [rdi+4552]
	mov r12, r11
	shl r11, 45
	shr r12, 19
	mov r13, QWORD PTR [rdi+4616]
	shl r13, 12
	mov r14, QWORD PTR [rdi+4680]
	mov rcx, r14
	shl r14, 43
	shr rcx, 21
	xor ebx, ebx
	mov QWORD PTR [rdi+2064], r8
	mov QWORD PTR [rdi+2072], r9
	mov QWORD PTR [rdi+2080], r10
	mov QWORD PTR [rdi+2088], r11
	mov QWORD PTR [rdi+2096], r12
	mov QWORD PTR [rdi+2104], r13
	mov QWORD PTR [rdi+2112], r14
	mov QWORD PTR [rdi+2120], rcx
	mov QWORD PTR [rdi+2128], rbx
	mov r8, QWORD PTR [rdi+4400]
	mov r9, QWORD PTR [rdi+4464]
	mov r10, r9
	shl r9, 31
	shr r10, 33
	mov r11, QWORD PTR [rdi+4528]
	mov rax, r11
	shl rax, 62
	shr r11, 2
	add r10, rax
	mov r12, QWORD PTR [rdi+4592]
	mov r13, r12
	shl r12, 29
	shr r13, 35
	mov r14, QWORD PTR [rdi+4656]
	mov rax, r14
	shl rax, 59
	shr r14, 5
	add r13, rax
	mov rcx, QWORD PTR [rdi+4720]
	shl rcx, 17
	shr rcx, 17
	mov rbx, rcx
	shl rcx, 26
	shr rbx, 38
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], rcx
	mov QWORD PTR [rdi+1280], rbx
	mov r8, QWORD PTR [rdi+4432]
	mov r9, r8
	shl r8, 48
	shr r9, 16
	mov rax, QWORD PTR [rdi+4720]
	shr rax, 47
	add r8, rax
	mov r10, QWORD PTR [rdi+4496]
	shl r10, 15
	mov r11, QWORD PTR [rdi+4560]
	mov r12, r11
	shl r11, 45
	shr r12, 19
	mov r13, QWORD PTR [rdi+4624]
	shl r13, 12
	mov r14, QWORD PTR [rdi+4688]
	mov rcx, r14
	shl r14, 43
	shr rcx, 21
	xor ebx, ebx
	mov QWORD PTR [rdi+1288], r8
	mov QWORD PTR [rdi+1296], r9
	mov QWORD PTR [rdi+1304], r10
	mov QWORD PTR [rdi+1312], r11
	mov QWORD PTR [rdi+1320], r12
	mov QWORD PTR [rdi+1328], r13
	mov QWORD PTR [rdi+1336], r14
	mov QWORD PTR [rdi+1344], rcx
	mov QWORD PTR [rdi+1352], rbx
	xor eax, eax
	mov QWORD PTR [rdi+2224], rax
	movabs rax, 140737488355328
	mov QWORD PTR [rdi+2232], rax
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	mov QWORD PTR [rdi+2248], rax
	mov QWORD PTR [rdi+2256], rax
	mov QWORD PTR [rdi+2264], rax
	mov QWORD PTR [rdi+2272], rax
	mov QWORD PTR [rdi+2280], rax
	mov QWORD PTR [rdi+2288], rax
	ret
	.cfi_endproc
	.p2align 6
