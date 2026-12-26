// The functions of `src/internal/vg_p521_words_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_words_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	vmovdqu ymm15, YMMWORD PTR [r10]
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpsrlq ymm13, ymm0, 58
	vpand ymm14, ymm0, ymm15
	vpsrlq ymm10, ymm0, 29
	vpand ymm10, ymm10, ymm15
	vpsllq ymm10, ymm10, 29
	vmovdqa ymm0, ymm10
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+32]
	vpaddq ymm1, ymm1, ymm13
	vpsrlq ymm13, ymm1, 58
	vpand ymm9, ymm1, ymm15
	vpsrlq ymm10, ymm1, 29
	vpand ymm10, ymm10, ymm15
	vmovdqa ymm1, ymm9
	vpsllq ymm10, ymm10, 29
	vpaddq ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+32]
	vpaddq ymm2, ymm2, ymm13
	vpsrlq ymm13, ymm2, 58
	vpand ymm9, ymm2, ymm15
	vpsrlq ymm10, ymm2, 29
	vpand ymm10, ymm10, ymm15
	vmovdqa ymm2, ymm9
	vpsllq ymm10, ymm10, 29
	vpaddq ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+32]
	vpaddq ymm3, ymm3, ymm13
	vpsrlq ymm13, ymm3, 58
	vpand ymm9, ymm3, ymm15
	vpsrlq ymm10, ymm3, 29
	vpand ymm10, ymm10, ymm15
	vmovdqa ymm3, ymm9
	vpsllq ymm10, ymm10, 29
	vpaddq ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+32]
	vpaddq ymm4, ymm4, ymm13
	vpsrlq ymm13, ymm4, 58
	vpand ymm9, ymm4, ymm15
	vpsrlq ymm10, ymm4, 29
	vpand ymm10, ymm10, ymm15
	vmovdqa ymm4, ymm9
	vpsllq ymm10, ymm10, 29
	vpaddq ymm4, ymm4, ymm10
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+32]
	vpaddq ymm5, ymm5, ymm13
	vpsrlq ymm13, ymm5, 58
	vpand ymm9, ymm5, ymm15
	vpsrlq ymm10, ymm5, 29
	vpand ymm10, ymm10, ymm15
	vmovdqa ymm5, ymm9
	vpsllq ymm10, ymm10, 29
	vpaddq ymm5, ymm5, ymm10
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+32]
	vpaddq ymm6, ymm6, ymm13
	vpsrlq ymm13, ymm6, 58
	vpand ymm9, ymm6, ymm15
	vpsrlq ymm10, ymm6, 29
	vpand ymm10, ymm10, ymm15
	vmovdqa ymm6, ymm9
	vpsllq ymm10, ymm10, 29
	vpaddq ymm6, ymm6, ymm10
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+32]
	vpaddq ymm7, ymm7, ymm13
	vpsrlq ymm13, ymm7, 58
	vpand ymm9, ymm7, ymm15
	vpsrlq ymm10, ymm7, 29
	vpand ymm10, ymm10, ymm15
	vmovdqa ymm7, ymm9
	vpsllq ymm10, ymm10, 29
	vpaddq ymm7, ymm7, ymm10
	vpaddq ymm8, ymm8, YMMWORD PTR [r10+32]
	vpaddq ymm8, ymm8, ymm13
	vpsrlq ymm13, ymm8, 57
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm10, ymm8, 29
	vmovdqu ymm8, YMMWORD PTR [r10+128]
	vpand ymm10, ymm10, ymm8
	vmovdqa ymm8, ymm9
	vpsllq ymm10, ymm10, 29
	vpaddq ymm8, ymm8, ymm10
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm0, ymm0, ymm14
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vzeroupper
	movq xmm10, rsi
	mov r8, QWORD PTR [rdi+4192]
	mov r9, QWORD PTR [rdi+4256]
	mov r10, r9
	shl r9, 52
	shr r10, 12
	mov r11, QWORD PTR [rdi+4320]
	mov r12, r11
	shl r11, 40
	shr r12, 24
	mov r13, QWORD PTR [rdi+4384]
	mov r14, r13
	shl r13, 28
	shr r14, 36
	mov rcx, QWORD PTR [rdi+4448]
	shl rcx, 7
	shr rcx, 7
	mov rbx, rcx
	shl rcx, 16
	shr rbx, 48
	mov QWORD PTR [rdi+1072], r8
	mov QWORD PTR [rdi+1080], r9
	mov QWORD PTR [rdi+1088], r10
	mov QWORD PTR [rdi+1096], r11
	mov QWORD PTR [rdi+1104], r12
	mov QWORD PTR [rdi+1112], r13
	mov QWORD PTR [rdi+1120], r14
	mov QWORD PTR [rdi+1128], rcx
	mov QWORD PTR [rdi+1136], rbx
	mov r8, QWORD PTR [rdi+4224]
	mov r9, r8
	shl r8, 58
	shr r9, 6
	mov rax, QWORD PTR [rdi+4448]
	shr rax, 57
	add r8, rax
	mov r10, QWORD PTR [rdi+4288]
	mov r11, r10
	shl r10, 46
	shr r11, 18
	mov r12, QWORD PTR [rdi+4352]
	mov r13, r12
	shl r12, 34
	shr r13, 30
	mov r14, QWORD PTR [rdi+4416]
	mov rcx, r14
	shl r14, 22
	shr rcx, 42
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
	mov r8, QWORD PTR [rdi+4200]
	mov r9, QWORD PTR [rdi+4264]
	mov r10, r9
	shl r9, 52
	shr r10, 12
	mov r11, QWORD PTR [rdi+4328]
	mov r12, r11
	shl r11, 40
	shr r12, 24
	mov r13, QWORD PTR [rdi+4392]
	mov r14, r13
	shl r13, 28
	shr r14, 36
	mov rcx, QWORD PTR [rdi+4456]
	shl rcx, 7
	shr rcx, 7
	mov rbx, rcx
	shl rcx, 16
	shr rbx, 48
	mov QWORD PTR [rdi+1144], r8
	mov QWORD PTR [rdi+1152], r9
	mov QWORD PTR [rdi+1160], r10
	mov QWORD PTR [rdi+1168], r11
	mov QWORD PTR [rdi+1176], r12
	mov QWORD PTR [rdi+1184], r13
	mov QWORD PTR [rdi+1192], r14
	mov QWORD PTR [rdi+1200], rcx
	mov QWORD PTR [rdi+1208], rbx
	mov r8, QWORD PTR [rdi+4232]
	mov r9, r8
	shl r8, 58
	shr r9, 6
	mov rax, QWORD PTR [rdi+4456]
	shr rax, 57
	add r8, rax
	mov r10, QWORD PTR [rdi+4296]
	mov r11, r10
	shl r10, 46
	shr r11, 18
	mov r12, QWORD PTR [rdi+4360]
	mov r13, r12
	shl r12, 34
	shr r13, 30
	mov r14, QWORD PTR [rdi+4424]
	mov rcx, r14
	shl r14, 22
	shr rcx, 42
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
	mov r8, QWORD PTR [rdi+4208]
	mov r9, QWORD PTR [rdi+4272]
	mov r10, r9
	shl r9, 52
	shr r10, 12
	mov r11, QWORD PTR [rdi+4336]
	mov r12, r11
	shl r11, 40
	shr r12, 24
	mov r13, QWORD PTR [rdi+4400]
	mov r14, r13
	shl r13, 28
	shr r14, 36
	mov rcx, QWORD PTR [rdi+4464]
	shl rcx, 7
	shr rcx, 7
	mov rbx, rcx
	shl rcx, 16
	shr rbx, 48
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], rcx
	mov QWORD PTR [rdi+1280], rbx
	mov r8, QWORD PTR [rdi+4240]
	mov r9, r8
	shl r8, 58
	shr r9, 6
	mov rax, QWORD PTR [rdi+4464]
	shr rax, 57
	add r8, rax
	mov r10, QWORD PTR [rdi+4304]
	mov r11, r10
	shl r10, 46
	shr r11, 18
	mov r12, QWORD PTR [rdi+4368]
	mov r13, r12
	shl r12, 34
	shr r13, 30
	mov r14, QWORD PTR [rdi+4432]
	mov rcx, r14
	shl r14, 22
	shr rcx, 42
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
