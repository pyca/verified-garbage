// The functions of `src/internal/vg_inv6_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv6_ifma:
	add rdi, 2984
	mov QWORD PTR [rdi+832], rbx
	mov QWORD PTR [rdi+840], r12
	mov QWORD PTR [rdi+848], r13
	mov QWORD PTR [rdi+856], r15
	movabs r15, 4503599627370495
	movabs rax, 2251799813685248
	mov QWORD PTR [rdi+136], rax
	movabs rax, 1152921504606846976
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], 18
	movabs rax, 4503599627370495
	vmovq xmm26, rax
	vpbroadcastq ymm26, xmm26
	movabs rax, 2251799813685248
	vmovq xmm27, rax
	vpbroadcastq ymm27, xmm27
	mov rax, QWORD PTR [rdi+1064]
	and rax, r15
	vmovq xmm28, rax
	vpbroadcastq ymm28, xmm28
	vpxorq ymm25, ymm25, ymm25
	mov QWORD PTR [rdi+576], 0
	mov QWORD PTR [rdi+584], 0
	mov QWORD PTR [rdi+592], -1
	mov QWORD PTR [rdi+600], -1
	vmovdqu64 ymm29, YMMWORD PTR [rdi+576]
	mov rax, QWORD PTR [rdi-2104]
	and rax, r15
	mov QWORD PTR [rdi+320], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+328], rax
	mov QWORD PTR [rdi+336], rax
	mov QWORD PTR [rdi+344], rax
	mov rax, QWORD PTR [rdi-2104]
	mov rdx, QWORD PTR [rdi-2096]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+352], rdx
	mov rax, QWORD PTR [rdi+352]
	mov QWORD PTR [rdi+360], rax
	mov QWORD PTR [rdi+368], rax
	mov QWORD PTR [rdi+376], rax
	mov rax, QWORD PTR [rdi-2096]
	mov rdx, QWORD PTR [rdi-2088]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+384], rdx
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [rdi+392], rax
	mov QWORD PTR [rdi+400], rax
	mov QWORD PTR [rdi+408], rax
	mov rax, QWORD PTR [rdi-2088]
	mov rdx, QWORD PTR [rdi-2080]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+416], rdx
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [rdi+424], rax
	mov QWORD PTR [rdi+432], rax
	mov QWORD PTR [rdi+440], rax
	mov rax, QWORD PTR [rdi-2080]
	mov rdx, QWORD PTR [rdi-2072]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+448], rdx
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [rdi+456], rax
	mov QWORD PTR [rdi+464], rax
	mov QWORD PTR [rdi+472], rax
	mov rax, QWORD PTR [rdi-2072]
	mov rdx, QWORD PTR [rdi-2064]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+480], rdx
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [rdi+488], rax
	mov QWORD PTR [rdi+496], rax
	mov QWORD PTR [rdi+504], rax
	mov rax, QWORD PTR [rdi-2072]
	mov rdx, QWORD PTR [rdi-2064]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+512], rdx
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [rdi+520], rax
	mov QWORD PTR [rdi+528], rax
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi-2064]
	shr rax, 44
	and rax, r15
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+544]
	mov QWORD PTR [rdi+552], rax
	mov QWORD PTR [rdi+560], rax
	mov QWORD PTR [rdi+568], rax
	mov rax, QWORD PTR [rdi-2104]
	and rax, r15
	mov QWORD PTR [rdi+576], rax
	mov rax, QWORD PTR [rdi-2104]
	mov rdx, QWORD PTR [rdi-2096]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+608], rdx
	mov rax, QWORD PTR [rdi-2096]
	mov rdx, QWORD PTR [rdi-2088]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+640], rdx
	mov rax, QWORD PTR [rdi-2088]
	mov rdx, QWORD PTR [rdi-2080]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+672], rdx
	mov rax, QWORD PTR [rdi-2080]
	mov rdx, QWORD PTR [rdi-2072]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+704], rdx
	mov rax, QWORD PTR [rdi-2072]
	mov rdx, QWORD PTR [rdi-2064]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+736], rdx
	mov rax, QWORD PTR [rdi-2072]
	mov rdx, QWORD PTR [rdi-2064]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+768], rdx
	mov rax, QWORD PTR [rdi-2064]
	shr rax, 44
	and rax, r15
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi-2056]
	and rax, r15
	mov QWORD PTR [rdi+584], rax
	mov rax, QWORD PTR [rdi-2056]
	mov rdx, QWORD PTR [rdi-2048]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+616], rdx
	mov rax, QWORD PTR [rdi-2048]
	mov rdx, QWORD PTR [rdi-2040]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+648], rdx
	mov rax, QWORD PTR [rdi-2040]
	mov rdx, QWORD PTR [rdi-2032]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+680], rdx
	mov rax, QWORD PTR [rdi-2032]
	mov rdx, QWORD PTR [rdi-2024]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+712], rdx
	mov rax, QWORD PTR [rdi-2024]
	mov rdx, QWORD PTR [rdi-2016]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+744], rdx
	mov rax, QWORD PTR [rdi-2024]
	mov rdx, QWORD PTR [rdi-2016]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+776], rdx
	mov rax, QWORD PTR [rdi-2016]
	shr rax, 44
	and rax, r15
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi-1480]
	and rax, r15
	mov QWORD PTR [rdi+600], rax
	mov rax, QWORD PTR [rdi-1480]
	mov rdx, QWORD PTR [rdi-1472]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+632], rdx
	mov rax, QWORD PTR [rdi-1472]
	mov rdx, QWORD PTR [rdi-1464]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+664], rdx
	mov rax, QWORD PTR [rdi-1464]
	mov rdx, QWORD PTR [rdi-1456]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+696], rdx
	mov rax, QWORD PTR [rdi-1456]
	mov rdx, QWORD PTR [rdi-1448]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+728], rdx
	mov rax, QWORD PTR [rdi-1448]
	mov rdx, QWORD PTR [rdi-1440]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+760], rdx
	mov rax, QWORD PTR [rdi-1448]
	mov rdx, QWORD PTR [rdi-1440]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+792], rdx
	mov rax, QWORD PTR [rdi-1440]
	shr rax, 44
	and rax, r15
	mov QWORD PTR [rdi+824], rax
	mov QWORD PTR [rdi+592], 0
	mov QWORD PTR [rdi+624], 0
	mov QWORD PTR [rdi+656], 0
	mov QWORD PTR [rdi+688], 0
	mov QWORD PTR [rdi+720], 0
	mov QWORD PTR [rdi+752], 0
	mov QWORD PTR [rdi+784], 0
	mov QWORD PTR [rdi+816], 0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+576]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+608]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+640]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+672]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+704]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+736]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+768]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+800]
	vpaddq ymm8, ymm8, ymm27
	movabs rax, -4503599627370496
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+192], 0
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+200], 0
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+208], 0
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+216], 0
	mov eax, 15
	kmovw k1, eax
	mov eax, 0
	kmovw k2, eax
	mov r9, QWORD PTR [rdi-2104]
	neg r9
	mov r12, r9
	and r12d, 67108863
	mov rax, r9
	shr rax, 26
	mov QWORD PTR [rdi+32], rax
	shl r9, 38
	shr r9, 32
	mov rbx, QWORD PTR [rdi-2056]
	neg rbx
	mov eax, ebx
	and eax, 67108863
	mov QWORD PTR [rdi+24], rax
	mov rax, rbx
	shr rax, 26
	mov QWORD PTR [rdi+40], rax
	shl rbx, 38
	shr rbx, 31
	or rbx, QWORD PTR [rdi]
	xor r11d, r11d
	xor r10d, r10d
20:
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
	vmovdqu64 ymm17, YMMWORD PTR [rdi+160]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+192]
	vpaddq ymm19, ymm17, ymm18
	vpsraq ymm19, ymm19, 1
	vpsubq ymm19, ymm19, ymm27
	vpandq ymm17, ymm17, ymm26
	vpandq ymm18, ymm18, ymm26
	vpermq ymm23, ymm0, 177
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm17, ymm0
	vpmadd52luq ymm22, ymm18, ymm23
	vpandq ymm21, ymm22, ymm26
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm21, ymm28
	vpandq ymm20, ymm20, ymm29
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+320]
	vpsrlq ymm21, ymm22, 52
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm0
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm0
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+320]
	vpermq ymm24, ymm2, 177
	vpmadd52luq ymm22, ymm17, ymm2
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+352]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm9, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+224], ymm9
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
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm2
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm2
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+352]
	vpermq ymm23, ymm3, 177
	vpmadd52luq ymm22, ymm17, ymm3
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+384]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm30, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+256], ymm30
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
	mov r14, QWORD PTR [rdi+24]
	imul r14, r13
	mov r15, QWORD PTR [rdi+32]
	imul r14, r15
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
	mov r15, QWORD PTR [rdi+40]
	sub r15, r14
	and r15d, 33554431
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
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm3
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm3
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+384]
	vpermq ymm24, ymm4, 177
	vpmadd52luq ymm22, ymm17, ymm4
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+416]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm11, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+288], ymm11
	shl r15, 6
	mov QWORD PTR [rdi+56], r15
	add r15, r15
	mov QWORD PTR [rdi+64], r15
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
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm4
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm4
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+416]
	vpermq ymm23, ymm5, 177
	vpmadd52luq ymm22, ymm17, ymm5
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+448]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm12, ymm22, ymm26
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
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm5
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm5
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+448]
	vpermq ymm24, ymm6, 177
	vpmadd52luq ymm22, ymm17, ymm6
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+480]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm13, ymm22, ymm26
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
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm6
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm6
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+480]
	vpermq ymm23, ymm7, 177
	vpmadd52luq ymm22, ymm17, ymm7
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+512]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm14, ymm22, ymm26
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
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm7
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm7
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+512]
	vpermq ymm24, ymm8, 177
	vpmadd52luq ymm22, ymm17, ymm8
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+544]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm15, ymm22, ymm26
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
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm8
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm8
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+544]
	vpsubq ymm22, ymm22, ymm19
	vpaddq ymm16, ymm22, ymm21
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
	mov r15, r13
	mov r12, QWORD PTR [rdi+56]
	imul r15, r12
	add r15, r9
	and r15d, 2147483584
	mov r12, r14
	mov rcx, QWORD PTR [rdi+64]
	imul r12, rcx
	add r12, r11
	and r12d, -128
	mov r9, r15
	mov rcx, r12
	or rcx, QWORD PTR [rdi]
	shr r15, 6
	shr r12, 7
	mov QWORD PTR [rdi+72], r12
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
	lea r12, QWORD PTR [r13+r13*1]
	neg r12
	mov QWORD PTR [rdi+104], r12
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
	lea r12, QWORD PTR [r14+r14*1]
	neg r12
	mov QWORD PTR [rdi+112], r12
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
	add r12, r12
	neg r12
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
	add r12, r12
	neg r12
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
	lea r13, QWORD PTR [r15+r15*2]
	xor r13, 2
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
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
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
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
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
	mov QWORD PTR [rdi+80], r13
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
	vmovdqa64 ymm0, ymm9
	vmovdqa64 ymm2, ymm30
	vmovdqa64 ymm3, ymm11
	vmovdqa64 ymm4, ymm12
	vmovdqa64 ymm5, ymm13
	vmovdqa64 ymm6, ymm14
	vmovdqa64 ymm7, ymm15
	vmovdqa64 ymm8, ymm16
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
	mov QWORD PTR [rdi+16], r8
	movabs r12, 8589934592
	lea r13, QWORD PTR [r9+r12*1]
	sar r13, 34
	lea r14, QWORD PTR [rbx+r12*2]
	sar r14, 35
	mov r15, r13
	mov r10, QWORD PTR [rdi+72]
	imul r15, r10
	and r9, -64
	shl r9, 19
	sub r9, r15
	mov r10, QWORD PTR [rdi+80]
	imul r9, r10
	shl r9, 32
	sar r9, 32
	mov r15, r14
	mov r10, QWORD PTR [rdi+72]
	imul r15, r10
	and rbx, -128
	shl rbx, 18
	sub rbx, r15
	mov r10, QWORD PTR [rdi+80]
	imul rbx, r10
	shl rbx, 32
	sar rbx, 32
	mov r12, r9
	mov r10, QWORD PTR [rdi+88]
	imul r12, r10
	mov r11, r13
	mov r10, QWORD PTR [rdi+96]
	imul r11, r10
	add r12, r11
	mov r15, r9
	mov r10, QWORD PTR [rdi+104]
	imul r15, r10
	mov r11, r13
	mov r10, QWORD PTR [rdi+112]
	imul r11, r10
	add r15, r11
	mov rcx, rbx
	mov r10, QWORD PTR [rdi+88]
	imul rcx, r10
	mov r11, r14
	mov r10, QWORD PTR [rdi+96]
	imul r11, r10
	add rcx, r11
	mov rsi, rbx
	mov r10, QWORD PTR [rdi+104]
	imul rsi, r10
	mov r11, r14
	mov r10, QWORD PTR [rdi+112]
	imul r11, r10
	add rsi, r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], rsi
	mov QWORD PTR [rdi+176], r12
	mov QWORD PTR [rdi+184], rsi
	mov QWORD PTR [rdi+192], r15
	mov QWORD PTR [rdi+200], rcx
	mov QWORD PTR [rdi+208], r15
	mov QWORD PTR [rdi+216], rcx
	mov rax, r12
	shr rax, 63
	lea rax, QWORD PTR [rax+rax*4]
	mov rdx, rsi
	shr rdx, 63
	lea rdx, QWORD PTR [rdx+rdx*4]
	add rdx, rdx
	add rax, rdx
	kmovw k1, eax
	mov rax, r15
	shr rax, 63
	lea rax, QWORD PTR [rax+rax*4]
	mov rdx, rcx
	shr rdx, 63
	lea rdx, QWORD PTR [rdx+rdx*4]
	add rdx, rdx
	add rax, rdx
	kmovw k2, eax
	mov rax, QWORD PTR [rdi+224]
	mul r12
	mov r9, rax
	mov r13, rdx
	mov r11, r12
	sar r11, 63
	and r11, QWORD PTR [rdi+224]
	sub r13, r11
	mov rax, QWORD PTR [rdi+232]
	mul r15
	add r9, rax
	adc r13, rdx
	mov r11, r15
	sar r11, 63
	and r11, QWORD PTR [rdi+232]
	sub r13, r11
	shld r13, r9, 12
	mov r11, QWORD PTR [rdi+256]
	imul r11, r12
	add r13, r11
	mov r11, QWORD PTR [rdi+264]
	imul r11, r15
	add r13, r11
	mov r11, QWORD PTR [rdi+288]
	imul r11, r12
	mov r14, QWORD PTR [rdi+296]
	imul r14, r15
	add r11, r14
	shl r11, 52
	add r13, r11
	mov r10, r13
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	mov r9, rax
	mov r13, rdx
	mov r11, rcx
	sar r11, 63
	and r11, QWORD PTR [rdi+224]
	sub r13, r11
	mov rax, QWORD PTR [rdi+232]
	mul rsi
	add r9, rax
	adc r13, rdx
	mov r11, rsi
	sar r11, 63
	and r11, QWORD PTR [rdi+232]
	sub r13, r11
	shld r13, r9, 12
	mov r11, QWORD PTR [rdi+256]
	imul r11, rcx
	add r13, r11
	mov r11, QWORD PTR [rdi+264]
	imul r11, rsi
	add r13, r11
	mov r11, QWORD PTR [rdi+288]
	imul r11, rcx
	mov r14, QWORD PTR [rdi+296]
	imul r14, rsi
	add r11, r14
	shl r11, 52
	add r13, r11
	mov rbx, r13
	mov r9, r10
	shl r9, 38
	shr r9, 32
	mov r12, r10
	and r12d, 67108863
	shr r10, 26
	mov QWORD PTR [rdi+32], r10
	mov eax, ebx
	and eax, 67108863
	mov QWORD PTR [rdi+24], rax
	mov rax, rbx
	shr rax, 26
	mov QWORD PTR [rdi+40], rax
	shl rbx, 38
	shr rbx, 31
	or rbx, QWORD PTR [rdi]
	mov r11, QWORD PTR [rdi+16]
	xor r10d, r10d
	mov rax, QWORD PTR [rdi+8]
	sub rax, 1
	mov QWORD PTR [rdi+8], rax
	jne 20b
	vmovdqu64 ymm17, YMMWORD PTR [rdi+160]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+192]
	vpaddq ymm19, ymm17, ymm18
	vpsraq ymm19, ymm19, 1
	vpsubq ymm19, ymm19, ymm27
	vpandq ymm17, ymm17, ymm26
	vpandq ymm18, ymm18, ymm26
	vpermq ymm23, ymm0, 177
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm17, ymm0
	vpmadd52luq ymm22, ymm18, ymm23
	vpandq ymm21, ymm22, ymm26
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm21, ymm28
	vpandq ymm20, ymm20, ymm29
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+320]
	vpsrlq ymm21, ymm22, 52
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm0
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm0
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+320]
	vpermq ymm24, ymm2, 177
	vpmadd52luq ymm22, ymm17, ymm2
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+352]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm9, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+224], ymm9
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm2
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm2
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+352]
	vpermq ymm23, ymm3, 177
	vpmadd52luq ymm22, ymm17, ymm3
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+384]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm30, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+256], ymm30
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm3
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm3
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+384]
	vpermq ymm24, ymm4, 177
	vpmadd52luq ymm22, ymm17, ymm4
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+416]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm11, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+288], ymm11
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm4
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm4
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+416]
	vpermq ymm23, ymm5, 177
	vpmadd52luq ymm22, ymm17, ymm5
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+448]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm12, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm5
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm5
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+448]
	vpermq ymm24, ymm6, 177
	vpmadd52luq ymm22, ymm17, ymm6
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+480]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm13, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm6
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm6
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+480]
	vpermq ymm23, ymm7, 177
	vpmadd52luq ymm22, ymm17, ymm7
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+512]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm14, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm7
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm7
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+512]
	vpermq ymm24, ymm8, 177
	vpmadd52luq ymm22, ymm17, ymm8
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+544]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm15, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm8
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm8
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+544]
	vpsubq ymm22, ymm22, ymm19
	vpaddq ymm16, ymm22, ymm21
	vmovdqu64 YMMWORD PTR [rdi+576], ymm9
	vmovdqu64 YMMWORD PTR [rdi+608], ymm30
	vmovdqu64 YMMWORD PTR [rdi+640], ymm11
	vmovdqu64 YMMWORD PTR [rdi+672], ymm12
	vmovdqu64 YMMWORD PTR [rdi+704], ymm13
	vmovdqu64 YMMWORD PTR [rdi+736], ymm14
	vmovdqu64 YMMWORD PTR [rdi+768], ymm15
	vmovdqu64 YMMWORD PTR [rdi+800], ymm16
	mov r8, QWORD PTR [rdi+624]
	mov r9, r8
	shl r8, 52
	or r8, QWORD PTR [rdi+592]
	shr r9, 12
	mov rax, QWORD PTR [rdi+656]
	mov r10, rax
	shl rax, 40
	or r9, rax
	shr r10, 24
	mov rax, QWORD PTR [rdi+688]
	mov r11, rax
	shl rax, 28
	or r10, rax
	shr r11, 36
	mov rax, QWORD PTR [rdi+720]
	mov r12, rax
	shl rax, 16
	or r11, rax
	shr r12, 48
	mov rax, QWORD PTR [rdi+752]
	shl rax, 4
	or r12, rax
	mov rax, QWORD PTR [rdi+784]
	mov r13, rax
	shl rax, 56
	or r12, rax
	shr r13, 8
	mov r14, QWORD PTR [rdi+816]
	sub r14, QWORD PTR [rdi+136]
	mov rax, r14
	shl rax, 44
	or r13, rax
	sar r14, 20
	mov rcx, QWORD PTR [rdi+576]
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
	mov r15, QWORD PTR [rdi-2064]
	mov rsi, QWORD PTR [rdi-2072]
	shld r15, rsi, 5
	mov rdx, QWORD PTR [rdi-2080]
	shld rsi, rdx, 5
	mov rcx, QWORD PTR [rdi-2088]
	shld rdx, rcx, 5
	mov rbx, QWORD PTR [rdi-2096]
	shld rcx, rbx, 5
	mov rax, QWORD PTR [rdi-2104]
	shld rbx, rax, 5
	shl rax, 5
	add r8, rax
	adc r9, rbx
	adc r10, rcx
	adc r11, rdx
	adc r12, rsi
	adc r13, r15
	adc r14, 0
	mov r15, QWORD PTR [rdi-2064]
	shr r15, 59
	add r14, r15
	mov rdx, QWORD PTR [rdi+1064]
	imul rdx, r8
	and edx, 524287
	xor r15d, r15d
	mulx rcx, rax, QWORD PTR [rdi-2104]
	adcx r8, rax
	adox r9, rcx
	mulx rcx, rax, QWORD PTR [rdi-2096]
	adcx r9, rax
	adox r10, rcx
	mulx rcx, rax, QWORD PTR [rdi-2088]
	adcx r10, rax
	adox r11, rcx
	mulx rcx, rax, QWORD PTR [rdi-2080]
	adcx r11, rax
	adox r12, rcx
	mulx rcx, rax, QWORD PTR [rdi-2072]
	adcx r12, rax
	adox r13, rcx
	mulx rcx, rax, QWORD PTR [rdi-2064]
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
	sub rax, QWORD PTR [rdi-2104]
	sbb rbx, QWORD PTR [rdi-2096]
	sbb rcx, QWORD PTR [rdi-2088]
	sbb rdx, QWORD PTR [rdi-2080]
	sbb rsi, QWORD PTR [rdi-2072]
	sbb r8, QWORD PTR [rdi-2064]
	sbb r15, 0
	cmovb rax, r9
	mov QWORD PTR [rdi-1528], rax
	cmovb rbx, r10
	mov QWORD PTR [rdi-1520], rbx
	cmovb rcx, r11
	mov QWORD PTR [rdi-1512], rcx
	cmovb rdx, r12
	mov QWORD PTR [rdi-1504], rdx
	cmovb rsi, r13
	mov QWORD PTR [rdi-1496], rsi
	cmovb r8, r14
	mov QWORD PTR [rdi-1488], r8
	mov rbx, QWORD PTR [rdi+832]
	mov r12, QWORD PTR [rdi+840]
	mov r13, QWORD PTR [rdi+848]
	mov r15, QWORD PTR [rdi+856]
	sub rdi, 2984
	mov eax, 0
	kmovw k1, eax
	kmovw k2, eax
	vzeroupper
	ret
	.p2align 6
