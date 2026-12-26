// The functions of `src/internal/vg_inv9_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv9_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	add rdi, 4640
	mov QWORD PTR [rdi+1024], rbx
	mov QWORD PTR [rdi+1032], r12
	mov QWORD PTR [rdi+1040], r13
	mov QWORD PTR [rdi+1048], r15
	movabs r15, 4503599627370495
	movabs rax, 2251799813685248
	mov QWORD PTR [rdi+136], rax
	movabs rax, 1152921504606846976
	mov QWORD PTR [rdi], rax
	movabs rax, 4503599627370495
	vmovq xmm26, rax
	vpbroadcastq ymm26, xmm26
	movabs rax, 2251799813685248
	vmovq xmm27, rax
	vpbroadcastq ymm27, xmm27
	mov rax, QWORD PTR [rdi-616]
	and rax, r15
	vmovq xmm28, rax
	vpbroadcastq ymm28, xmm28
	vpxorq ymm25, ymm25, ymm25
	mov QWORD PTR [rdi+672], 0
	mov QWORD PTR [rdi+680], 0
	mov QWORD PTR [rdi+688], -1
	mov QWORD PTR [rdi+696], -1
	vmovdqu64 ymm29, YMMWORD PTR [rdi+672]
	mov rax, QWORD PTR [rdi-3352]
	and rax, r15
	mov QWORD PTR [rdi+320], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+328], rax
	mov QWORD PTR [rdi+336], rax
	mov QWORD PTR [rdi+344], rax
	mov rax, QWORD PTR [rdi-3352]
	mov rdx, QWORD PTR [rdi-3344]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+352], rdx
	mov rax, QWORD PTR [rdi+352]
	mov QWORD PTR [rdi+360], rax
	mov QWORD PTR [rdi+368], rax
	mov QWORD PTR [rdi+376], rax
	mov rax, QWORD PTR [rdi-3344]
	mov rdx, QWORD PTR [rdi-3336]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+384], rdx
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [rdi+392], rax
	mov QWORD PTR [rdi+400], rax
	mov QWORD PTR [rdi+408], rax
	mov rax, QWORD PTR [rdi-3336]
	mov rdx, QWORD PTR [rdi-3328]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+416], rdx
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [rdi+424], rax
	mov QWORD PTR [rdi+432], rax
	mov QWORD PTR [rdi+440], rax
	mov rax, QWORD PTR [rdi-3328]
	mov rdx, QWORD PTR [rdi-3320]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+448], rdx
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [rdi+456], rax
	mov QWORD PTR [rdi+464], rax
	mov QWORD PTR [rdi+472], rax
	mov rax, QWORD PTR [rdi-3320]
	mov rdx, QWORD PTR [rdi-3312]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+480], rdx
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [rdi+488], rax
	mov QWORD PTR [rdi+496], rax
	mov QWORD PTR [rdi+504], rax
	mov rax, QWORD PTR [rdi-3320]
	mov rdx, QWORD PTR [rdi-3312]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+512], rdx
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [rdi+520], rax
	mov QWORD PTR [rdi+528], rax
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi-3312]
	mov rdx, QWORD PTR [rdi-3304]
	shld rdx, rax, 20
	and rdx, r15
	mov QWORD PTR [rdi+544], rdx
	mov rax, QWORD PTR [rdi+544]
	mov QWORD PTR [rdi+552], rax
	mov QWORD PTR [rdi+560], rax
	mov QWORD PTR [rdi+568], rax
	mov rax, QWORD PTR [rdi-3304]
	mov rdx, QWORD PTR [rdi-3296]
	shld rdx, rax, 32
	and rdx, r15
	mov QWORD PTR [rdi+576], rdx
	mov rax, QWORD PTR [rdi+576]
	mov QWORD PTR [rdi+584], rax
	mov QWORD PTR [rdi+592], rax
	mov QWORD PTR [rdi+600], rax
	mov rax, QWORD PTR [rdi-3296]
	mov rdx, QWORD PTR [rdi-3288]
	shld rdx, rax, 44
	and rdx, r15
	mov QWORD PTR [rdi+608], rdx
	mov rax, QWORD PTR [rdi+608]
	mov QWORD PTR [rdi+616], rax
	mov QWORD PTR [rdi+624], rax
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi-3288]
	shr rax, 8
	and rax, r15
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [rdi+648], rax
	mov QWORD PTR [rdi+656], rax
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi-3352]
	and rax, r15
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi-3352]
	mov rdx, QWORD PTR [rdi-3344]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+704], rdx
	mov rax, QWORD PTR [rdi-3344]
	mov rdx, QWORD PTR [rdi-3336]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+736], rdx
	mov rax, QWORD PTR [rdi-3336]
	mov rdx, QWORD PTR [rdi-3328]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+768], rdx
	mov rax, QWORD PTR [rdi-3328]
	mov rdx, QWORD PTR [rdi-3320]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+800], rdx
	mov rax, QWORD PTR [rdi-3320]
	mov rdx, QWORD PTR [rdi-3312]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+832], rdx
	mov rax, QWORD PTR [rdi-3320]
	mov rdx, QWORD PTR [rdi-3312]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+864], rdx
	mov rax, QWORD PTR [rdi-3312]
	mov rdx, QWORD PTR [rdi-3304]
	shld rdx, rax, 20
	and rdx, r15
	mov QWORD PTR [rdi+896], rdx
	mov rax, QWORD PTR [rdi-3304]
	mov rdx, QWORD PTR [rdi-3296]
	shld rdx, rax, 32
	and rdx, r15
	mov QWORD PTR [rdi+928], rdx
	mov rax, QWORD PTR [rdi-3296]
	mov rdx, QWORD PTR [rdi-3288]
	shld rdx, rax, 44
	and rdx, r15
	mov QWORD PTR [rdi+960], rdx
	mov rax, QWORD PTR [rdi-3288]
	shr rax, 8
	and rax, r15
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi-3280]
	and rax, r15
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi-3280]
	mov rdx, QWORD PTR [rdi-3272]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+712], rdx
	mov rax, QWORD PTR [rdi-3272]
	mov rdx, QWORD PTR [rdi-3264]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+744], rdx
	mov rax, QWORD PTR [rdi-3264]
	mov rdx, QWORD PTR [rdi-3256]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+776], rdx
	mov rax, QWORD PTR [rdi-3256]
	mov rdx, QWORD PTR [rdi-3248]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+808], rdx
	mov rax, QWORD PTR [rdi-3248]
	mov rdx, QWORD PTR [rdi-3240]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+840], rdx
	mov rax, QWORD PTR [rdi-3248]
	mov rdx, QWORD PTR [rdi-3240]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+872], rdx
	mov rax, QWORD PTR [rdi-3240]
	mov rdx, QWORD PTR [rdi-3232]
	shld rdx, rax, 20
	and rdx, r15
	mov QWORD PTR [rdi+904], rdx
	mov rax, QWORD PTR [rdi-3232]
	mov rdx, QWORD PTR [rdi-3224]
	shld rdx, rax, 32
	and rdx, r15
	mov QWORD PTR [rdi+936], rdx
	mov rax, QWORD PTR [rdi-3224]
	mov rdx, QWORD PTR [rdi-3216]
	shld rdx, rax, 44
	and rdx, r15
	mov QWORD PTR [rdi+968], rdx
	mov rax, QWORD PTR [rdi-3216]
	shr rax, 8
	and rax, r15
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi-2416]
	and rax, r15
	mov QWORD PTR [rdi+696], rax
	mov rax, QWORD PTR [rdi-2416]
	mov rdx, QWORD PTR [rdi-2408]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+728], rdx
	mov rax, QWORD PTR [rdi-2408]
	mov rdx, QWORD PTR [rdi-2400]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+760], rdx
	mov rax, QWORD PTR [rdi-2400]
	mov rdx, QWORD PTR [rdi-2392]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+792], rdx
	mov rax, QWORD PTR [rdi-2392]
	mov rdx, QWORD PTR [rdi-2384]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+824], rdx
	mov rax, QWORD PTR [rdi-2384]
	mov rdx, QWORD PTR [rdi-2376]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+856], rdx
	mov rax, QWORD PTR [rdi-2384]
	mov rdx, QWORD PTR [rdi-2376]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+888], rdx
	mov rax, QWORD PTR [rdi-2376]
	mov rdx, QWORD PTR [rdi-2368]
	shld rdx, rax, 20
	and rdx, r15
	mov QWORD PTR [rdi+920], rdx
	mov rax, QWORD PTR [rdi-2368]
	mov rdx, QWORD PTR [rdi-2360]
	shld rdx, rax, 32
	and rdx, r15
	mov QWORD PTR [rdi+952], rdx
	mov rax, QWORD PTR [rdi-2360]
	mov rdx, QWORD PTR [rdi-2352]
	shld rdx, rax, 44
	and rdx, r15
	mov QWORD PTR [rdi+984], rdx
	mov rax, QWORD PTR [rdi-2352]
	shr rax, 8
	and rax, r15
	mov QWORD PTR [rdi+1016], rax
	mov QWORD PTR [rdi+688], 0
	mov QWORD PTR [rdi+720], 0
	mov QWORD PTR [rdi+752], 0
	mov QWORD PTR [rdi+784], 0
	mov QWORD PTR [rdi+816], 0
	mov QWORD PTR [rdi+848], 0
	mov QWORD PTR [rdi+880], 0
	mov QWORD PTR [rdi+912], 0
	mov QWORD PTR [rdi+944], 0
	mov QWORD PTR [rdi+976], 0
	mov QWORD PTR [rdi+1008], 0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+672]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+704]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+736]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+768]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+800]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+832]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+864]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+896]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+928]
	vmovdqu64 ymm11, YMMWORD PTR [rdi+960]
	vmovdqu64 ymm12, YMMWORD PTR [rdi+992]
	vpaddq ymm12, ymm12, ymm27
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
	mov r9, QWORD PTR [rdi-3352]
	neg r9
	mov r12, r9
	and r12d, 67108863
	mov rax, r9
	shr rax, 26
	mov QWORD PTR [rdi+32], rax
	shl r9, 38
	shr r9, 32
	mov rbx, QWORD PTR [rdi-3280]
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
	mov eax, 24
	kmovw k3, eax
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
	vpandq ymm0, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+224], ymm0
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
	vpandq ymm2, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+256], ymm2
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
	vpandq ymm3, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+288], ymm3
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
	vpandq ymm4, ymm22, ymm26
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
	vpandq ymm5, ymm22, ymm26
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
	vpandq ymm6, ymm22, ymm26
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
	vpandq ymm7, ymm22, ymm26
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
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm8
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm8
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+544]
	vpermq ymm23, ymm9, 177
	vpmadd52luq ymm22, ymm17, ymm9
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+576]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm8, ymm22, ymm26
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
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm9
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm9
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+576]
	vpermq ymm24, ymm11, 177
	vpmadd52luq ymm22, ymm17, ymm11
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+608]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm9, ymm22, ymm26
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
	vpsubq ymm22 {k1}, ymm25, ymm11
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm11
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+608]
	vpermq ymm23, ymm12, 177
	vpmadd52luq ymm22, ymm17, ymm12
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+640]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm11, ymm22, ymm26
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
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm12
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm12
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+640]
	vpsubq ymm22, ymm22, ymm19
	vpaddq ymm12, ymm22, ymm21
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
	kmovw eax, k3
	sub rax, 1
	kmovw k3, eax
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
	vpandq ymm0, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+224], ymm0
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
	vpandq ymm2, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+256], ymm2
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
	vpandq ymm3, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+288], ymm3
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
	vpandq ymm4, ymm22, ymm26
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
	vpandq ymm5, ymm22, ymm26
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
	vpandq ymm6, ymm22, ymm26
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
	vpandq ymm7, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm8
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm8
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+544]
	vpermq ymm23, ymm9, 177
	vpmadd52luq ymm22, ymm17, ymm9
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+576]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm8, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm9
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm9
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+576]
	vpermq ymm24, ymm11, 177
	vpmadd52luq ymm22, ymm17, ymm11
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+608]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm9, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm11
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm11
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+608]
	vpermq ymm23, ymm12, 177
	vpmadd52luq ymm22, ymm17, ymm12
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+640]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm11, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm12
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm12
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+640]
	vpsubq ymm22, ymm22, ymm19
	vpaddq ymm12, ymm22, ymm21
	vmovdqu64 YMMWORD PTR [rdi+672], ymm0
	vmovdqu64 YMMWORD PTR [rdi+704], ymm2
	vmovdqu64 YMMWORD PTR [rdi+736], ymm3
	vmovdqu64 YMMWORD PTR [rdi+768], ymm4
	vmovdqu64 YMMWORD PTR [rdi+800], ymm5
	vmovdqu64 YMMWORD PTR [rdi+832], ymm6
	vmovdqu64 YMMWORD PTR [rdi+864], ymm7
	vmovdqu64 YMMWORD PTR [rdi+896], ymm8
	vmovdqu64 YMMWORD PTR [rdi+928], ymm9
	vmovdqu64 YMMWORD PTR [rdi+960], ymm11
	vmovdqu64 YMMWORD PTR [rdi+992], ymm12
	sub rdi, 4640
	mov rax, QWORD PTR [rdi+5648]
	sub rax, QWORD PTR [rdi+4776]
	mov QWORD PTR [rdi+5648], rax
	mov rax, QWORD PTR [rdi+5328]
	mov rdx, QWORD PTR [rdi+5360]
	shl rdx, 52
	or rax, rdx
	mov QWORD PTR [rdi+4960], rax
	mov rax, QWORD PTR [rdi+5360]
	shr rax, 12
	mov rdx, QWORD PTR [rdi+5392]
	shl rdx, 40
	or rax, rdx
	mov QWORD PTR [rdi+4968], rax
	mov rax, QWORD PTR [rdi+5392]
	shr rax, 24
	mov rdx, QWORD PTR [rdi+5424]
	shl rdx, 28
	or rax, rdx
	mov QWORD PTR [rdi+4976], rax
	mov rax, QWORD PTR [rdi+5424]
	shr rax, 36
	mov rdx, QWORD PTR [rdi+5456]
	shl rdx, 16
	or rax, rdx
	mov QWORD PTR [rdi+4984], rax
	mov rax, QWORD PTR [rdi+5456]
	shr rax, 48
	mov rdx, QWORD PTR [rdi+5488]
	shl rdx, 4
	or rax, rdx
	mov rdx, QWORD PTR [rdi+5520]
	shl rdx, 56
	or rax, rdx
	mov QWORD PTR [rdi+4992], rax
	mov rax, QWORD PTR [rdi+5520]
	shr rax, 8
	mov rdx, QWORD PTR [rdi+5552]
	shl rdx, 44
	or rax, rdx
	mov QWORD PTR [rdi+5000], rax
	mov rax, QWORD PTR [rdi+5552]
	shr rax, 20
	mov rdx, QWORD PTR [rdi+5584]
	shl rdx, 32
	or rax, rdx
	mov QWORD PTR [rdi+5008], rax
	mov rax, QWORD PTR [rdi+5584]
	shr rax, 32
	mov rdx, QWORD PTR [rdi+5616]
	shl rdx, 20
	or rax, rdx
	mov QWORD PTR [rdi+5016], rax
	mov rax, QWORD PTR [rdi+5616]
	shr rax, 44
	mov rdx, QWORD PTR [rdi+5648]
	shl rdx, 8
	or rax, rdx
	mov QWORD PTR [rdi+5024], rax
	mov rax, QWORD PTR [rdi+5648]
	sar rax, 56
	mov QWORD PTR [rdi+5032], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+5040], r8
	mov QWORD PTR [rdi+5048], r8
	mov QWORD PTR [rdi+5056], r8
	mov QWORD PTR [rdi+5064], r8
	mov QWORD PTR [rdi+5072], r8
	mov QWORD PTR [rdi+5080], r8
	mov QWORD PTR [rdi+5088], r8
	mov QWORD PTR [rdi+5096], r8
	mov QWORD PTR [rdi+5104], r8
	mov QWORD PTR [rdi+5112], r8
	mov r8, QWORD PTR [rdi+5040]
	sub r8, QWORD PTR [rdi+4960]
	mov QWORD PTR [rdi+5040], r8
	mov r8, QWORD PTR [rdi+5048]
	sbb r8, QWORD PTR [rdi+4968]
	mov QWORD PTR [rdi+5048], r8
	mov r8, QWORD PTR [rdi+5056]
	sbb r8, QWORD PTR [rdi+4976]
	mov QWORD PTR [rdi+5056], r8
	mov r8, QWORD PTR [rdi+5064]
	sbb r8, QWORD PTR [rdi+4984]
	mov QWORD PTR [rdi+5064], r8
	mov r8, QWORD PTR [rdi+5072]
	sbb r8, QWORD PTR [rdi+4992]
	mov QWORD PTR [rdi+5072], r8
	mov r8, QWORD PTR [rdi+5080]
	sbb r8, QWORD PTR [rdi+5000]
	mov QWORD PTR [rdi+5080], r8
	mov r8, QWORD PTR [rdi+5088]
	sbb r8, QWORD PTR [rdi+5008]
	mov QWORD PTR [rdi+5088], r8
	mov r8, QWORD PTR [rdi+5096]
	sbb r8, QWORD PTR [rdi+5016]
	mov QWORD PTR [rdi+5096], r8
	mov r8, QWORD PTR [rdi+5104]
	sbb r8, QWORD PTR [rdi+5024]
	mov QWORD PTR [rdi+5104], r8
	mov r8, QWORD PTR [rdi+5112]
	sbb r8, QWORD PTR [rdi+5032]
	mov QWORD PTR [rdi+5112], r8
	mov rax, QWORD PTR [rdi+5312]
	shr rax, 1
	and eax, 1
	sub rax, 1
	mov rdx, QWORD PTR [rdi+4960]
	mov r8, QWORD PTR [rdi+5040]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+4960], rdx
	mov rdx, QWORD PTR [rdi+4968]
	mov r8, QWORD PTR [rdi+5048]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+4968], rdx
	mov rdx, QWORD PTR [rdi+4976]
	mov r8, QWORD PTR [rdi+5056]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+4976], rdx
	mov rdx, QWORD PTR [rdi+4984]
	mov r8, QWORD PTR [rdi+5064]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+4984], rdx
	mov rdx, QWORD PTR [rdi+4992]
	mov r8, QWORD PTR [rdi+5072]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+4992], rdx
	mov rdx, QWORD PTR [rdi+5000]
	mov r8, QWORD PTR [rdi+5080]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+5000], rdx
	mov rdx, QWORD PTR [rdi+5008]
	mov r8, QWORD PTR [rdi+5088]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+5008], rdx
	mov rdx, QWORD PTR [rdi+5016]
	mov r8, QWORD PTR [rdi+5096]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+5016], rdx
	mov rdx, QWORD PTR [rdi+5024]
	mov r8, QWORD PTR [rdi+5104]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+5024], rdx
	mov rdx, QWORD PTR [rdi+5032]
	mov r8, QWORD PTR [rdi+5112]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+5032], rdx
	xor r8d, r8d
	mov QWORD PTR [rdi+5040], r8
	mov QWORD PTR [rdi+5048], r8
	mov QWORD PTR [rdi+5056], r8
	mov QWORD PTR [rdi+5064], r8
	mov QWORD PTR [rdi+5072], r8
	mov QWORD PTR [rdi+5080], r8
	mov QWORD PTR [rdi+5088], r8
	mov QWORD PTR [rdi+5096], r8
	mov QWORD PTR [rdi+5104], r8
	mov ecx, 32
	xor esi, esi
	mov r8, QWORD PTR [rdi+5040]
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5040], r8
	mov r8, QWORD PTR [rdi+5048]
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5048], r8
	mov r8, QWORD PTR [rdi+5056]
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5056], r8
	mov r8, QWORD PTR [rdi+5064]
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5064], r8
	mov r8, QWORD PTR [rdi+5072]
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5072], r8
	mov r8, QWORD PTR [rdi+5080]
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5080], r8
	mov r8, QWORD PTR [rdi+5088]
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5088], r8
	mov r8, QWORD PTR [rdi+5096]
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5096], r8
	mov r8, QWORD PTR [rdi+5104]
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5104], r8
	mov QWORD PTR [rdi+5112], rsi
	mov r8, QWORD PTR [rdi+4960]
	add r8, QWORD PTR [rdi+5040]
	mov QWORD PTR [rdi+4960], r8
	mov r8, QWORD PTR [rdi+4968]
	adc r8, QWORD PTR [rdi+5048]
	mov QWORD PTR [rdi+4968], r8
	mov r8, QWORD PTR [rdi+4976]
	adc r8, QWORD PTR [rdi+5056]
	mov QWORD PTR [rdi+4976], r8
	mov r8, QWORD PTR [rdi+4984]
	adc r8, QWORD PTR [rdi+5064]
	mov QWORD PTR [rdi+4984], r8
	mov r8, QWORD PTR [rdi+4992]
	adc r8, QWORD PTR [rdi+5072]
	mov QWORD PTR [rdi+4992], r8
	mov r8, QWORD PTR [rdi+5000]
	adc r8, QWORD PTR [rdi+5080]
	mov QWORD PTR [rdi+5000], r8
	mov r8, QWORD PTR [rdi+5008]
	adc r8, QWORD PTR [rdi+5088]
	mov QWORD PTR [rdi+5008], r8
	mov r8, QWORD PTR [rdi+5016]
	adc r8, QWORD PTR [rdi+5096]
	mov QWORD PTR [rdi+5016], r8
	mov r8, QWORD PTR [rdi+5024]
	adc r8, QWORD PTR [rdi+5104]
	mov QWORD PTR [rdi+5024], r8
	mov r8, QWORD PTR [rdi+5032]
	adc r8, QWORD PTR [rdi+5112]
	mov QWORD PTR [rdi+5032], r8
	mov r8, QWORD PTR [rdi+4960]
	mov rcx, QWORD PTR [rdi+4024]
	imul rcx, r8
	xor esi, esi
	mov r8, QWORD PTR [rdi+4960]
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+4960], r8
	mov r8, QWORD PTR [rdi+4968]
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+4968], r8
	mov r8, QWORD PTR [rdi+4976]
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+4976], r8
	mov r8, QWORD PTR [rdi+4984]
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+4984], r8
	mov r8, QWORD PTR [rdi+4992]
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+4992], r8
	mov r8, QWORD PTR [rdi+5000]
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5000], r8
	mov r8, QWORD PTR [rdi+5008]
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5008], r8
	mov r8, QWORD PTR [rdi+5016]
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5016], r8
	mov r8, QWORD PTR [rdi+5024]
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov QWORD PTR [rdi+5024], r8
	mov r8, QWORD PTR [rdi+5032]
	add r8, rsi
	mov QWORD PTR [rdi+5032], r8
	xor r9d, r9d
	mov r8, QWORD PTR [rdi+4968]
	sub r8, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+2152], r8
	mov r8, QWORD PTR [rdi+4976]
	sbb r8, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+2160], r8
	mov r8, QWORD PTR [rdi+4984]
	sbb r8, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+2168], r8
	mov r8, QWORD PTR [rdi+4992]
	sbb r8, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+2176], r8
	mov r8, QWORD PTR [rdi+5000]
	sbb r8, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+2184], r8
	mov r8, QWORD PTR [rdi+5008]
	sbb r8, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+2192], r8
	mov r8, QWORD PTR [rdi+5016]
	sbb r8, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+2200], r8
	mov r8, QWORD PTR [rdi+5024]
	sbb r8, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+2208], r8
	mov r8, QWORD PTR [rdi+5032]
	sbb r8, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+2216], r8
	mov rax, r9
	sbb rax, 0
	sbb rax, rax
	xor rax, -1
	mov rdx, QWORD PTR [rdi+2152]
	mov r8, QWORD PTR [rdi+4968]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2152], rdx
	mov rdx, QWORD PTR [rdi+2160]
	mov r8, QWORD PTR [rdi+4976]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2160], rdx
	mov rdx, QWORD PTR [rdi+2168]
	mov r8, QWORD PTR [rdi+4984]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2168], rdx
	mov rdx, QWORD PTR [rdi+2176]
	mov r8, QWORD PTR [rdi+4992]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2176], rdx
	mov rdx, QWORD PTR [rdi+2184]
	mov r8, QWORD PTR [rdi+5000]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2184], rdx
	mov rdx, QWORD PTR [rdi+2192]
	mov r8, QWORD PTR [rdi+5008]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2192], rdx
	mov rdx, QWORD PTR [rdi+2200]
	mov r8, QWORD PTR [rdi+5016]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2200], rdx
	mov rdx, QWORD PTR [rdi+2208]
	mov r8, QWORD PTR [rdi+5024]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2208], rdx
	mov rdx, QWORD PTR [rdi+2216]
	mov r8, QWORD PTR [rdi+5032]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2216], rdx
	mov rbx, QWORD PTR [rdi+5664]
	mov r12, QWORD PTR [rdi+5672]
	mov r13, QWORD PTR [rdi+5680]
	mov r15, QWORD PTR [rdi+5688]
	mov eax, 0
	kmovw k1, eax
	kmovw k2, eax
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
