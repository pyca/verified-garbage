.intel_syntax noprefix
.text
.globl inv52
inv52:
push rbx; push rbp; push r12; push r13; push r14; push r15; sub rsp, 8
call inv52_body
add rsp, 8; pop r15; pop r14; pop r13; pop r12; pop rbp; pop rbx; ret
inv52_body:
	sub rsp, 1024
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], rbp
	movabs r15, 4503599627370495
	movabs rax, 2251799813685248
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+8], 18
	movabs rax, 4503599627370495
	vmovq xmm26, rax
	vpbroadcastq ymm26, xmm26
	movabs rax, 2251799813685248
	vmovq xmm27, rax
	vpbroadcastq ymm27, xmm27
	mov rax, QWORD PTR [rdi+4048]
	and rax, r15
	vmovq xmm28, rax
	vpbroadcastq ymm28, xmm28
	vpxorq ymm25, ymm25, ymm25
	mov QWORD PTR [rsp+576], 0
	mov QWORD PTR [rsp+584], 0
	mov QWORD PTR [rsp+592], -1
	mov QWORD PTR [rsp+600], -1
	vmovdqu64 ymm29, YMMWORD PTR [rsp+576]
	mov rax, QWORD PTR [rdi+880]
	and rax, r15
	mov QWORD PTR [rsp+320], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+328], rax
	mov QWORD PTR [rsp+336], rax
	mov QWORD PTR [rsp+344], rax
	mov rax, QWORD PTR [rdi+880]
	mov rdx, QWORD PTR [rdi+888]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rsp+352], rdx
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+360], rax
	mov QWORD PTR [rsp+368], rax
	mov QWORD PTR [rsp+376], rax
	mov rax, QWORD PTR [rdi+888]
	mov rdx, QWORD PTR [rdi+896]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rsp+384], rdx
	mov rax, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+392], rax
	mov QWORD PTR [rsp+400], rax
	mov QWORD PTR [rsp+408], rax
	mov rax, QWORD PTR [rdi+896]
	mov rdx, QWORD PTR [rdi+904]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rsp+416], rdx
	mov rax, QWORD PTR [rsp+416]
	mov QWORD PTR [rsp+424], rax
	mov QWORD PTR [rsp+432], rax
	mov QWORD PTR [rsp+440], rax
	mov rax, QWORD PTR [rdi+904]
	mov rdx, QWORD PTR [rdi+912]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rsp+448], rdx
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+456], rax
	mov QWORD PTR [rsp+464], rax
	mov QWORD PTR [rsp+472], rax
	mov rax, QWORD PTR [rdi+912]
	mov rdx, QWORD PTR [rdi+920]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rsp+480], rdx
	mov rax, QWORD PTR [rsp+480]
	mov QWORD PTR [rsp+488], rax
	mov QWORD PTR [rsp+496], rax
	mov QWORD PTR [rsp+504], rax
	mov rax, QWORD PTR [rdi+912]
	mov rdx, QWORD PTR [rdi+920]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rsp+512], rdx
	mov rax, QWORD PTR [rsp+512]
	mov QWORD PTR [rsp+520], rax
	mov QWORD PTR [rsp+528], rax
	mov QWORD PTR [rsp+536], rax
	mov rax, QWORD PTR [rdi+920]
	shr rax, 44
	and rax, r15
	mov QWORD PTR [rsp+544], rax
	mov rax, QWORD PTR [rsp+544]
	mov QWORD PTR [rsp+552], rax
	mov QWORD PTR [rsp+560], rax
	mov QWORD PTR [rsp+568], rax
	mov rax, 0
	sub rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rsp+832], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rsp+840], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rsp+848], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rsp+856], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rsp+864], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rsp+872], rax
	sbb rax, rax
	mov QWORD PTR [rsp+880], rax
	mov rax, 0
	sub rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rsp+888], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rsp+896], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rsp+904], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rsp+912], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rsp+920], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rsp+928], rax
	sbb rax, rax
	mov QWORD PTR [rsp+936], rax
	mov rax, 0
	sub rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rsp+944], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rsp+952], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rsp+960], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rsp+968], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rsp+976], rax
	mov rax, 0
	sbb rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rsp+984], rax
	sbb rax, rax
	mov QWORD PTR [rsp+992], rax
	mov rax, QWORD PTR [rsp+832]
	and rax, r15
	mov QWORD PTR [rsp+576], rax
	mov rax, QWORD PTR [rsp+832]
	mov rdx, QWORD PTR [rsp+840]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rsp+608], rdx
	mov rax, QWORD PTR [rsp+840]
	mov rdx, QWORD PTR [rsp+848]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rsp+640], rdx
	mov rax, QWORD PTR [rsp+848]
	mov rdx, QWORD PTR [rsp+856]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rsp+672], rdx
	mov rax, QWORD PTR [rsp+856]
	mov rdx, QWORD PTR [rsp+864]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rsp+704], rdx
	mov rax, QWORD PTR [rsp+864]
	mov rdx, QWORD PTR [rsp+872]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rsp+736], rdx
	mov rax, QWORD PTR [rsp+864]
	mov rdx, QWORD PTR [rsp+872]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rsp+768], rdx
	mov rax, QWORD PTR [rsp+872]
	mov rdx, QWORD PTR [rsp+880]
	shld rdx, rax, 20
	mov QWORD PTR [rsp+800], rdx
	mov rax, QWORD PTR [rsp+888]
	and rax, r15
	mov QWORD PTR [rsp+584], rax
	mov rax, QWORD PTR [rsp+888]
	mov rdx, QWORD PTR [rsp+896]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rsp+616], rdx
	mov rax, QWORD PTR [rsp+896]
	mov rdx, QWORD PTR [rsp+904]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rsp+648], rdx
	mov rax, QWORD PTR [rsp+904]
	mov rdx, QWORD PTR [rsp+912]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rsp+680], rdx
	mov rax, QWORD PTR [rsp+912]
	mov rdx, QWORD PTR [rsp+920]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rsp+712], rdx
	mov rax, QWORD PTR [rsp+920]
	mov rdx, QWORD PTR [rsp+928]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rsp+744], rdx
	mov rax, QWORD PTR [rsp+920]
	mov rdx, QWORD PTR [rsp+928]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rsp+776], rdx
	mov rax, QWORD PTR [rsp+928]
	mov rdx, QWORD PTR [rsp+936]
	shld rdx, rax, 20
	mov QWORD PTR [rsp+808], rdx
	mov rax, QWORD PTR [rsp+944]
	and rax, r15
	mov QWORD PTR [rsp+600], rax
	mov rax, QWORD PTR [rsp+944]
	mov rdx, QWORD PTR [rsp+952]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rsp+632], rdx
	mov rax, QWORD PTR [rsp+952]
	mov rdx, QWORD PTR [rsp+960]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rsp+664], rdx
	mov rax, QWORD PTR [rsp+960]
	mov rdx, QWORD PTR [rsp+968]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rsp+696], rdx
	mov rax, QWORD PTR [rsp+968]
	mov rdx, QWORD PTR [rsp+976]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rsp+728], rdx
	mov rax, QWORD PTR [rsp+976]
	mov rdx, QWORD PTR [rsp+984]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rsp+760], rdx
	mov rax, QWORD PTR [rsp+976]
	mov rdx, QWORD PTR [rsp+984]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rsp+792], rdx
	mov rax, QWORD PTR [rsp+984]
	mov rdx, QWORD PTR [rsp+992]
	shld rdx, rax, 20
	mov QWORD PTR [rsp+824], rdx
	mov QWORD PTR [rsp+592], 0
	mov QWORD PTR [rsp+624], 0
	mov QWORD PTR [rsp+656], 0
	mov QWORD PTR [rsp+688], 0
	mov QWORD PTR [rsp+720], 0
	mov QWORD PTR [rsp+752], 0
	mov QWORD PTR [rsp+784], 0
	mov QWORD PTR [rsp+816], 0
	vmovdqu64 ymm0, YMMWORD PTR [rsp+576]
	vmovdqu64 ymm2, YMMWORD PTR [rsp+608]
	vmovdqu64 ymm3, YMMWORD PTR [rsp+640]
	vmovdqu64 ymm4, YMMWORD PTR [rsp+672]
	vmovdqu64 ymm5, YMMWORD PTR [rsp+704]
	vmovdqu64 ymm6, YMMWORD PTR [rsp+736]
	vmovdqu64 ymm7, YMMWORD PTR [rsp+768]
	vmovdqu64 ymm8, YMMWORD PTR [rsp+800]
	vpaddq ymm8, ymm8, ymm27
	movabs rax, -4503599627370496
	mov QWORD PTR [rsp+160], rax
	mov QWORD PTR [rsp+192], 0
	mov QWORD PTR [rsp+168], rax
	mov QWORD PTR [rsp+200], 0
	mov QWORD PTR [rsp+176], rax
	mov QWORD PTR [rsp+208], 0
	mov QWORD PTR [rsp+184], rax
	mov QWORD PTR [rsp+216], 0
	mov eax, 15
	kmovw k1, eax
	mov eax, 0
	kmovw k2, eax
	mov r9, QWORD PTR [rdi+880]
	mov r12, r9
	and r12d, 67108863
	mov rax, r9
	shr rax, 26
	mov QWORD PTR [rsp+32], rax
	shl r9, 38
	shr r9, 32
	mov rbx, QWORD PTR [rdi+928]
	mov eax, ebx
	and eax, 67108863
	mov QWORD PTR [rsp+24], rax
	mov rax, rbx
	shr rax, 26
	mov QWORD PTR [rsp+40], rax
	mov r11d, 60
	shl rbx, 38
	shr rbx, 31
	bts rbx, r11
	xor ebp, ebp
	xor r10d, r10d
20:
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, rbp
	sar rdx, 63
	lea rsi, QWORD PTR [rbp+1]
	mov r8, rbp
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
	mov rbp, rcx
	sar rbp, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, rbp
	cmovb rdx, r8
	xor rbx, rax
	sub rbp, rbx
	vmovdqu64 ymm17, YMMWORD PTR [rsp+160]
	vmovdqu64 ymm18, YMMWORD PTR [rsp+192]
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
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+320]
	vpsrlq ymm21, ymm22, 52
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm0
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm0
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+320]
	vpermq ymm24, ymm2, 177
	vpmadd52luq ymm22, ymm17, ymm2
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+352]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm9, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rsp+224], ymm9
	mov r14, r12
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rcx, r9
	test rbp, 128
	cmove rcx, r10
	mov rsi, rbp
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
	mov rbp, r9
	test rsi, 128
	cmove rbp, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, rbp
	cmovb r9, rdx
	cmovb rbx, r8
	xor rbp, rcx
	sub rdx, rbp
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
	mov rbp, rbx
	sar rbp, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp rbp, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, rbp
	sub rax, rsi
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm2
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm2
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+352]
	vpermq ymm23, ymm3, 177
	vpmadd52luq ymm22, ymm17, ymm3
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+384]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm10, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rsp+256], ymm10
	mov QWORD PTR [rsp+48], r13
	mov rdx, r9
	test rax, 128
	cmove rdx, r10
	mov rbx, rax
	sar rbx, 1
	mov rsi, rcx
	sar rsi, 63
	lea rbp, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb rbp, r8
	xor rdx, rsi
	sub rbx, rdx
	mov r14, QWORD PTR [rsp+24]
	imul r14, r13
	mov r15, QWORD PTR [rsp+32]
	imul r14, r15
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, rbp
	sar rdx, 63
	lea rsi, QWORD PTR [rbp+1]
	mov r8, rbp
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov r15, QWORD PTR [rsp+40]
	sub r15, r14
	and r15d, 33554431
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov rbp, rcx
	sar rbp, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, rbp
	cmovb rdx, r8
	xor rbx, rax
	sub rbp, rbx
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm3
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm3
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+384]
	vpermq ymm24, ymm4, 177
	vpmadd52luq ymm22, ymm17, ymm4
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+416]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm11, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rsp+288], ymm11
	shl r15, 6
	mov QWORD PTR [rsp+56], r15
	add r15, r15
	mov QWORD PTR [rsp+64], r15
	mov rcx, r9
	test rbp, 128
	cmove rcx, r10
	mov rsi, rbp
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
	mov rbp, r9
	test rsi, 128
	cmove rbp, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, rbp
	cmovb r9, rdx
	cmovb rbx, r8
	xor rbp, rcx
	sub rdx, rbp
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov rbp, rbx
	sar rbp, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp rbp, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, rbp
	sub rax, rsi
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm4
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm4
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+416]
	vpermq ymm23, ymm5, 177
	vpmadd52luq ymm22, ymm17, ymm5
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+448]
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
	lea rbp, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb rbp, r8
	xor rdx, rsi
	sub rbx, rdx
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, rbp
	sar rdx, 63
	lea rsi, QWORD PTR [rbp+1]
	mov r8, rbp
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov rbp, rcx
	sar rbp, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, rbp
	cmovb rdx, r8
	xor rbx, rax
	sub rbp, rbx
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm5
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm5
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+448]
	vpermq ymm24, ymm6, 177
	vpmadd52luq ymm22, ymm17, ymm6
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+480]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm13, ymm22, ymm26
	mov rcx, r9
	test rbp, 128
	cmove rcx, r10
	mov rsi, rbp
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
	mov rbp, r9
	test rsi, 128
	cmove rbp, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, rbp
	cmovb r9, rdx
	cmovb rbx, r8
	xor rbp, rcx
	sub rdx, rbp
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov rbp, rbx
	sar rbp, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp rbp, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, rbp
	sub rax, rsi
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm6
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm6
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+480]
	vpermq ymm23, ymm7, 177
	vpmadd52luq ymm22, ymm17, ymm7
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+512]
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
	lea rbp, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb rbp, r8
	xor rdx, rsi
	sub rbx, rdx
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, rbp
	sar rdx, 63
	lea rsi, QWORD PTR [rbp+1]
	mov r8, rbp
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov rbp, rcx
	sar rbp, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, rbp
	cmovb rdx, r8
	xor rbx, rax
	sub rbp, rbx
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm7
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm7
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+512]
	vpermq ymm24, ymm8, 177
	vpmadd52luq ymm22, ymm17, ymm8
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+544]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm15, ymm22, ymm26
	mov rcx, r9
	test rbp, 128
	cmove rcx, r10
	mov rsi, rbp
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
	mov rbp, r9
	test rsi, 128
	cmove rbp, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, rbp
	cmovb r9, rdx
	cmovb rbx, r8
	xor rbp, rcx
	sub rdx, rbp
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov rbp, rbx
	sar rbp, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp rbp, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, rbp
	sub rax, rsi
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm8
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm8
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+544]
	vpsubq ymm22, ymm22, ymm19
	vpaddq ymm16, ymm22, ymm21
	mov rdx, r9
	test rax, 128
	cmove rdx, r10
	mov rbx, rax
	sar rbx, 1
	mov rsi, rcx
	sar rsi, 63
	lea rbp, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb rbp, r8
	xor rdx, rsi
	sub rbx, rdx
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, rbp
	sar rdx, 63
	lea rsi, QWORD PTR [rbp+1]
	mov r8, rbp
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov rbp, rcx
	sar rbp, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, rbp
	cmovb rdx, r8
	xor rbx, rax
	sub rbp, rbx
	movabs r12, 4294967296
	lea r13, QWORD PTR [r9+r12*1]
	sar r13, 33
	lea r14, QWORD PTR [rbp+r12*2]
	sar r14, 34
	mov QWORD PTR [rsp+120], r9
	mov QWORD PTR [rsp+128], rbp
	mov r15, r13
	mov r12, QWORD PTR [rsp+56]
	imul r15, r12
	add r15, r9
	and r15d, 2147483584
	mov r12, r14
	mov rcx, QWORD PTR [rsp+64]
	imul r12, rcx
	add r12, rbp
	and r12d, -128
	mov r9, r15
	mov rcx, r12
	bts rcx, r11
	shr r15, 6
	shr r12, 7
	mov QWORD PTR [rsp+72], r12
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov rbp, rdx
	neg rbp
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, rbp
	xor rsi, rax
	sub rbx, rsi
	lea r12, QWORD PTR [r13+r13*1]
	neg r12
	mov QWORD PTR [rsp+104], r12
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov rbp, r8
	neg rbp
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, rbp
	xor rcx, rsi
	sub rdx, rcx
	lea r12, QWORD PTR [r14+r14*1]
	neg r12
	mov QWORD PTR [rsp+112], r12
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov rbp, rax
	neg rbp
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, rbp
	xor rbx, rcx
	sub r8, rbx
	mov r12, QWORD PTR [rsp+24]
	imul r13, r12
	mov r12, QWORD PTR [rsp+120]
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
	mov rbp, rsi
	neg rbp
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, rbp
	xor rdx, rbx
	sub rax, rdx
	mov r13, QWORD PTR [rsp+48]
	imul r12, r13
	shl r12, 32
	sar r12, 32
	add r12, r12
	neg r12
	mov QWORD PTR [rsp+88], r12
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov rbp, rcx
	neg rbp
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, rbp
	xor r8, rdx
	sub rsi, r8
	mov r12, QWORD PTR [rsp+24]
	imul r14, r12
	mov r12, QWORD PTR [rsp+128]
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
	mov rbp, rbx
	neg rbp
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, rbp
	xor rax, r8
	sub rcx, rax
	mov r13, QWORD PTR [rsp+48]
	imul r12, r13
	shl r12, 32
	sar r12, 32
	add r12, r12
	neg r12
	mov QWORD PTR [rsp+96], r12
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov rbp, rdx
	neg rbp
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, rbp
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
	mov rbp, r8
	neg rbp
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, rbp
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
	mov rbp, rax
	neg rbp
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, rbp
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
	mov rbp, rsi
	neg rbp
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, rbp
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
	mov rbp, rcx
	neg rbp
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, rbp
	xor r8, rdx
	sub rsi, r8
	mov QWORD PTR [rsp+80], r13
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov rbp, rbx
	neg rbp
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, rbp
	xor rax, r8
	sub rcx, rax
	vmovdqa64 ymm0, ymm9
	vmovdqa64 ymm2, ymm10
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
	mov rbp, rdx
	neg rbp
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, rbp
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
	mov rbp, r8
	neg rbp
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, rbp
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
	mov rbp, rax
	neg rbp
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, rbp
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
	mov rbp, rsi
	neg rbp
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, rbp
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
	mov rbp, rcx
	neg rbp
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, rbp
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
	mov rbp, rbx
	neg rbp
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, rbp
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
	mov rbp, rdx
	neg rbp
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, rbp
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
	mov rbp, r8
	neg rbp
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, rbp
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
	mov rbp, rax
	neg rbp
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, rbp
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
	mov rbp, rsi
	neg rbp
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, rbp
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
	mov rbp, rcx
	neg rbp
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, rbp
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
	mov rbp, rbx
	neg rbp
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, rbp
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
	mov rbp, rdx
	neg rbp
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, rbp
	xor rsi, rax
	sub rbx, rsi
	mov QWORD PTR [rsp+16], r8
	movabs r12, 8589934592
	lea r13, QWORD PTR [r9+r12*1]
	sar r13, 34
	lea r14, QWORD PTR [rbx+r12*2]
	sar r14, 35
	mov r15, r13
	mov r10, QWORD PTR [rsp+72]
	imul r15, r10
	and r9, -64
	shl r9, 19
	sub r9, r15
	mov r10, QWORD PTR [rsp+80]
	imul r9, r10
	shl r9, 32
	sar r9, 32
	mov r15, r14
	mov r10, QWORD PTR [rsp+72]
	imul r15, r10
	and rbx, -128
	shl rbx, 18
	sub rbx, r15
	mov r10, QWORD PTR [rsp+80]
	imul rbx, r10
	shl rbx, 32
	sar rbx, 32
	mov r12, r9
	mov r10, QWORD PTR [rsp+88]
	imul r12, r10
	mov rbp, r13
	mov r10, QWORD PTR [rsp+96]
	imul rbp, r10
	add r12, rbp
	mov r15, r9
	mov r10, QWORD PTR [rsp+104]
	imul r15, r10
	mov rbp, r13
	mov r10, QWORD PTR [rsp+112]
	imul rbp, r10
	add r15, rbp
	mov rcx, rbx
	mov r10, QWORD PTR [rsp+88]
	imul rcx, r10
	mov rbp, r14
	mov r10, QWORD PTR [rsp+96]
	imul rbp, r10
	add rcx, rbp
	mov rsi, rbx
	mov r10, QWORD PTR [rsp+104]
	imul rsi, r10
	mov rbp, r14
	mov r10, QWORD PTR [rsp+112]
	imul rbp, r10
	add rsi, rbp
	mov QWORD PTR [rsp+160], r12
	mov QWORD PTR [rsp+168], rsi
	mov QWORD PTR [rsp+176], r12
	mov QWORD PTR [rsp+184], rsi
	mov QWORD PTR [rsp+192], r15
	mov QWORD PTR [rsp+200], rcx
	mov QWORD PTR [rsp+208], r15
	mov QWORD PTR [rsp+216], rcx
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
	mov rax, QWORD PTR [rsp+224]
	mul r12
	mov r9, rax
	mov r13, rdx
	mov rbp, r12
	sar rbp, 63
	and rbp, QWORD PTR [rsp+224]
	sub r13, rbp
	mov rax, QWORD PTR [rsp+232]
	mul r15
	add r9, rax
	adc r13, rdx
	mov rbp, r15
	sar rbp, 63
	and rbp, QWORD PTR [rsp+232]
	sub r13, rbp
	shld r13, r9, 12
	mov rbp, QWORD PTR [rsp+256]
	imul rbp, r12
	add r13, rbp
	mov rbp, QWORD PTR [rsp+264]
	imul rbp, r15
	add r13, rbp
	mov rbp, QWORD PTR [rsp+288]
	imul rbp, r12
	mov r14, QWORD PTR [rsp+296]
	imul r14, r15
	add rbp, r14
	shl rbp, 52
	add r13, rbp
	mov r10, r13
	mov rax, QWORD PTR [rsp+224]
	mul rcx
	mov r9, rax
	mov r13, rdx
	mov rbp, rcx
	sar rbp, 63
	and rbp, QWORD PTR [rsp+224]
	sub r13, rbp
	mov rax, QWORD PTR [rsp+232]
	mul rsi
	add r9, rax
	adc r13, rdx
	mov rbp, rsi
	sar rbp, 63
	and rbp, QWORD PTR [rsp+232]
	sub r13, rbp
	shld r13, r9, 12
	mov rbp, QWORD PTR [rsp+256]
	imul rbp, rcx
	add r13, rbp
	mov rbp, QWORD PTR [rsp+264]
	imul rbp, rsi
	add r13, rbp
	mov rbp, QWORD PTR [rsp+288]
	imul rbp, rcx
	mov r14, QWORD PTR [rsp+296]
	imul r14, rsi
	add rbp, r14
	shl rbp, 52
	add r13, rbp
	mov rbx, r13
	mov r9, r10
	shl r9, 38
	shr r9, 32
	mov r12, r10
	and r12d, 67108863
	shr r10, 26
	mov QWORD PTR [rsp+32], r10
	mov eax, ebx
	and eax, 67108863
	mov QWORD PTR [rsp+24], rax
	mov rax, rbx
	shr rax, 26
	mov QWORD PTR [rsp+40], rax
	shl rbx, 38
	shr rbx, 31
	bts rbx, r11
	mov rbp, QWORD PTR [rsp+16]
	xor r10d, r10d
	dec QWORD PTR [rsp+8]
jne 20b
	vmovdqu64 ymm17, YMMWORD PTR [rsp+160]
	vmovdqu64 ymm18, YMMWORD PTR [rsp+192]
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
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+320]
	vpsrlq ymm21, ymm22, 52
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm0
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm0
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+320]
	vpermq ymm24, ymm2, 177
	vpmadd52luq ymm22, ymm17, ymm2
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+352]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm9, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm2
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm2
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+352]
	vpermq ymm23, ymm3, 177
	vpmadd52luq ymm22, ymm17, ymm3
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+384]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm10, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm3
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm3
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+384]
	vpermq ymm24, ymm4, 177
	vpmadd52luq ymm22, ymm17, ymm4
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+416]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm11, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm4
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm4
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+416]
	vpermq ymm23, ymm5, 177
	vpmadd52luq ymm22, ymm17, ymm5
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+448]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm12, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm5
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm5
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+448]
	vpermq ymm24, ymm6, 177
	vpmadd52luq ymm22, ymm17, ymm6
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+480]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm13, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm6
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm6
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+480]
	vpermq ymm23, ymm7, 177
	vpmadd52luq ymm22, ymm17, ymm7
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+512]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm14, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm7
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm7
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+512]
	vpermq ymm24, ymm8, 177
	vpmadd52luq ymm22, ymm17, ymm8
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rsp+544]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm15, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm8
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm8
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rsp+544]
	vpsubq ymm22, ymm22, ymm19
	vpaddq ymm16, ymm22, ymm21
	vmovdqu64 YMMWORD PTR [rsp+576], ymm9
	vmovdqu64 YMMWORD PTR [rsp+608], ymm10
	vmovdqu64 YMMWORD PTR [rsp+640], ymm11
	vmovdqu64 YMMWORD PTR [rsp+672], ymm12
	vmovdqu64 YMMWORD PTR [rsp+704], ymm13
	vmovdqu64 YMMWORD PTR [rsp+736], ymm14
	vmovdqu64 YMMWORD PTR [rsp+768], ymm15
	vmovdqu64 YMMWORD PTR [rsp+800], ymm16
	mov r8, QWORD PTR [rsp+624]
	mov r9, r8
	shl r8, 52
	or r8, QWORD PTR [rsp+592]
	shr r9, 12
	mov rax, QWORD PTR [rsp+656]
	mov r10, rax
	shl rax, 40
	or r9, rax
	shr r10, 24
	mov rax, QWORD PTR [rsp+688]
	mov r11, rax
	shl rax, 28
	or r10, rax
	shr r11, 36
	mov rax, QWORD PTR [rsp+720]
	mov r12, rax
	shl rax, 16
	or r11, rax
	shr r12, 48
	mov rax, QWORD PTR [rsp+752]
	shl rax, 4
	or r12, rax
	mov rax, QWORD PTR [rsp+784]
	mov r13, rax
	shl rax, 56
	or r12, rax
	shr r13, 8
	mov r14, QWORD PTR [rsp+816]
	sub r14, QWORD PTR [rsp+136]
	mov rax, r14
	shl rax, 44
	or r13, rax
	sar r14, 20
	mov rcx, QWORD PTR [rsp+576]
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
	mov rax, QWORD PTR [rdi+880]
	shl rax, 5
	mov rbx, QWORD PTR [rdi+888]
	mov r15, QWORD PTR [rdi+880]
	shld rbx, r15, 5
	mov rcx, QWORD PTR [rdi+896]
	mov r15, QWORD PTR [rdi+888]
	shld rcx, r15, 5
	mov rdx, QWORD PTR [rdi+904]
	mov r15, QWORD PTR [rdi+896]
	shld rdx, r15, 5
	mov rsi, QWORD PTR [rdi+912]
	mov r15, QWORD PTR [rdi+904]
	shld rsi, r15, 5
	mov rbp, QWORD PTR [rdi+920]
	mov r15, QWORD PTR [rdi+912]
	shld rbp, r15, 5
	mov r15, QWORD PTR [rdi+920]
	shr r15, 59
	add r8, rax
	adc r9, rbx
	adc r10, rcx
	adc r11, rdx
	adc r12, rsi
	adc r13, rbp
	adc r14, r15
	mov rdx, QWORD PTR [rdi+4048]
	imul rdx, r8
	xor r15d, r15d
	mulx rcx, rax, QWORD PTR [rdi+880]
	adcx r8, rax
	adox r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+888]
	adcx r9, rax
	adox r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+896]
	adcx r10, rax
	adox r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+904]
	adcx r11, rax
	adox r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+912]
	adcx r12, rax
	adox r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+920]
	adcx r13, rax
	adox r14, rcx
	mov eax, 0
	adcx r14, rax
	adox r15, rax
	adcx r15, rax
	mov rdx, QWORD PTR [rdi+4048]
	imul rdx, r9
	and edx, 2047
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rdi+880]
	adcx r9, rax
	adox r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+888]
	adcx r10, rax
	adox r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+896]
	adcx r11, rax
	adox r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+904]
	adcx r12, rax
	adox r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+912]
	adcx r13, rax
	adox r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+920]
	adcx r14, rax
	adox r15, rcx
	mov eax, 0
	adcx r15, rax
	mov rax, r10
	shld rax, r9, 53
	mov r9, rax
	mov rax, r11
	shld rax, r10, 53
	mov r10, rax
	mov rax, r12
	shld rax, r11, 53
	mov r11, rax
	mov rax, r13
	shld rax, r12, 53
	mov r12, rax
	mov rax, r14
	shld rax, r13, 53
	mov r13, rax
	mov rax, r15
	shld rax, r14, 53
	mov r14, rax
	shr r15, 11
	mov rax, r9
	sub rax, QWORD PTR [rdi+880]
	mov rbx, r10
	sbb rbx, QWORD PTR [rdi+888]
	mov rcx, r11
	sbb rcx, QWORD PTR [rdi+896]
	mov rdx, r12
	sbb rdx, QWORD PTR [rdi+904]
	mov rsi, r13
	sbb rsi, QWORD PTR [rdi+912]
	mov rbp, r14
	sbb rbp, QWORD PTR [rdi+920]
	sbb r15, 0
	cmovb rax, r9
	mov QWORD PTR [rdi+1456], rax
	cmovb rbx, r10
	mov QWORD PTR [rdi+1464], rbx
	cmovb rcx, r11
	mov QWORD PTR [rdi+1472], rcx
	cmovb rdx, r12
	mov QWORD PTR [rdi+1480], rdx
	cmovb rsi, r13
	mov QWORD PTR [rdi+1488], rsi
	cmovb rbp, r14
	mov QWORD PTR [rdi+1496], rbp
	mov rbp, QWORD PTR [rsp]
	add rsp, 1024
	ret
