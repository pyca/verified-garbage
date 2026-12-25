// The functions of `src/internal/vg_inv9_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv9_ifma:
	movq xmm0, rbx
	movq xmm2, r12
	movq xmm3, r13
	movq xmm4, r14
	movq xmm5, r15
	movabs rax, 2251799813685248
	mov QWORD PTR [rdi+5568], rax
	movabs rax, 4503599627370495
	mov QWORD PTR [rdi+5576], rax
	vpbroadcastq ymm14, QWORD PTR [rdi+5576]
	movabs rcx, 4503599627370495
	movabs r8, 2251799813685248
	mov rax, QWORD PTR [rdi+1288]
	and rax, rcx
	mov QWORD PTR [rdi+5056], rax
	mov rax, QWORD PTR [rdi+1360]
	and rax, rcx
	mov QWORD PTR [rdi+5064], rax
	mov rax, QWORD PTR [rdi+2224]
	and rax, rcx
	mov QWORD PTR [rdi+5080], rax
	xor eax, eax
	mov QWORD PTR [rdi+5072], rax
	mov rax, QWORD PTR [rdi+1296]
	mov rdx, QWORD PTR [rdi+1288]
	shld rax, rdx, 12
	and rax, rcx
	mov QWORD PTR [rdi+5088], rax
	mov rax, QWORD PTR [rdi+1368]
	mov rdx, QWORD PTR [rdi+1360]
	shld rax, rdx, 12
	and rax, rcx
	mov QWORD PTR [rdi+5096], rax
	mov rax, QWORD PTR [rdi+2232]
	mov rdx, QWORD PTR [rdi+2224]
	shld rax, rdx, 12
	and rax, rcx
	mov QWORD PTR [rdi+5112], rax
	xor eax, eax
	mov QWORD PTR [rdi+5104], rax
	mov rax, QWORD PTR [rdi+1304]
	mov rdx, QWORD PTR [rdi+1296]
	shld rax, rdx, 24
	and rax, rcx
	mov QWORD PTR [rdi+5120], rax
	mov rax, QWORD PTR [rdi+1376]
	mov rdx, QWORD PTR [rdi+1368]
	shld rax, rdx, 24
	and rax, rcx
	mov QWORD PTR [rdi+5128], rax
	mov rax, QWORD PTR [rdi+2240]
	mov rdx, QWORD PTR [rdi+2232]
	shld rax, rdx, 24
	and rax, rcx
	mov QWORD PTR [rdi+5144], rax
	xor eax, eax
	mov QWORD PTR [rdi+5136], rax
	mov rax, QWORD PTR [rdi+1312]
	mov rdx, QWORD PTR [rdi+1304]
	shld rax, rdx, 36
	and rax, rcx
	mov QWORD PTR [rdi+5152], rax
	mov rax, QWORD PTR [rdi+1384]
	mov rdx, QWORD PTR [rdi+1376]
	shld rax, rdx, 36
	and rax, rcx
	mov QWORD PTR [rdi+5160], rax
	mov rax, QWORD PTR [rdi+2248]
	mov rdx, QWORD PTR [rdi+2240]
	shld rax, rdx, 36
	and rax, rcx
	mov QWORD PTR [rdi+5176], rax
	xor eax, eax
	mov QWORD PTR [rdi+5168], rax
	mov rax, QWORD PTR [rdi+1320]
	mov rdx, QWORD PTR [rdi+1312]
	shld rax, rdx, 48
	and rax, rcx
	mov QWORD PTR [rdi+5184], rax
	mov rax, QWORD PTR [rdi+1392]
	mov rdx, QWORD PTR [rdi+1384]
	shld rax, rdx, 48
	and rax, rcx
	mov QWORD PTR [rdi+5192], rax
	mov rax, QWORD PTR [rdi+2256]
	mov rdx, QWORD PTR [rdi+2248]
	shld rax, rdx, 48
	and rax, rcx
	mov QWORD PTR [rdi+5208], rax
	xor eax, eax
	mov QWORD PTR [rdi+5200], rax
	mov rax, QWORD PTR [rdi+1320]
	shr rax, 4
	and rax, rcx
	mov QWORD PTR [rdi+5216], rax
	mov rax, QWORD PTR [rdi+1392]
	shr rax, 4
	and rax, rcx
	mov QWORD PTR [rdi+5224], rax
	mov rax, QWORD PTR [rdi+2256]
	shr rax, 4
	and rax, rcx
	mov QWORD PTR [rdi+5240], rax
	xor eax, eax
	mov QWORD PTR [rdi+5232], rax
	mov rax, QWORD PTR [rdi+1328]
	mov rdx, QWORD PTR [rdi+1320]
	shld rax, rdx, 8
	and rax, rcx
	mov QWORD PTR [rdi+5248], rax
	mov rax, QWORD PTR [rdi+1400]
	mov rdx, QWORD PTR [rdi+1392]
	shld rax, rdx, 8
	and rax, rcx
	mov QWORD PTR [rdi+5256], rax
	mov rax, QWORD PTR [rdi+2264]
	mov rdx, QWORD PTR [rdi+2256]
	shld rax, rdx, 8
	and rax, rcx
	mov QWORD PTR [rdi+5272], rax
	xor eax, eax
	mov QWORD PTR [rdi+5264], rax
	mov rax, QWORD PTR [rdi+1336]
	mov rdx, QWORD PTR [rdi+1328]
	shld rax, rdx, 20
	and rax, rcx
	mov QWORD PTR [rdi+5280], rax
	mov rax, QWORD PTR [rdi+1408]
	mov rdx, QWORD PTR [rdi+1400]
	shld rax, rdx, 20
	and rax, rcx
	mov QWORD PTR [rdi+5288], rax
	mov rax, QWORD PTR [rdi+2272]
	mov rdx, QWORD PTR [rdi+2264]
	shld rax, rdx, 20
	and rax, rcx
	mov QWORD PTR [rdi+5304], rax
	xor eax, eax
	mov QWORD PTR [rdi+5296], rax
	mov rax, QWORD PTR [rdi+1344]
	mov rdx, QWORD PTR [rdi+1336]
	shld rax, rdx, 32
	and rax, rcx
	mov QWORD PTR [rdi+5312], rax
	mov rax, QWORD PTR [rdi+1416]
	mov rdx, QWORD PTR [rdi+1408]
	shld rax, rdx, 32
	and rax, rcx
	mov QWORD PTR [rdi+5320], rax
	mov rax, QWORD PTR [rdi+2280]
	mov rdx, QWORD PTR [rdi+2272]
	shld rax, rdx, 32
	and rax, rcx
	mov QWORD PTR [rdi+5336], rax
	xor eax, eax
	mov QWORD PTR [rdi+5328], rax
	mov rax, QWORD PTR [rdi+1352]
	mov rdx, QWORD PTR [rdi+1344]
	shld rax, rdx, 44
	and rax, rcx
	mov QWORD PTR [rdi+5344], rax
	mov rax, QWORD PTR [rdi+1424]
	mov rdx, QWORD PTR [rdi+1416]
	shld rax, rdx, 44
	and rax, rcx
	mov QWORD PTR [rdi+5352], rax
	mov rax, QWORD PTR [rdi+2288]
	mov rdx, QWORD PTR [rdi+2280]
	shld rax, rdx, 44
	and rax, rcx
	mov QWORD PTR [rdi+5368], rax
	xor eax, eax
	mov QWORD PTR [rdi+5360], rax
	mov rax, QWORD PTR [rdi+1352]
	shr rax, 8
	add rax, r8
	mov QWORD PTR [rdi+5376], rax
	mov rax, QWORD PTR [rdi+1424]
	shr rax, 8
	add rax, r8
	mov QWORD PTR [rdi+5384], rax
	mov rax, QWORD PTR [rdi+2288]
	shr rax, 8
	add rax, r8
	mov QWORD PTR [rdi+5400], rax
	mov QWORD PTR [rdi+5392], r8
	vmovdqu64 ymm16, YMMWORD PTR [rdi+5056]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+5088]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+5120]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+5152]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+5184]
	vmovdqu64 ymm21, YMMWORD PTR [rdi+5216]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+5248]
	vmovdqu64 ymm23, YMMWORD PTR [rdi+5280]
	vmovdqu64 ymm24, YMMWORD PTR [rdi+5312]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+5344]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+5376]
	vmovdqu64 YMMWORD PTR [rdi+5440], ymm16
	vmovdqu64 YMMWORD PTR [rdi+5472], ymm17
	vmovdqu64 YMMWORD PTR [rdi+5504], ymm18
	mov rax, QWORD PTR [rdi+5056]
	mov QWORD PTR [rdi+5072], rax
	mov QWORD PTR [rdi+5080], rax
	xor eax, eax
	mov QWORD PTR [rdi+5056], rax
	mov QWORD PTR [rdi+5064], rax
	mov rax, QWORD PTR [rdi+5088]
	mov QWORD PTR [rdi+5104], rax
	mov QWORD PTR [rdi+5112], rax
	xor eax, eax
	mov QWORD PTR [rdi+5088], rax
	mov QWORD PTR [rdi+5096], rax
	mov rax, QWORD PTR [rdi+5120]
	mov QWORD PTR [rdi+5136], rax
	mov QWORD PTR [rdi+5144], rax
	xor eax, eax
	mov QWORD PTR [rdi+5120], rax
	mov QWORD PTR [rdi+5128], rax
	mov rax, QWORD PTR [rdi+5152]
	mov QWORD PTR [rdi+5168], rax
	mov QWORD PTR [rdi+5176], rax
	xor eax, eax
	mov QWORD PTR [rdi+5152], rax
	mov QWORD PTR [rdi+5160], rax
	mov rax, QWORD PTR [rdi+5184]
	mov QWORD PTR [rdi+5200], rax
	mov QWORD PTR [rdi+5208], rax
	xor eax, eax
	mov QWORD PTR [rdi+5184], rax
	mov QWORD PTR [rdi+5192], rax
	mov rax, QWORD PTR [rdi+5216]
	mov QWORD PTR [rdi+5232], rax
	mov QWORD PTR [rdi+5240], rax
	xor eax, eax
	mov QWORD PTR [rdi+5216], rax
	mov QWORD PTR [rdi+5224], rax
	mov rax, QWORD PTR [rdi+5248]
	mov QWORD PTR [rdi+5264], rax
	mov QWORD PTR [rdi+5272], rax
	xor eax, eax
	mov QWORD PTR [rdi+5248], rax
	mov QWORD PTR [rdi+5256], rax
	mov rax, QWORD PTR [rdi+5280]
	mov QWORD PTR [rdi+5296], rax
	mov QWORD PTR [rdi+5304], rax
	xor eax, eax
	mov QWORD PTR [rdi+5280], rax
	mov QWORD PTR [rdi+5288], rax
	mov rax, QWORD PTR [rdi+5312]
	mov QWORD PTR [rdi+5328], rax
	mov QWORD PTR [rdi+5336], rax
	xor eax, eax
	mov QWORD PTR [rdi+5312], rax
	mov QWORD PTR [rdi+5320], rax
	mov rax, QWORD PTR [rdi+5344]
	mov QWORD PTR [rdi+5360], rax
	mov QWORD PTR [rdi+5368], rax
	xor eax, eax
	mov QWORD PTR [rdi+5344], rax
	mov QWORD PTR [rdi+5352], rax
	mov rax, QWORD PTR [rdi+5376]
	sub rax, r8
	mov QWORD PTR [rdi+5392], rax
	mov QWORD PTR [rdi+5400], rax
	xor eax, eax
	mov QWORD PTR [rdi+5376], rax
	mov QWORD PTR [rdi+5384], rax
	mov rax, QWORD PTR [rdi+4024]
	mov QWORD PTR [rdi+5424], rax
	mov QWORD PTR [rdi+5432], rax
	xor eax, eax
	mov QWORD PTR [rdi+5408], rax
	mov QWORD PTR [rdi+5416], rax
	movabs r9, 2251799813685248
	mov r12, r9
	xor r10d, r10d
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+5440]
	mov rax, QWORD PTR [rdi+5472]
	mov rdx, rax
	shl rax, 52
	or rcx, rax
	mov QWORD PTR [rdi+5536], rcx
	shr rdx, 12
	mov rax, QWORD PTR [rdi+5504]
	shl rax, 40
	or rdx, rax
	mov QWORD PTR [rdi+5544], rdx
	mov rcx, QWORD PTR [rdi+5448]
	mov rax, QWORD PTR [rdi+5480]
	mov rdx, rax
	shl rax, 52
	or rcx, rax
	mov QWORD PTR [rdi+5552], rcx
	shr rdx, 12
	mov rax, QWORD PTR [rdi+5512]
	shl rax, 40
	or rdx, rax
	mov QWORD PTR [rdi+5560], rdx
	mov rcx, QWORD PTR [rdi+5536]
	mov rax, r9
	mul rcx
	mov rsi, rax
	mov r8, rdx
	mov rax, QWORD PTR [rdi+5544]
	imul rax, r9
	add r8, rax
	mov rax, r9
	sar rax, 63
	and rax, rcx
	sub r8, rax
	mov rcx, QWORD PTR [rdi+5552]
	mov rax, r10
	mul rcx
	add rsi, rax
	adc r8, rdx
	mov rax, QWORD PTR [rdi+5560]
	imul rax, r10
	add r8, rax
	mov rax, r10
	sar rax, 63
	and rax, rcx
	sub r8, rax
	shld r8, rsi, 13
	neg r8
	mov r14, r8
	mov rcx, QWORD PTR [rdi+5536]
	mov rax, r11
	mul rcx
	mov rsi, rax
	mov r8, rdx
	mov rax, QWORD PTR [rdi+5544]
	imul rax, r11
	add r8, rax
	mov rax, r11
	sar rax, 63
	and rax, rcx
	sub r8, rax
	mov rcx, QWORD PTR [rdi+5552]
	mov rax, r12
	mul rcx
	add rsi, rax
	adc r8, rdx
	mov rax, QWORD PTR [rdi+5560]
	imul rax, r12
	add r8, rax
	mov rax, r12
	sar rax, 63
	and rax, rcx
	sub r8, rax
	shld r8, rsi, 13
	neg r8
	mov r15, r8
	neg r9
	neg r10
	neg r11
	neg r12
	vmovq xmm9, r9
	vmovq xmm11, r12
	vpermq ymm12, ymm11, 81
	vporq ymm12, ymm12, ymm9
	vpermq ymm9, ymm9, 68
	vpermq ymm11, ymm11, 17
	vporq ymm9, ymm9, ymm11
	vpaddq ymm27, ymm9, ymm12
	vmovq xmm9, r10
	vmovq xmm11, r11
	vpermq ymm12, ymm11, 81
	vporq ymm12, ymm12, ymm9
	vpermq ymm9, ymm9, 68
	vpermq ymm11, ymm11, 17
	vporq ymm9, ymm9, ymm11
	vpaddq ymm28, ymm9, ymm12
	vpsraq ymm29, ymm27, 63
	vpsraq ymm30, ymm28, 63
	vpaddq ymm12, ymm27, ymm28
	vpsraq ymm13, ymm12, 1
	vpbroadcastq ymm9, QWORD PTR [rdi+5568]
	vpsubq ymm13, ymm13, ymm9
	vpsllq ymm12, ymm12, 63
	vpsrlq ymm12, ymm12, 12
	vmovdqu64 YMMWORD PTR [rdi+5536], ymm12
	mov ebx, 1
	mov eax, 23
	movq xmm0, rax
20:
	xor rbx, -1
	vpermq ymm6, ymm16, 177
	mov r8, r14
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, r15
	vmovdqa64 ymm12, ymm14
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpmadd52luq ymm12, ymm27, ymm16
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpmadd52luq ymm12, ymm28, ymm6
	shl rsi, 63
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpsrlq ymm8, ymm12, 52
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5408]
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	vpmadd52luq ymm31, ymm12, YMMWORD PTR [rdi+5408]
	shl rsi, 62
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpandq ymm9, ymm16, ymm29
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpandq ymm12, ymm6, ymm30
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpaddq ymm9, ymm9, ymm12
	shl rsi, 61
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpxorq ymm7, ymm7, ymm7
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpxorq ymm15, ymm15, ymm15
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	vpmadd52huq ymm7, ymm27, ymm16
	shl rsi, 60
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpmadd52huq ymm15, ymm28, ymm6
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5056]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpermq ymm11, ymm17, 177
	shl rsi, 59
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpmadd52luq ymm15, ymm27, ymm17
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpmadd52luq ymm7, ymm28, ymm11
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5088]
	mov rsi, rax
	shl rsi, 58
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpaddq ymm7, ymm7, ymm15
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpsubq ymm7, ymm7, ymm9
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpaddq ymm7, ymm7, ymm8
	mov rsi, r13
	shl rsi, 57
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpsraq ymm8, ymm7, 52
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpandq ymm16, ymm7, ymm14
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpandq ymm9, ymm17, ymm29
	mov rsi, rax
	shl rsi, 56
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpandq ymm12, ymm11, ymm30
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpaddq ymm9, ymm9, ymm12
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpxorq ymm7, ymm7, ymm7
	mov rsi, r13
	shl rsi, 55
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpxorq ymm15, ymm15, ymm15
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpmadd52huq ymm7, ymm27, ymm17
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52huq ymm15, ymm28, ymm11
	mov rsi, rax
	shl rsi, 54
	cmove r13, rax
	add rsi, rbx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5088]
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpermq ymm6, ymm18, 177
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm15, ymm27, ymm18
	mov rsi, r13
	shl rsi, 53
	cmove rax, r13
	add rsi, rbx
	vpmadd52luq ymm7, ymm28, ymm6
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5120]
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpaddq ymm7, ymm7, ymm15
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 52
	cmove r13, rax
	add rsi, rbx
	vpsubq ymm7, ymm7, ymm9
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpaddq ymm7, ymm7, ymm8
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpsraq ymm8, ymm7, 52
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 51
	cmove rax, r13
	add rsi, rbx
	vpandq ymm17, ymm7, ymm14
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpandq ymm9, ymm18, ymm29
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpandq ymm12, ymm6, ymm30
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 50
	cmove r13, rax
	add rsi, rbx
	vpaddq ymm9, ymm9, ymm12
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	vpxorq ymm7, ymm7, ymm7
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpxorq ymm15, ymm15, ymm15
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 49
	cmove rax, r13
	vpmadd52huq ymm7, ymm27, ymm18
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpmadd52huq ymm15, ymm28, ymm6
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5120]
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	vpermq ymm11, ymm19, 177
	shr r8, 48
	sub r8, 16384
	mov rsi, r13
	shr rsi, 47
	sub rsi, 16384
	vpmadd52luq ymm15, ymm27, ymm19
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, r14
	imul rax, r8
	vpmadd52luq ymm7, ymm28, ymm11
	mov rdx, r15
	imul rdx, rcx
	add rax, rdx
	shr rax, 15
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5152]
	imul r14, r13
	imul r15, rsi
	add r15, r14
	shr r15, 15
	mov r14, rax
	vpaddq ymm7, ymm7, ymm15
	mov r9, r8
	mov r10, rcx
	mov r11, r13
	mov r12, rsi
	vpsubq ymm7, ymm7, ymm9
	mov r8, r14
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, r15
	vpaddq ymm7, ymm7, ymm8
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpsraq ymm8, ymm7, 52
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpandq ymm18, ymm7, ymm14
	shl rsi, 63
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpandq ymm9, ymm19, ymm29
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpandq ymm12, ymm11, ymm30
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	vpaddq ymm9, ymm9, ymm12
	shl rsi, 62
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpxorq ymm7, ymm7, ymm7
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpxorq ymm15, ymm15, ymm15
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpmadd52huq ymm7, ymm27, ymm19
	shl rsi, 61
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpmadd52huq ymm15, ymm28, ymm11
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5152]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	vpermq ymm6, ymm20, 177
	shl rsi, 60
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpmadd52luq ymm15, ymm27, ymm20
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpmadd52luq ymm7, ymm28, ymm6
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5184]
	mov rsi, r13
	shl rsi, 59
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpaddq ymm7, ymm7, ymm15
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpsubq ymm7, ymm7, ymm9
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpaddq ymm7, ymm7, ymm8
	mov rsi, rax
	shl rsi, 58
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpsraq ymm8, ymm7, 52
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpandq ymm19, ymm7, ymm14
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpandq ymm9, ymm20, ymm29
	mov rsi, r13
	shl rsi, 57
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpandq ymm12, ymm6, ymm30
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpaddq ymm9, ymm9, ymm12
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpxorq ymm7, ymm7, ymm7
	mov rsi, rax
	shl rsi, 56
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpxorq ymm15, ymm15, ymm15
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpmadd52huq ymm7, ymm27, ymm20
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52huq ymm15, ymm28, ymm6
	mov rsi, r13
	shl rsi, 55
	cmove rax, r13
	add rsi, rbx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5184]
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpermq ymm11, ymm21, 177
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm15, ymm27, ymm21
	mov rsi, rax
	shl rsi, 54
	cmove r13, rax
	add rsi, rbx
	vpmadd52luq ymm7, ymm28, ymm11
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5216]
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpaddq ymm7, ymm7, ymm15
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 53
	cmove rax, r13
	add rsi, rbx
	vpsubq ymm7, ymm7, ymm9
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpaddq ymm7, ymm7, ymm8
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpsraq ymm8, ymm7, 52
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 52
	cmove r13, rax
	add rsi, rbx
	vpandq ymm20, ymm7, ymm14
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	vpandq ymm9, ymm21, ymm29
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpandq ymm12, ymm11, ymm30
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 51
	cmove rax, r13
	add rsi, rbx
	vpaddq ymm9, ymm9, ymm12
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpxorq ymm7, ymm7, ymm7
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpxorq ymm15, ymm15, ymm15
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 50
	cmove r13, rax
	vpmadd52huq ymm7, ymm27, ymm21
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	vpmadd52huq ymm15, ymm28, ymm11
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5216]
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 49
	cmove rax, r13
	vpermq ymm6, ymm22, 177
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpmadd52luq ymm15, ymm27, ymm22
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	vpmadd52luq ymm7, ymm28, ymm6
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5248]
	shr r8, 48
	sub r8, 16384
	mov rsi, r13
	shr rsi, 47
	sub rsi, 16384
	vpaddq ymm7, ymm7, ymm15
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, r14
	vpsubq ymm7, ymm7, ymm9
	imul rax, r8
	mov rdx, r15
	imul rdx, rcx
	add rax, rdx
	shr rax, 15
	vpaddq ymm7, ymm7, ymm8
	imul r14, r13
	imul r15, rsi
	add r15, r14
	shr r15, 15
	mov r14, rax
	vpsraq ymm8, ymm7, 52
	mov rax, r13
	imul rax, r9
	imul r9, r8
	mov rdx, rcx
	vpandq ymm21, ymm7, ymm14
	imul rdx, r11
	add r9, rdx
	imul r11, rsi
	add r11, rax
	mov rax, r13
	vpandq ymm9, ymm22, ymm29
	imul rax, r10
	imul r10, r8
	mov rdx, rcx
	imul rdx, r12
	vpandq ymm12, ymm6, ymm30
	add r10, rdx
	imul r12, rsi
	add r12, rax
	mov r8, r14
	and r8, 32767
	vpaddq ymm9, ymm9, ymm12
	movabs rax, 2147483648
	add r8, rax
	mov r13, r15
	and r13, 32767
	movabs rax, 140737488355328
	vpxorq ymm7, ymm7, ymm7
	add r13, rax
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	vpxorq ymm15, ymm15, ymm15
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 63
	cmove rax, r13
	vpmadd52huq ymm7, ymm27, ymm22
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpmadd52huq ymm15, ymm28, ymm6
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5248]
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 62
	cmove r13, rax
	vpermq ymm11, ymm23, 177
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	vpmadd52luq ymm15, ymm27, ymm23
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	vpmadd52luq ymm7, ymm28, ymm11
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 61
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5280]
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpaddq ymm7, ymm7, ymm15
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	vpsubq ymm7, ymm7, ymm9
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 60
	vpaddq ymm7, ymm7, ymm8
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	vpsraq ymm8, ymm7, 52
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	vpandq ymm22, ymm7, ymm14
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 59
	vpandq ymm9, ymm23, ymm29
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpandq ymm12, ymm11, ymm30
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpaddq ymm9, ymm9, ymm12
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 58
	vpxorq ymm7, ymm7, ymm7
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	vpxorq ymm15, ymm15, ymm15
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpmadd52huq ymm7, ymm27, ymm23
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 57
	vpmadd52huq ymm15, ymm28, ymm11
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5280]
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpermq ymm6, ymm24, 177
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 56
	vpmadd52luq ymm15, ymm27, ymm24
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpmadd52luq ymm7, ymm28, ymm6
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5312]
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpaddq ymm7, ymm7, ymm15
	shl rsi, 55
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpsubq ymm7, ymm7, ymm9
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpaddq ymm7, ymm7, ymm8
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	vpsraq ymm8, ymm7, 52
	shl rsi, 54
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpandq ymm23, ymm7, ymm14
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpandq ymm9, ymm24, ymm29
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpandq ymm12, ymm6, ymm30
	shl rsi, 53
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpaddq ymm9, ymm9, ymm12
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpxorq ymm7, ymm7, ymm7
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	vpxorq ymm15, ymm15, ymm15
	shl rsi, 52
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpmadd52huq ymm7, ymm27, ymm24
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpmadd52huq ymm15, ymm28, ymm6
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5312]
	shl rsi, 51
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpermq ymm11, ymm25, 177
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpmadd52luq ymm15, ymm27, ymm25
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	vpmadd52luq ymm7, ymm28, ymm11
	shl rsi, 50
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5344]
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpaddq ymm7, ymm7, ymm15
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpsubq ymm7, ymm7, ymm9
	mov rsi, r13
	shl rsi, 49
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpaddq ymm7, ymm7, ymm8
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	vpsraq ymm8, ymm7, 52
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	vpandq ymm24, ymm7, ymm14
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	vpandq ymm9, ymm25, ymm29
	mov rsi, r13
	shr rsi, 47
	sub rsi, 16384
	shl r13, 17
	vpandq ymm12, ymm11, ymm30
	shr r13, 48
	sub r13, 16384
	mov rax, r14
	imul rax, r8
	mov rdx, r15
	vpaddq ymm9, ymm9, ymm12
	imul rdx, rcx
	add rax, rdx
	shr rax, 15
	imul r14, r13
	imul r15, rsi
	vpxorq ymm7, ymm7, ymm7
	add r15, r14
	shr r15, 15
	mov r14, rax
	mov rax, r13
	vpxorq ymm15, ymm15, ymm15
	imul rax, r9
	imul r9, r8
	mov rdx, rcx
	imul rdx, r11
	add r9, rdx
	vpmadd52huq ymm7, ymm27, ymm25
	imul r11, rsi
	add r11, rax
	mov rax, r13
	imul rax, r10
	vpmadd52huq ymm15, ymm28, ymm11
	imul r10, r8
	mov rdx, rcx
	imul rdx, r12
	add r10, rdx
	imul r12, rsi
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5344]
	add r12, rax
	mov r8, r14
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	vpermq ymm6, ymm26, 177
	mov r13, r15
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	vpmadd52luq ymm15, ymm27, ymm26
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm7, ymm28, ymm6
	mov rsi, r13
	shl rsi, 63
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5376]
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpaddq ymm7, ymm7, ymm15
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpsubq ymm7, ymm7, ymm9
	mov rsi, rax
	shl rsi, 62
	cmove r13, rax
	add rsi, rbx
	vmovdqu64 ymm12, YMMWORD PTR [rdi+5536]
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpsubq ymm7, ymm7, ymm12
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpaddq ymm7, ymm7, ymm8
	mov rsi, r13
	shl rsi, 61
	cmove rax, r13
	add rsi, rbx
	vpsraq ymm8, ymm7, 52
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpandq ymm25, ymm7, ymm14
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpandq ymm9, ymm26, ymm29
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 60
	cmove r13, rax
	add rsi, rbx
	vpandq ymm12, ymm6, ymm30
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpaddq ymm9, ymm9, ymm12
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpxorq ymm7, ymm7, ymm7
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 59
	cmove rax, r13
	add rsi, rbx
	vpxorq ymm15, ymm15, ymm15
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpmadd52huq ymm7, ymm27, ymm26
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpmadd52huq ymm15, ymm28, ymm6
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 58
	cmove r13, rax
	add rsi, rbx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5376]
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm7, ymm7, ymm15
	sub rbx, 2
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	vpsubq ymm7, ymm7, ymm9
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	vpsubq ymm7, ymm7, ymm13
	sub r8, 16384
	mov rsi, r13
	shr rsi, 47
	sub rsi, 16384
	shl r13, 17
	vpaddq ymm26, ymm7, ymm8
	shr r13, 48
	sub r13, 16384
	mov rax, r13
	imul rax, r9
	imul r9, r8
	vmovdqu64 YMMWORD PTR [rdi+5440], ymm16
	mov rdx, rcx
	imul rdx, r11
	add r9, rdx
	imul r11, rsi
	vmovdqu64 YMMWORD PTR [rdi+5472], ymm17
	add r11, rax
	mov rax, r13
	imul rax, r10
	imul r10, r8
	mov rdx, rcx
	vmovdqu64 YMMWORD PTR [rdi+5504], ymm18
	imul rdx, r12
	add r10, rdx
	imul r12, rsi
	add r12, rax
	xor rbx, -1
	mov rcx, QWORD PTR [rdi+5440]
	mov rax, QWORD PTR [rdi+5472]
	mov rdx, rax
	shl rax, 52
	or rcx, rax
	mov QWORD PTR [rdi+5536], rcx
	shr rdx, 12
	mov rax, QWORD PTR [rdi+5504]
	shl rax, 40
	or rdx, rax
	mov QWORD PTR [rdi+5544], rdx
	mov rcx, QWORD PTR [rdi+5448]
	mov rax, QWORD PTR [rdi+5480]
	mov rdx, rax
	shl rax, 52
	or rcx, rax
	mov QWORD PTR [rdi+5552], rcx
	shr rdx, 12
	mov rax, QWORD PTR [rdi+5512]
	shl rax, 40
	or rdx, rax
	mov QWORD PTR [rdi+5560], rdx
	mov rcx, QWORD PTR [rdi+5536]
	mov rax, r9
	mul rcx
	mov rsi, rax
	mov r8, rdx
	mov rax, QWORD PTR [rdi+5544]
	imul rax, r9
	add r8, rax
	mov rax, r9
	sar rax, 63
	and rax, rcx
	sub r8, rax
	mov rcx, QWORD PTR [rdi+5552]
	mov rax, r10
	mul rcx
	add rsi, rax
	adc r8, rdx
	mov rax, QWORD PTR [rdi+5560]
	imul rax, r10
	add r8, rax
	mov rax, r10
	sar rax, 63
	and rax, rcx
	sub r8, rax
	shld r8, rsi, 13
	neg r8
	mov r14, r8
	mov rcx, QWORD PTR [rdi+5536]
	mov rax, r11
	mul rcx
	mov rsi, rax
	mov r8, rdx
	mov rax, QWORD PTR [rdi+5544]
	imul rax, r11
	add r8, rax
	mov rax, r11
	sar rax, 63
	and rax, rcx
	sub r8, rax
	mov rcx, QWORD PTR [rdi+5552]
	mov rax, r12
	mul rcx
	add rsi, rax
	adc r8, rdx
	mov rax, QWORD PTR [rdi+5560]
	imul rax, r12
	add r8, rax
	mov rax, r12
	sar rax, 63
	and rax, rcx
	sub r8, rax
	shld r8, rsi, 13
	neg r8
	mov r15, r8
	neg r9
	neg r10
	neg r11
	neg r12
	vmovq xmm9, r9
	vmovq xmm11, r12
	vpermq ymm12, ymm11, 81
	vporq ymm12, ymm12, ymm9
	vpermq ymm9, ymm9, 68
	vpermq ymm11, ymm11, 17
	vporq ymm9, ymm9, ymm11
	vpaddq ymm27, ymm9, ymm12
	vmovq xmm9, r10
	vmovq xmm11, r11
	vpermq ymm12, ymm11, 81
	vporq ymm12, ymm12, ymm9
	vpermq ymm9, ymm9, 68
	vpermq ymm11, ymm11, 17
	vporq ymm9, ymm9, ymm11
	vpaddq ymm28, ymm9, ymm12
	vpsraq ymm29, ymm27, 63
	vpsraq ymm30, ymm28, 63
	vpaddq ymm12, ymm27, ymm28
	vpsraq ymm13, ymm12, 1
	vpbroadcastq ymm9, QWORD PTR [rdi+5568]
	vpsubq ymm13, ymm13, ymm9
	vpsllq ymm12, ymm12, 63
	vpsrlq ymm12, ymm12, 12
	vmovdqu64 YMMWORD PTR [rdi+5536], ymm12
	movq rax, xmm0
	sub rax, 1
	movq xmm0, rax
	jne 20b
	xor rbx, -1
	vpermq ymm6, ymm16, 177
	mov r8, r14
	and r8, 32767
	movabs rax, 2147483648
	vmovdqa64 ymm12, ymm14
	add r8, rax
	mov r13, r15
	vpmadd52luq ymm12, ymm27, ymm16
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	vpmadd52luq ymm12, ymm28, ymm6
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpsrlq ymm8, ymm12, 52
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5408]
	mov rsi, r13
	shl rsi, 63
	vpmadd52luq ymm31, ymm12, YMMWORD PTR [rdi+5408]
	cmove rax, r13
	add rsi, rbx
	vpandq ymm9, ymm16, ymm29
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpandq ymm12, ymm6, ymm30
	add r8, r8
	sub rbx, 2
	vpaddq ymm9, ymm9, ymm12
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	vpxorq ymm7, ymm7, ymm7
	mov rcx, -2
	sub rcx, rbx
	vpxorq ymm15, ymm15, ymm15
	mov rsi, rax
	shl rsi, 62
	cmove r13, rax
	vpmadd52huq ymm7, ymm27, ymm16
	add rsi, rbx
	cmovb r13, rdx
	vpmadd52huq ymm15, ymm28, ymm6
	cmovb r8, rax
	cmovb rbx, rcx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5056]
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpermq ymm11, ymm17, 177
	mov rdx, r13
	sub rdx, r8
	vpmadd52luq ymm15, ymm27, ymm17
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpmadd52luq ymm7, ymm28, ymm11
	shl rsi, 61
	cmove rax, r13
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5088]
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpaddq ymm7, ymm7, ymm15
	cmovb rbx, rcx
	add r8, r8
	vpsubq ymm7, ymm7, ymm9
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpaddq ymm7, ymm7, ymm8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpsraq ymm8, ymm7, 52
	sub rcx, rbx
	mov rsi, rax
	vpandq ymm16, ymm7, ymm14
	shl rsi, 60
	cmove r13, rax
	add rsi, rbx
	vpandq ymm9, ymm17, ymm29
	cmovb r13, rdx
	cmovb r8, rax
	vpandq ymm12, ymm11, ymm30
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpaddq ymm9, ymm9, ymm12
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpxorq ymm7, ymm7, ymm7
	sub rdx, r8
	mov rcx, -2
	vpxorq ymm15, ymm15, ymm15
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 59
	vpmadd52huq ymm7, ymm27, ymm17
	cmove rax, r13
	add rsi, rbx
	vpmadd52huq ymm15, ymm28, ymm11
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5088]
	add r8, r8
	sub rbx, 2
	vpermq ymm6, ymm18, 177
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	vpmadd52luq ymm15, ymm27, ymm18
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm7, ymm28, ymm6
	mov rsi, rax
	shl rsi, 58
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5120]
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpaddq ymm7, ymm7, ymm15
	cmovb r8, rax
	cmovb rbx, rcx
	vpsubq ymm7, ymm7, ymm9
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpaddq ymm7, ymm7, ymm8
	mov rdx, r13
	sub rdx, r8
	vpsraq ymm8, ymm7, 52
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpandq ymm17, ymm7, ymm14
	shl rsi, 57
	cmove rax, r13
	vpandq ymm9, ymm18, ymm29
	add rsi, rbx
	cmovb rax, rdx
	vpandq ymm12, ymm6, ymm30
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm9, ymm9, ymm12
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpxorq ymm7, ymm7, ymm7
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpxorq ymm15, ymm15, ymm15
	sub rcx, rbx
	mov rsi, rax
	vpmadd52huq ymm7, ymm27, ymm18
	shl rsi, 56
	cmove r13, rax
	add rsi, rbx
	vpmadd52huq ymm15, ymm28, ymm6
	cmovb r13, rdx
	cmovb r8, rax
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5120]
	cmovb rbx, rcx
	add r8, r8
	vpermq ymm11, ymm19, 177
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpmadd52luq ymm15, ymm27, ymm19
	sub rdx, r8
	mov rcx, -2
	vpmadd52luq ymm7, ymm28, ymm11
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 55
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5152]
	cmove rax, r13
	add rsi, rbx
	vpaddq ymm7, ymm7, ymm15
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpsubq ymm7, ymm7, ymm9
	add r8, r8
	sub rbx, 2
	vpaddq ymm7, ymm7, ymm8
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpsraq ymm8, ymm7, 52
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpandq ymm18, ymm7, ymm14
	mov rsi, rax
	shl rsi, 54
	vpandq ymm9, ymm19, ymm29
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpandq ymm12, ymm11, ymm30
	cmovb r8, rax
	cmovb rbx, rcx
	vpaddq ymm9, ymm9, ymm12
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpxorq ymm7, ymm7, ymm7
	mov rdx, r13
	sub rdx, r8
	vpxorq ymm15, ymm15, ymm15
	mov rcx, -2
	sub rcx, rbx
	vpmadd52huq ymm7, ymm27, ymm19
	mov rsi, r13
	shl rsi, 53
	cmove rax, r13
	vpmadd52huq ymm15, ymm28, ymm11
	add rsi, rbx
	cmovb rax, rdx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5152]
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpermq ymm6, ymm20, 177
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpmadd52luq ymm15, ymm27, ymm20
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpmadd52luq ymm7, ymm28, ymm6
	sub rcx, rbx
	mov rsi, rax
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5184]
	shl rsi, 52
	cmove r13, rax
	vpaddq ymm7, ymm7, ymm15
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpsubq ymm7, ymm7, ymm9
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm7, ymm7, ymm8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpsraq ymm8, ymm7, 52
	sub rdx, r8
	mov rcx, -2
	vpandq ymm19, ymm7, ymm14
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 51
	vpandq ymm9, ymm20, ymm29
	cmove rax, r13
	add rsi, rbx
	vpandq ymm12, ymm6, ymm30
	cmovb rax, rdx
	cmovb r8, r13
	vpaddq ymm9, ymm9, ymm12
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpxorq ymm7, ymm7, ymm7
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpxorq ymm15, ymm15, ymm15
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52huq ymm7, ymm27, ymm20
	mov rsi, rax
	shl rsi, 50
	vpmadd52huq ymm15, ymm28, ymm6
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5184]
	cmovb r8, rax
	cmovb rbx, rcx
	vpermq ymm11, ymm21, 177
	add r8, r8
	sub rbx, 2
	vpmadd52luq ymm15, ymm27, ymm21
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	vpmadd52luq ymm7, ymm28, ymm11
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5216]
	mov rsi, r13
	shl rsi, 49
	cmove rax, r13
	vpaddq ymm7, ymm7, ymm15
	add rsi, rbx
	cmovb rax, rdx
	vpsubq ymm7, ymm7, ymm9
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm7, ymm7, ymm8
	sub rbx, 2
	mov r13, rax
	vpsraq ymm8, ymm7, 52
	movabs rcx, 2305878194659524608
	add r8, rcx
	vpandq ymm20, ymm7, ymm14
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	vpandq ymm9, ymm21, ymm29
	sub rcx, 16384
	shl r8, 17
	vpandq ymm12, ymm11, ymm30
	shr r8, 48
	sub r8, 16384
	mov rsi, r13
	vpaddq ymm9, ymm9, ymm12
	shr rsi, 47
	sub rsi, 16384
	vpxorq ymm7, ymm7, ymm7
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	vpxorq ymm15, ymm15, ymm15
	mov rax, r14
	imul rax, r8
	vpmadd52huq ymm7, ymm27, ymm21
	mov rdx, r15
	imul rdx, rcx
	vpmadd52huq ymm15, ymm28, ymm11
	add rax, rdx
	shr rax, 15
	imul r14, r13
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5216]
	imul r15, rsi
	add r15, r14
	vpermq ymm6, ymm22, 177
	shr r15, 15
	mov r14, rax
	mov r9, r8
	vpmadd52luq ymm15, ymm27, ymm22
	mov r10, rcx
	mov r11, r13
	vpmadd52luq ymm7, ymm28, ymm6
	mov r12, rsi
	mov r8, r14
	and r8, 32767
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5248]
	movabs rax, 2147483648
	add r8, rax
	vpaddq ymm7, ymm7, ymm15
	mov r13, r15
	and r13, 32767
	vpsubq ymm7, ymm7, ymm9
	movabs rax, 140737488355328
	add r13, rax
	lea rax, QWORD PTR [r13+r8*1]
	vpaddq ymm7, ymm7, ymm8
	mov rdx, r13
	sub rdx, r8
	vpsraq ymm8, ymm7, 52
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpandq ymm21, ymm7, ymm14
	shl rsi, 63
	cmove rax, r13
	vpandq ymm9, ymm22, ymm29
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpandq ymm12, ymm6, ymm30
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm9, ymm9, ymm12
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpxorq ymm7, ymm7, ymm7
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpxorq ymm15, ymm15, ymm15
	sub rcx, rbx
	mov rsi, rax
	vpmadd52huq ymm7, ymm27, ymm22
	shl rsi, 62
	cmove r13, rax
	add rsi, rbx
	vpmadd52huq ymm15, ymm28, ymm6
	cmovb r13, rdx
	cmovb r8, rax
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5248]
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpermq ymm11, ymm23, 177
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpmadd52luq ymm15, ymm27, ymm23
	sub rdx, r8
	mov rcx, -2
	vpmadd52luq ymm7, ymm28, ymm11
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 61
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5280]
	cmove rax, r13
	add rsi, rbx
	vpaddq ymm7, ymm7, ymm15
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpsubq ymm7, ymm7, ymm9
	add r8, r8
	sub rbx, 2
	vpaddq ymm7, ymm7, ymm8
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	vpsraq ymm8, ymm7, 52
	mov rcx, -2
	sub rcx, rbx
	vpandq ymm22, ymm7, ymm14
	mov rsi, rax
	shl rsi, 60
	vpandq ymm9, ymm23, ymm29
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpandq ymm12, ymm11, ymm30
	cmovb r8, rax
	cmovb rbx, rcx
	vpaddq ymm9, ymm9, ymm12
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpxorq ymm7, ymm7, ymm7
	mov rdx, r13
	sub rdx, r8
	vpxorq ymm15, ymm15, ymm15
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpmadd52huq ymm7, ymm27, ymm23
	shl rsi, 59
	cmove rax, r13
	vpmadd52huq ymm15, ymm28, ymm11
	add rsi, rbx
	cmovb rax, rdx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5280]
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpermq ymm6, ymm24, 177
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpmadd52luq ymm15, ymm27, ymm24
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpmadd52luq ymm7, ymm28, ymm6
	sub rcx, rbx
	mov rsi, rax
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5312]
	shl rsi, 58
	cmove r13, rax
	add rsi, rbx
	vpaddq ymm7, ymm7, ymm15
	cmovb r13, rdx
	cmovb r8, rax
	vpsubq ymm7, ymm7, ymm9
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm7, ymm7, ymm8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpsraq ymm8, ymm7, 52
	sub rdx, r8
	mov rcx, -2
	vpandq ymm23, ymm7, ymm14
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 57
	vpandq ymm9, ymm24, ymm29
	cmove rax, r13
	add rsi, rbx
	vpandq ymm12, ymm6, ymm30
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpaddq ymm9, ymm9, ymm12
	add r8, r8
	sub rbx, 2
	vpxorq ymm7, ymm7, ymm7
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpxorq ymm15, ymm15, ymm15
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52huq ymm7, ymm27, ymm24
	mov rsi, rax
	shl rsi, 56
	vpmadd52huq ymm15, ymm28, ymm6
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5312]
	cmovb r8, rax
	cmovb rbx, rcx
	vpermq ymm11, ymm25, 177
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpmadd52luq ymm15, ymm27, ymm25
	mov rdx, r13
	sub rdx, r8
	vpmadd52luq ymm7, ymm28, ymm11
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5344]
	mov rsi, r13
	shl rsi, 55
	cmove rax, r13
	vpaddq ymm7, ymm7, ymm15
	add rsi, rbx
	cmovb rax, rdx
	vpsubq ymm7, ymm7, ymm9
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm7, ymm7, ymm8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpsraq ymm8, ymm7, 52
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpandq ymm24, ymm7, ymm14
	sub rcx, rbx
	mov rsi, rax
	vpandq ymm9, ymm25, ymm29
	shl rsi, 54
	cmove r13, rax
	vpandq ymm12, ymm11, ymm30
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpaddq ymm9, ymm9, ymm12
	cmovb rbx, rcx
	add r8, r8
	vpxorq ymm7, ymm7, ymm7
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpxorq ymm15, ymm15, ymm15
	sub rdx, r8
	mov rcx, -2
	vpmadd52huq ymm7, ymm27, ymm25
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 53
	vpmadd52huq ymm15, ymm28, ymm11
	cmove rax, r13
	add rsi, rbx
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5344]
	cmovb rax, rdx
	cmovb r8, r13
	vpermq ymm6, ymm26, 177
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpmadd52luq ymm15, ymm27, ymm26
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpmadd52luq ymm7, ymm28, ymm6
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5376]
	mov rsi, rax
	shl rsi, 52
	vpaddq ymm7, ymm7, ymm15
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpsubq ymm7, ymm7, ymm9
	cmovb r8, rax
	cmovb rbx, rcx
	vmovdqu64 ymm12, YMMWORD PTR [rdi+5536]
	add r8, r8
	sub rbx, 2
	vpsubq ymm7, ymm7, ymm12
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	vpaddq ymm7, ymm7, ymm8
	mov rcx, -2
	sub rcx, rbx
	vpsraq ymm8, ymm7, 52
	mov rsi, r13
	shl rsi, 51
	cmove rax, r13
	vpandq ymm25, ymm7, ymm14
	add rsi, rbx
	cmovb rax, rdx
	vpandq ymm9, ymm26, ymm29
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpandq ymm12, ymm6, ymm30
	sub rbx, 2
	mov r13, rax
	vpaddq ymm9, ymm9, ymm12
	movabs rcx, 2305878194659524608
	add r8, rcx
	vpxorq ymm7, ymm7, ymm7
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	vpxorq ymm15, ymm15, ymm15
	sub rcx, 16384
	shl r8, 17
	vpmadd52huq ymm7, ymm27, ymm26
	shr r8, 48
	sub r8, 16384
	mov rsi, r13
	vpmadd52huq ymm15, ymm28, ymm6
	shr rsi, 47
	sub rsi, 16384
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5376]
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	vpaddq ymm7, ymm7, ymm15
	mov rax, r13
	imul rax, r9
	vpsubq ymm7, ymm7, ymm9
	imul r9, r8
	mov rdx, rcx
	vpsubq ymm7, ymm7, ymm13
	imul rdx, r11
	add r9, rdx
	imul r11, rsi
	vpaddq ymm26, ymm7, ymm8
	add r11, rax
	mov rax, r13
	vmovdqu64 YMMWORD PTR [rdi+5440], ymm16
	imul rax, r10
	imul r10, r8
	mov rdx, rcx
	vmovdqu64 YMMWORD PTR [rdi+5472], ymm17
	imul rdx, r12
	add r10, rdx
	vmovdqu64 YMMWORD PTR [rdi+5504], ymm18
	imul r12, rsi
	add r12, rax
	xor rbx, -1
	shl r9, 23
	shl r10, 23
	shl r11, 23
	shl r12, 23
	neg r9
	neg r10
	neg r11
	neg r12
	vmovq xmm9, r9
	vmovq xmm11, r12
	vpermq ymm12, ymm11, 81
	vporq ymm12, ymm12, ymm9
	vpermq ymm9, ymm9, 68
	vpermq ymm11, ymm11, 17
	vporq ymm9, ymm9, ymm11
	vpaddq ymm27, ymm9, ymm12
	vmovq xmm9, r10
	vmovq xmm11, r11
	vpermq ymm12, ymm11, 81
	vporq ymm12, ymm12, ymm9
	vpermq ymm9, ymm9, 68
	vpermq ymm11, ymm11, 17
	vporq ymm9, ymm9, ymm11
	vpaddq ymm28, ymm9, ymm12
	vpsraq ymm29, ymm27, 63
	vpsraq ymm30, ymm28, 63
	vpaddq ymm12, ymm27, ymm28
	vpsraq ymm13, ymm12, 1
	vpbroadcastq ymm9, QWORD PTR [rdi+5568]
	vpsubq ymm13, ymm13, ymm9
	vpsllq ymm12, ymm12, 63
	vpsrlq ymm12, ymm12, 12
	vmovdqu64 YMMWORD PTR [rdi+5536], ymm12
	vpermq ymm6, ymm16, 177
	vmovdqa64 ymm12, ymm14
	vpmadd52luq ymm12, ymm27, ymm16
	vpmadd52luq ymm12, ymm28, ymm6
	vpsrlq ymm8, ymm12, 52
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5408]
	vpmadd52luq ymm31, ymm12, YMMWORD PTR [rdi+5408]
	vpandq ymm9, ymm16, ymm29
	vpandq ymm12, ymm6, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm16
	vpmadd52huq ymm15, ymm28, ymm6
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5056]
	vpermq ymm11, ymm17, 177
	vpmadd52luq ymm15, ymm27, ymm17
	vpmadd52luq ymm7, ymm28, ymm11
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5088]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vpaddq ymm7, ymm7, ymm8
	vpsraq ymm8, ymm7, 52
	vpandq ymm16, ymm7, ymm14
	vpandq ymm9, ymm17, ymm29
	vpandq ymm12, ymm11, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm17
	vpmadd52huq ymm15, ymm28, ymm11
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5088]
	vpermq ymm6, ymm18, 177
	vpmadd52luq ymm15, ymm27, ymm18
	vpmadd52luq ymm7, ymm28, ymm6
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5120]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vpaddq ymm7, ymm7, ymm8
	vpsraq ymm8, ymm7, 52
	vpandq ymm17, ymm7, ymm14
	vpandq ymm9, ymm18, ymm29
	vpandq ymm12, ymm6, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm18
	vpmadd52huq ymm15, ymm28, ymm6
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5120]
	vpermq ymm11, ymm19, 177
	vpmadd52luq ymm15, ymm27, ymm19
	vpmadd52luq ymm7, ymm28, ymm11
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5152]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vpaddq ymm7, ymm7, ymm8
	vpsraq ymm8, ymm7, 52
	vpandq ymm18, ymm7, ymm14
	vpandq ymm9, ymm19, ymm29
	vpandq ymm12, ymm11, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm19
	vpmadd52huq ymm15, ymm28, ymm11
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5152]
	vpermq ymm6, ymm20, 177
	vpmadd52luq ymm15, ymm27, ymm20
	vpmadd52luq ymm7, ymm28, ymm6
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5184]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vpaddq ymm7, ymm7, ymm8
	vpsraq ymm8, ymm7, 52
	vpandq ymm19, ymm7, ymm14
	vpandq ymm9, ymm20, ymm29
	vpandq ymm12, ymm6, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm20
	vpmadd52huq ymm15, ymm28, ymm6
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5184]
	vpermq ymm11, ymm21, 177
	vpmadd52luq ymm15, ymm27, ymm21
	vpmadd52luq ymm7, ymm28, ymm11
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5216]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vpaddq ymm7, ymm7, ymm8
	vpsraq ymm8, ymm7, 52
	vpandq ymm20, ymm7, ymm14
	vpandq ymm9, ymm21, ymm29
	vpandq ymm12, ymm11, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm21
	vpmadd52huq ymm15, ymm28, ymm11
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5216]
	vpermq ymm6, ymm22, 177
	vpmadd52luq ymm15, ymm27, ymm22
	vpmadd52luq ymm7, ymm28, ymm6
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5248]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vpaddq ymm7, ymm7, ymm8
	vpsraq ymm8, ymm7, 52
	vpandq ymm21, ymm7, ymm14
	vpandq ymm9, ymm22, ymm29
	vpandq ymm12, ymm6, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm22
	vpmadd52huq ymm15, ymm28, ymm6
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5248]
	vpermq ymm11, ymm23, 177
	vpmadd52luq ymm15, ymm27, ymm23
	vpmadd52luq ymm7, ymm28, ymm11
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5280]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vpaddq ymm7, ymm7, ymm8
	vpsraq ymm8, ymm7, 52
	vpandq ymm22, ymm7, ymm14
	vpandq ymm9, ymm23, ymm29
	vpandq ymm12, ymm11, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm23
	vpmadd52huq ymm15, ymm28, ymm11
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5280]
	vpermq ymm6, ymm24, 177
	vpmadd52luq ymm15, ymm27, ymm24
	vpmadd52luq ymm7, ymm28, ymm6
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5312]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vpaddq ymm7, ymm7, ymm8
	vpsraq ymm8, ymm7, 52
	vpandq ymm23, ymm7, ymm14
	vpandq ymm9, ymm24, ymm29
	vpandq ymm12, ymm6, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm24
	vpmadd52huq ymm15, ymm28, ymm6
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5312]
	vpermq ymm11, ymm25, 177
	vpmadd52luq ymm15, ymm27, ymm25
	vpmadd52luq ymm7, ymm28, ymm11
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5344]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vpaddq ymm7, ymm7, ymm8
	vpsraq ymm8, ymm7, 52
	vpandq ymm24, ymm7, ymm14
	vpandq ymm9, ymm25, ymm29
	vpandq ymm12, ymm11, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm25
	vpmadd52huq ymm15, ymm28, ymm11
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5344]
	vpermq ymm6, ymm26, 177
	vpmadd52luq ymm15, ymm27, ymm26
	vpmadd52luq ymm7, ymm28, ymm6
	vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5376]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vmovdqu64 ymm12, YMMWORD PTR [rdi+5536]
	vpsubq ymm7, ymm7, ymm12
	vpaddq ymm7, ymm7, ymm8
	vpsraq ymm8, ymm7, 52
	vpandq ymm25, ymm7, ymm14
	vpandq ymm9, ymm26, ymm29
	vpandq ymm12, ymm6, ymm30
	vpaddq ymm9, ymm9, ymm12
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm7, ymm27, ymm26
	vpmadd52huq ymm15, ymm28, ymm6
	vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5376]
	vpaddq ymm7, ymm7, ymm15
	vpsubq ymm7, ymm7, ymm9
	vpsubq ymm7, ymm7, ymm13
	vpaddq ymm26, ymm7, ymm8
	vmovdqu64 YMMWORD PTR [rdi+5440], ymm26
	mov r10, QWORD PTR [rdi+5440]
	sub r10, QWORD PTR [rdi+5568]
	add r10, 1
	mov rax, r10
	neg rax
	or rax, r10
	sar rax, 63
	xor rax, -1
	mov r10, rax
	vmovdqu64 YMMWORD PTR [rdi+5296], ymm16
	vmovdqu64 YMMWORD PTR [rdi+5328], ymm17
	vmovdqu64 YMMWORD PTR [rdi+5360], ymm18
	vmovdqu64 YMMWORD PTR [rdi+5392], ymm19
	vmovdqu64 YMMWORD PTR [rdi+5424], ymm20
	vmovdqu64 YMMWORD PTR [rdi+5456], ymm21
	vmovdqu64 YMMWORD PTR [rdi+5488], ymm22
	vmovdqu64 YMMWORD PTR [rdi+5520], ymm23
	vmovdqu64 YMMWORD PTR [rdi+5552], ymm24
	vmovdqu64 YMMWORD PTR [rdi+5584], ymm25
	vmovdqu64 YMMWORD PTR [rdi+5616], ymm26
	vzeroupper
	movabs r9, 2251799813685248
	mov r8, QWORD PTR [rdi+5312]
	mov rax, QWORD PTR [rdi+5344]
	shl rax, 52
	or r8, rax
	mov QWORD PTR [rdi+5216], r8
	mov r8, QWORD PTR [rdi+5344]
	shr r8, 12
	mov rax, QWORD PTR [rdi+5376]
	shl rax, 40
	or r8, rax
	mov QWORD PTR [rdi+5224], r8
	mov r8, QWORD PTR [rdi+5376]
	shr r8, 24
	mov rax, QWORD PTR [rdi+5408]
	shl rax, 28
	or r8, rax
	mov QWORD PTR [rdi+5232], r8
	mov r8, QWORD PTR [rdi+5408]
	shr r8, 36
	mov rax, QWORD PTR [rdi+5440]
	shl rax, 16
	or r8, rax
	mov QWORD PTR [rdi+5240], r8
	mov r8, QWORD PTR [rdi+5440]
	shr r8, 48
	mov rax, QWORD PTR [rdi+5472]
	shl rax, 4
	or r8, rax
	mov rax, QWORD PTR [rdi+5504]
	shl rax, 56
	or r8, rax
	mov QWORD PTR [rdi+5248], r8
	mov r8, QWORD PTR [rdi+5504]
	shr r8, 8
	mov rax, QWORD PTR [rdi+5536]
	shl rax, 44
	or r8, rax
	mov QWORD PTR [rdi+5256], r8
	mov r8, QWORD PTR [rdi+5536]
	shr r8, 20
	mov rax, QWORD PTR [rdi+5568]
	shl rax, 32
	or r8, rax
	mov QWORD PTR [rdi+5264], r8
	mov r8, QWORD PTR [rdi+5568]
	shr r8, 32
	mov rax, QWORD PTR [rdi+5600]
	shl rax, 20
	or r8, rax
	mov QWORD PTR [rdi+5272], r8
	mov rcx, QWORD PTR [rdi+5632]
	sub rcx, r9
	mov r8, QWORD PTR [rdi+5600]
	shr r8, 44
	mov rax, rcx
	shl rax, 8
	or r8, rax
	mov QWORD PTR [rdi+5280], r8
	mov r8, rcx
	sar r8, 56
	mov QWORD PTR [rdi+5288], r8
	mov QWORD PTR [rdi+5128], r10
	mov QWORD PTR [rdi+5120], r10
	xor r8d, r8d
	mov QWORD PTR [rdi+5528], r8
	mov rdx, QWORD PTR [rdi+5288]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+1288]
	and r8, r13
	mov QWORD PTR [rdi+5456], r8
	mov r8, QWORD PTR [rdi+1296]
	and r8, r13
	mov QWORD PTR [rdi+5464], r8
	mov r8, QWORD PTR [rdi+1304]
	and r8, r13
	mov QWORD PTR [rdi+5472], r8
	mov r8, QWORD PTR [rdi+1312]
	and r8, r13
	mov QWORD PTR [rdi+5480], r8
	mov r8, QWORD PTR [rdi+1320]
	and r8, r13
	mov QWORD PTR [rdi+5488], r8
	mov r8, QWORD PTR [rdi+1328]
	and r8, r13
	mov QWORD PTR [rdi+5496], r8
	mov r8, QWORD PTR [rdi+1336]
	and r8, r13
	mov QWORD PTR [rdi+5504], r8
	mov r8, QWORD PTR [rdi+1344]
	and r8, r13
	mov QWORD PTR [rdi+5512], r8
	mov r8, QWORD PTR [rdi+1352]
	and r8, r13
	mov QWORD PTR [rdi+5520], r8
	mov r8, QWORD PTR [rdi+5216]
	add r8, QWORD PTR [rdi+5456]
	mov QWORD PTR [rdi+5216], r8
	mov r8, QWORD PTR [rdi+5224]
	adc r8, QWORD PTR [rdi+5464]
	mov QWORD PTR [rdi+5224], r8
	mov r8, QWORD PTR [rdi+5232]
	adc r8, QWORD PTR [rdi+5472]
	mov QWORD PTR [rdi+5232], r8
	mov r8, QWORD PTR [rdi+5240]
	adc r8, QWORD PTR [rdi+5480]
	mov QWORD PTR [rdi+5240], r8
	mov r8, QWORD PTR [rdi+5248]
	adc r8, QWORD PTR [rdi+5488]
	mov QWORD PTR [rdi+5248], r8
	mov r8, QWORD PTR [rdi+5256]
	adc r8, QWORD PTR [rdi+5496]
	mov QWORD PTR [rdi+5256], r8
	mov r8, QWORD PTR [rdi+5264]
	adc r8, QWORD PTR [rdi+5504]
	mov QWORD PTR [rdi+5264], r8
	mov r8, QWORD PTR [rdi+5272]
	adc r8, QWORD PTR [rdi+5512]
	mov QWORD PTR [rdi+5272], r8
	mov r8, QWORD PTR [rdi+5280]
	adc r8, QWORD PTR [rdi+5520]
	mov QWORD PTR [rdi+5280], r8
	mov r8, QWORD PTR [rdi+5288]
	adc r8, QWORD PTR [rdi+5528]
	mov QWORD PTR [rdi+5288], r8
	mov r13, -1
	mov r8, QWORD PTR [rdi+1288]
	and r8, r13
	mov QWORD PTR [rdi+5456], r8
	mov r8, QWORD PTR [rdi+1296]
	and r8, r13
	mov QWORD PTR [rdi+5464], r8
	mov r8, QWORD PTR [rdi+1304]
	and r8, r13
	mov QWORD PTR [rdi+5472], r8
	mov r8, QWORD PTR [rdi+1312]
	and r8, r13
	mov QWORD PTR [rdi+5480], r8
	mov r8, QWORD PTR [rdi+1320]
	and r8, r13
	mov QWORD PTR [rdi+5488], r8
	mov r8, QWORD PTR [rdi+1328]
	and r8, r13
	mov QWORD PTR [rdi+5496], r8
	mov r8, QWORD PTR [rdi+1336]
	and r8, r13
	mov QWORD PTR [rdi+5504], r8
	mov r8, QWORD PTR [rdi+1344]
	and r8, r13
	mov QWORD PTR [rdi+5512], r8
	mov r8, QWORD PTR [rdi+1352]
	and r8, r13
	mov QWORD PTR [rdi+5520], r8
	mov r8, QWORD PTR [rdi+5216]
	sub r8, QWORD PTR [rdi+5456]
	mov QWORD PTR [rdi+5216], r8
	mov r8, QWORD PTR [rdi+5224]
	sbb r8, QWORD PTR [rdi+5464]
	mov QWORD PTR [rdi+5224], r8
	mov r8, QWORD PTR [rdi+5232]
	sbb r8, QWORD PTR [rdi+5472]
	mov QWORD PTR [rdi+5232], r8
	mov r8, QWORD PTR [rdi+5240]
	sbb r8, QWORD PTR [rdi+5480]
	mov QWORD PTR [rdi+5240], r8
	mov r8, QWORD PTR [rdi+5248]
	sbb r8, QWORD PTR [rdi+5488]
	mov QWORD PTR [rdi+5248], r8
	mov r8, QWORD PTR [rdi+5256]
	sbb r8, QWORD PTR [rdi+5496]
	mov QWORD PTR [rdi+5256], r8
	mov r8, QWORD PTR [rdi+5264]
	sbb r8, QWORD PTR [rdi+5504]
	mov QWORD PTR [rdi+5264], r8
	mov r8, QWORD PTR [rdi+5272]
	sbb r8, QWORD PTR [rdi+5512]
	mov QWORD PTR [rdi+5272], r8
	mov r8, QWORD PTR [rdi+5280]
	sbb r8, QWORD PTR [rdi+5520]
	mov QWORD PTR [rdi+5280], r8
	mov r8, QWORD PTR [rdi+5288]
	sbb r8, QWORD PTR [rdi+5528]
	mov QWORD PTR [rdi+5288], r8
	mov rdx, QWORD PTR [rdi+5288]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+1288]
	and r8, r13
	mov QWORD PTR [rdi+5456], r8
	mov r8, QWORD PTR [rdi+1296]
	and r8, r13
	mov QWORD PTR [rdi+5464], r8
	mov r8, QWORD PTR [rdi+1304]
	and r8, r13
	mov QWORD PTR [rdi+5472], r8
	mov r8, QWORD PTR [rdi+1312]
	and r8, r13
	mov QWORD PTR [rdi+5480], r8
	mov r8, QWORD PTR [rdi+1320]
	and r8, r13
	mov QWORD PTR [rdi+5488], r8
	mov r8, QWORD PTR [rdi+1328]
	and r8, r13
	mov QWORD PTR [rdi+5496], r8
	mov r8, QWORD PTR [rdi+1336]
	and r8, r13
	mov QWORD PTR [rdi+5504], r8
	mov r8, QWORD PTR [rdi+1344]
	and r8, r13
	mov QWORD PTR [rdi+5512], r8
	mov r8, QWORD PTR [rdi+1352]
	and r8, r13
	mov QWORD PTR [rdi+5520], r8
	mov r8, QWORD PTR [rdi+5216]
	add r8, QWORD PTR [rdi+5456]
	mov QWORD PTR [rdi+5216], r8
	mov r8, QWORD PTR [rdi+5224]
	adc r8, QWORD PTR [rdi+5464]
	mov QWORD PTR [rdi+5224], r8
	mov r8, QWORD PTR [rdi+5232]
	adc r8, QWORD PTR [rdi+5472]
	mov QWORD PTR [rdi+5232], r8
	mov r8, QWORD PTR [rdi+5240]
	adc r8, QWORD PTR [rdi+5480]
	mov QWORD PTR [rdi+5240], r8
	mov r8, QWORD PTR [rdi+5248]
	adc r8, QWORD PTR [rdi+5488]
	mov QWORD PTR [rdi+5248], r8
	mov r8, QWORD PTR [rdi+5256]
	adc r8, QWORD PTR [rdi+5496]
	mov QWORD PTR [rdi+5256], r8
	mov r8, QWORD PTR [rdi+5264]
	adc r8, QWORD PTR [rdi+5504]
	mov QWORD PTR [rdi+5264], r8
	mov r8, QWORD PTR [rdi+5272]
	adc r8, QWORD PTR [rdi+5512]
	mov QWORD PTR [rdi+5272], r8
	mov r8, QWORD PTR [rdi+5280]
	adc r8, QWORD PTR [rdi+5520]
	mov QWORD PTR [rdi+5280], r8
	mov r8, QWORD PTR [rdi+5288]
	adc r8, QWORD PTR [rdi+5528]
	mov QWORD PTR [rdi+5288], r8
	mov rdx, QWORD PTR [rdi+5128]
	mov rcx, rdx
	shr rcx, 63
	xor eax, eax
	sub rax, rcx
	mov rcx, rax
	mov r8, QWORD PTR [rdi+1288]
	sub r8, QWORD PTR [rdi+5216]
	mov QWORD PTR [rdi+2152], r8
	mov r8, QWORD PTR [rdi+1296]
	sbb r8, QWORD PTR [rdi+5224]
	mov QWORD PTR [rdi+2160], r8
	mov r8, QWORD PTR [rdi+1304]
	sbb r8, QWORD PTR [rdi+5232]
	mov QWORD PTR [rdi+2168], r8
	mov r8, QWORD PTR [rdi+1312]
	sbb r8, QWORD PTR [rdi+5240]
	mov QWORD PTR [rdi+2176], r8
	mov r8, QWORD PTR [rdi+1320]
	sbb r8, QWORD PTR [rdi+5248]
	mov QWORD PTR [rdi+2184], r8
	mov r8, QWORD PTR [rdi+1328]
	sbb r8, QWORD PTR [rdi+5256]
	mov QWORD PTR [rdi+2192], r8
	mov r8, QWORD PTR [rdi+1336]
	sbb r8, QWORD PTR [rdi+5264]
	mov QWORD PTR [rdi+2200], r8
	mov r8, QWORD PTR [rdi+1344]
	sbb r8, QWORD PTR [rdi+5272]
	mov QWORD PTR [rdi+2208], r8
	mov r8, QWORD PTR [rdi+1352]
	sbb r8, QWORD PTR [rdi+5280]
	mov QWORD PTR [rdi+2216], r8
	mov rax, rcx
	mov rdx, QWORD PTR [rdi+2152]
	mov r8, QWORD PTR [rdi+5216]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2152], rdx
	mov rdx, QWORD PTR [rdi+2160]
	mov r8, QWORD PTR [rdi+5224]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2160], rdx
	mov rdx, QWORD PTR [rdi+2168]
	mov r8, QWORD PTR [rdi+5232]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2168], rdx
	mov rdx, QWORD PTR [rdi+2176]
	mov r8, QWORD PTR [rdi+5240]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2176], rdx
	mov rdx, QWORD PTR [rdi+2184]
	mov r8, QWORD PTR [rdi+5248]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2184], rdx
	mov rdx, QWORD PTR [rdi+2192]
	mov r8, QWORD PTR [rdi+5256]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2192], rdx
	mov rdx, QWORD PTR [rdi+2200]
	mov r8, QWORD PTR [rdi+5264]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2200], rdx
	mov rdx, QWORD PTR [rdi+2208]
	mov r8, QWORD PTR [rdi+5272]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2208], rdx
	mov rdx, QWORD PTR [rdi+2216]
	mov r8, QWORD PTR [rdi+5280]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2216], rdx
	movq rbx, xmm0
	movq r12, xmm2
	movq r13, xmm3
	movq r14, xmm4
	movq r15, xmm5
	ret
	.p2align 6
