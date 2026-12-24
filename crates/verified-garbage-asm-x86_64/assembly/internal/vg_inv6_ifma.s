// The functions of `src/internal/vg_inv6_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv6_ifma:
	movq xmm0, rbx
	movq xmm2, r12
	movq xmm3, r13
	movq xmm4, r14
	movq xmm5, r15
	movabs rax, 2251799813685248
	mov QWORD PTR [rdi+3816], rax
	movabs rax, 4503599627370495
	mov QWORD PTR [rdi+3824], rax
	vpbroadcastq ymm11, QWORD PTR [rdi+3824]
	movabs rcx, 4503599627370495
	movabs r8, 2251799813685248
	mov rax, QWORD PTR [rdi+880]
	and rax, rcx
	mov QWORD PTR [rdi+3400], rax
	mov rax, QWORD PTR [rdi+928]
	and rax, rcx
	mov QWORD PTR [rdi+3408], rax
	mov rax, QWORD PTR [rdi+1504]
	and rax, rcx
	mov QWORD PTR [rdi+3424], rax
	xor eax, eax
	mov QWORD PTR [rdi+3416], rax
	mov rax, QWORD PTR [rdi+888]
	mov rdx, QWORD PTR [rdi+880]
	shld rax, rdx, 12
	and rax, rcx
	mov QWORD PTR [rdi+3432], rax
	mov rax, QWORD PTR [rdi+936]
	mov rdx, QWORD PTR [rdi+928]
	shld rax, rdx, 12
	and rax, rcx
	mov QWORD PTR [rdi+3440], rax
	mov rax, QWORD PTR [rdi+1512]
	mov rdx, QWORD PTR [rdi+1504]
	shld rax, rdx, 12
	and rax, rcx
	mov QWORD PTR [rdi+3456], rax
	xor eax, eax
	mov QWORD PTR [rdi+3448], rax
	mov rax, QWORD PTR [rdi+896]
	mov rdx, QWORD PTR [rdi+888]
	shld rax, rdx, 24
	and rax, rcx
	mov QWORD PTR [rdi+3464], rax
	mov rax, QWORD PTR [rdi+944]
	mov rdx, QWORD PTR [rdi+936]
	shld rax, rdx, 24
	and rax, rcx
	mov QWORD PTR [rdi+3472], rax
	mov rax, QWORD PTR [rdi+1520]
	mov rdx, QWORD PTR [rdi+1512]
	shld rax, rdx, 24
	and rax, rcx
	mov QWORD PTR [rdi+3488], rax
	xor eax, eax
	mov QWORD PTR [rdi+3480], rax
	mov rax, QWORD PTR [rdi+904]
	mov rdx, QWORD PTR [rdi+896]
	shld rax, rdx, 36
	and rax, rcx
	mov QWORD PTR [rdi+3496], rax
	mov rax, QWORD PTR [rdi+952]
	mov rdx, QWORD PTR [rdi+944]
	shld rax, rdx, 36
	and rax, rcx
	mov QWORD PTR [rdi+3504], rax
	mov rax, QWORD PTR [rdi+1528]
	mov rdx, QWORD PTR [rdi+1520]
	shld rax, rdx, 36
	and rax, rcx
	mov QWORD PTR [rdi+3520], rax
	xor eax, eax
	mov QWORD PTR [rdi+3512], rax
	mov rax, QWORD PTR [rdi+912]
	mov rdx, QWORD PTR [rdi+904]
	shld rax, rdx, 48
	and rax, rcx
	mov QWORD PTR [rdi+3528], rax
	mov rax, QWORD PTR [rdi+960]
	mov rdx, QWORD PTR [rdi+952]
	shld rax, rdx, 48
	and rax, rcx
	mov QWORD PTR [rdi+3536], rax
	mov rax, QWORD PTR [rdi+1536]
	mov rdx, QWORD PTR [rdi+1528]
	shld rax, rdx, 48
	and rax, rcx
	mov QWORD PTR [rdi+3552], rax
	xor eax, eax
	mov QWORD PTR [rdi+3544], rax
	mov rax, QWORD PTR [rdi+912]
	shr rax, 4
	and rax, rcx
	mov QWORD PTR [rdi+3560], rax
	mov rax, QWORD PTR [rdi+960]
	shr rax, 4
	and rax, rcx
	mov QWORD PTR [rdi+3568], rax
	mov rax, QWORD PTR [rdi+1536]
	shr rax, 4
	and rax, rcx
	mov QWORD PTR [rdi+3584], rax
	xor eax, eax
	mov QWORD PTR [rdi+3576], rax
	mov rax, QWORD PTR [rdi+920]
	mov rdx, QWORD PTR [rdi+912]
	shld rax, rdx, 8
	and rax, rcx
	mov QWORD PTR [rdi+3592], rax
	mov rax, QWORD PTR [rdi+968]
	mov rdx, QWORD PTR [rdi+960]
	shld rax, rdx, 8
	and rax, rcx
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+1544]
	mov rdx, QWORD PTR [rdi+1536]
	shld rax, rdx, 8
	and rax, rcx
	mov QWORD PTR [rdi+3616], rax
	xor eax, eax
	mov QWORD PTR [rdi+3608], rax
	mov rax, QWORD PTR [rdi+920]
	shr rax, 44
	add rax, r8
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+968]
	shr rax, 44
	add rax, r8
	mov QWORD PTR [rdi+3632], rax
	mov rax, QWORD PTR [rdi+1544]
	shr rax, 44
	add rax, r8
	mov QWORD PTR [rdi+3648], rax
	mov QWORD PTR [rdi+3640], r8
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3400]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3432]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3464]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3496]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3528]
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3560]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3592]
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3624]
	vmovdqu64 YMMWORD PTR [rdi+3688], ymm16
	vmovdqu64 YMMWORD PTR [rdi+3720], ymm17
	vmovdqu64 YMMWORD PTR [rdi+3752], ymm18
	mov rax, QWORD PTR [rdi+3400]
	mov QWORD PTR [rdi+3416], rax
	mov QWORD PTR [rdi+3424], rax
	xor eax, eax
	mov QWORD PTR [rdi+3400], rax
	mov QWORD PTR [rdi+3408], rax
	mov rax, QWORD PTR [rdi+3432]
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3456], rax
	xor eax, eax
	mov QWORD PTR [rdi+3432], rax
	mov QWORD PTR [rdi+3440], rax
	mov rax, QWORD PTR [rdi+3464]
	mov QWORD PTR [rdi+3480], rax
	mov QWORD PTR [rdi+3488], rax
	xor eax, eax
	mov QWORD PTR [rdi+3464], rax
	mov QWORD PTR [rdi+3472], rax
	mov rax, QWORD PTR [rdi+3496]
	mov QWORD PTR [rdi+3512], rax
	mov QWORD PTR [rdi+3520], rax
	xor eax, eax
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov rax, QWORD PTR [rdi+3528]
	mov QWORD PTR [rdi+3544], rax
	mov QWORD PTR [rdi+3552], rax
	xor eax, eax
	mov QWORD PTR [rdi+3528], rax
	mov QWORD PTR [rdi+3536], rax
	mov rax, QWORD PTR [rdi+3560]
	mov QWORD PTR [rdi+3576], rax
	mov QWORD PTR [rdi+3584], rax
	xor eax, eax
	mov QWORD PTR [rdi+3560], rax
	mov QWORD PTR [rdi+3568], rax
	mov rax, QWORD PTR [rdi+3592]
	mov QWORD PTR [rdi+3608], rax
	mov QWORD PTR [rdi+3616], rax
	xor eax, eax
	mov QWORD PTR [rdi+3592], rax
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+3624]
	sub rax, r8
	mov QWORD PTR [rdi+3640], rax
	mov QWORD PTR [rdi+3648], rax
	xor eax, eax
	mov QWORD PTR [rdi+3624], rax
	mov QWORD PTR [rdi+3632], rax
	mov rax, QWORD PTR [rdi+4048]
	mov QWORD PTR [rdi+3672], rax
	mov QWORD PTR [rdi+3680], rax
	xor eax, eax
	mov QWORD PTR [rdi+3656], rax
	mov QWORD PTR [rdi+3664], rax
	movabs r9, 2251799813685248
	mov r12, r9
	xor r10d, r10d
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+3688]
	mov rax, QWORD PTR [rdi+3720]
	mov rdx, rax
	shl rax, 52
	or rcx, rax
	mov QWORD PTR [rdi+3784], rcx
	shr rdx, 12
	mov rax, QWORD PTR [rdi+3752]
	shl rax, 40
	or rdx, rax
	mov QWORD PTR [rdi+3792], rdx
	mov rcx, QWORD PTR [rdi+3696]
	mov rax, QWORD PTR [rdi+3728]
	mov rdx, rax
	shl rax, 52
	or rcx, rax
	mov QWORD PTR [rdi+3800], rcx
	shr rdx, 12
	mov rax, QWORD PTR [rdi+3760]
	shl rax, 40
	or rdx, rax
	mov QWORD PTR [rdi+3808], rdx
	mov rcx, QWORD PTR [rdi+3784]
	mov rax, r9
	mul rcx
	mov rsi, rax
	mov r8, rdx
	mov rax, QWORD PTR [rdi+3792]
	imul rax, r9
	add r8, rax
	mov rax, r9
	sar rax, 63
	and rax, rcx
	sub r8, rax
	mov rcx, QWORD PTR [rdi+3800]
	mov rax, r10
	mul rcx
	add rsi, rax
	adc r8, rdx
	mov rax, QWORD PTR [rdi+3808]
	imul rax, r10
	add r8, rax
	mov rax, r10
	sar rax, 63
	and rax, rcx
	sub r8, rax
	shld r8, rsi, 13
	neg r8
	mov r14, r8
	mov rcx, QWORD PTR [rdi+3784]
	mov rax, r11
	mul rcx
	mov rsi, rax
	mov r8, rdx
	mov rax, QWORD PTR [rdi+3792]
	imul rax, r11
	add r8, rax
	mov rax, r11
	sar rax, 63
	and rax, rcx
	sub r8, rax
	mov rcx, QWORD PTR [rdi+3800]
	mov rax, r12
	mul rcx
	add rsi, rax
	adc r8, rdx
	mov rax, QWORD PTR [rdi+3808]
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
	vmovq xmm6, r9
	vmovq xmm7, r12
	vpermq ymm8, ymm7, 81
	vporq ymm8, ymm8, ymm6
	vpermq ymm6, ymm6, 68
	vpermq ymm7, ymm7, 17
	vporq ymm6, ymm6, ymm7
	vpaddq ymm24, ymm6, ymm8
	vmovq xmm6, r10
	vmovq xmm7, r11
	vpermq ymm8, ymm7, 81
	vporq ymm8, ymm8, ymm6
	vpermq ymm6, ymm6, 68
	vpermq ymm7, ymm7, 17
	vporq ymm6, ymm6, ymm7
	vpaddq ymm25, ymm6, ymm8
	vpsraq ymm26, ymm24, 63
	vpsraq ymm27, ymm25, 63
	vpaddq ymm8, ymm24, ymm25
	vpsraq ymm9, ymm8, 1
	vpbroadcastq ymm6, QWORD PTR [rdi+3816]
	vpsubq ymm9, ymm9, ymm6
	vpsllq ymm13, ymm8, 63
	vpsrlq ymm13, ymm13, 12
	mov ebx, 1
	mov eax, 17
	mov QWORD PTR [rdi+3832], rax
20:
	xor rbx, -1
	vpermq ymm29, ymm16, 177
	mov r8, r14
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, r15
	and r13, 32767
	movabs rax, 140737488355328
	vmovdqa64 ymm8, ymm11
	add r13, rax
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm8, ymm24, ymm16
	mov rsi, r13
	shl rsi, 63
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpmadd52luq ymm8, ymm25, ymm29
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpsrlq ymm31, ymm8, 52
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 62
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vmovdqu64 ymm28, YMMWORD PTR [rdi+3656]
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpmadd52luq ymm28, ymm8, YMMWORD PTR [rdi+3656]
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 61
	cmove rax, r13
	add rsi, rbx
	vpandq ymm6, ymm16, ymm26
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpandq ymm8, ymm29, ymm27
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 60
	vpaddq ymm6, ymm6, ymm8
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	vpxorq ymm30, ymm30, ymm30
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpxorq ymm12, ymm12, ymm12
	shl rsi, 59
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpmadd52huq ymm30, ymm24, ymm16
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpmadd52huq ymm12, ymm25, ymm29
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 58
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3400]
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	vpermq ymm7, ymm17, 177
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 57
	cmove rax, r13
	add rsi, rbx
	vpmadd52luq ymm12, ymm24, ymm17
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpmadd52luq ymm30, ymm25, ymm7
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 56
	cmove r13, rax
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3432]
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpaddq ymm30, ymm30, ymm12
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpsubq ymm30, ymm30, ymm6
	shl rsi, 55
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm30, ymm30, ymm31
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpsraq ymm31, ymm30, 52
	mov rsi, rax
	shl rsi, 54
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpandq ymm16, ymm30, ymm11
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpandq ymm6, ymm17, ymm26
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 53
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpandq ymm8, ymm7, ymm27
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpaddq ymm6, ymm6, ymm8
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 52
	cmove r13, rax
	vpxorq ymm30, ymm30, ymm30
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpxorq ymm12, ymm12, ymm12
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 51
	vpmadd52huq ymm30, ymm24, ymm17
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpmadd52huq ymm12, ymm25, ymm7
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3432]
	shl rsi, 50
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	vpermq ymm29, ymm18, 177
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpmadd52luq ymm12, ymm24, ymm18
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 49
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpmadd52luq ymm30, ymm25, ymm29
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3464]
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	vpaddq ymm30, ymm30, ymm12
	sub r8, 16384
	mov rsi, r13
	shr rsi, 47
	sub rsi, 16384
	shl r13, 17
	shr r13, 48
	vpsubq ymm30, ymm30, ymm6
	sub r13, 16384
	mov rax, r14
	imul rax, r8
	mov rdx, r15
	imul rdx, rcx
	add rax, rdx
	shr rax, 15
	vpaddq ymm30, ymm30, ymm31
	imul r14, r13
	imul r15, rsi
	add r15, r14
	shr r15, 15
	mov r14, rax
	mov r9, r8
	vpsraq ymm31, ymm30, 52
	mov r10, rcx
	mov r11, r13
	mov r12, rsi
	mov r8, r14
	and r8, 32767
	movabs rax, 2147483648
	vpandq ymm17, ymm30, ymm11
	add r8, rax
	mov r13, r15
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpandq ymm6, ymm18, ymm26
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 63
	cmove rax, r13
	vpandq ymm8, ymm29, ymm27
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpaddq ymm6, ymm6, ymm8
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 62
	vpxorq ymm30, ymm30, ymm30
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	vpxorq ymm12, ymm12, ymm12
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52huq ymm30, ymm24, ymm18
	mov rsi, r13
	shl rsi, 61
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpmadd52huq ymm12, ymm25, ymm29
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3464]
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 60
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpermq ymm7, ymm19, 177
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpmadd52luq ymm12, ymm24, ymm19
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 59
	cmove rax, r13
	add rsi, rbx
	vpmadd52luq ymm30, ymm25, ymm7
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3496]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 58
	vpaddq ymm30, ymm30, ymm12
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	vpsubq ymm30, ymm30, ymm6
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpaddq ymm30, ymm30, ymm31
	shl rsi, 57
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpsraq ymm31, ymm30, 52
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpandq ymm18, ymm30, ymm11
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 56
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpandq ymm6, ymm19, ymm26
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	vpandq ymm8, ymm7, ymm27
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 55
	cmove rax, r13
	add rsi, rbx
	vpaddq ymm6, ymm6, ymm8
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpxorq ymm30, ymm30, ymm30
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 54
	cmove r13, rax
	vpxorq ymm12, ymm12, ymm12
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpmadd52huq ymm30, ymm24, ymm19
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpmadd52huq ymm12, ymm25, ymm7
	shl rsi, 53
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3496]
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpermq ymm29, ymm20, 177
	mov rsi, rax
	shl rsi, 52
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpmadd52luq ymm12, ymm24, ymm20
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpmadd52luq ymm30, ymm25, ymm29
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 51
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3528]
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpaddq ymm30, ymm30, ymm12
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 50
	cmove r13, rax
	vpsubq ymm30, ymm30, ymm6
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpaddq ymm30, ymm30, ymm31
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 49
	vpsraq ymm31, ymm30, 52
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpandq ymm19, ymm30, ymm11
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	vpandq ymm6, ymm20, ymm26
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rsi, r13
	shr rsi, 47
	vpandq ymm8, ymm29, ymm27
	sub rsi, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, r14
	imul rax, r8
	vpaddq ymm6, ymm6, ymm8
	mov rdx, r15
	imul rdx, rcx
	add rax, rdx
	shr rax, 15
	imul r14, r13
	imul r15, rsi
	add r15, r14
	vpxorq ymm30, ymm30, ymm30
	shr r15, 15
	mov r14, rax
	mov rax, r13
	imul rax, r9
	imul r9, r8
	mov rdx, rcx
	vpxorq ymm12, ymm12, ymm12
	imul rdx, r11
	add r9, rdx
	imul r11, rsi
	add r11, rax
	mov rax, r13
	imul rax, r10
	vpmadd52huq ymm30, ymm24, ymm20
	imul r10, r8
	mov rdx, rcx
	imul rdx, r12
	add r10, rdx
	imul r12, rsi
	add r12, rax
	vpmadd52huq ymm12, ymm25, ymm29
	mov r8, r14
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, r15
	and r13, 32767
	movabs rax, 140737488355328
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3528]
	add r13, rax
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpermq ymm7, ymm21, 177
	mov rsi, r13
	shl rsi, 63
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpmadd52luq ymm12, ymm24, ymm21
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpmadd52luq ymm30, ymm25, ymm7
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 62
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3560]
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpaddq ymm30, ymm30, ymm12
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 61
	cmove rax, r13
	add rsi, rbx
	vpsubq ymm30, ymm30, ymm6
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpaddq ymm30, ymm30, ymm31
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 60
	vpsraq ymm31, ymm30, 52
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	vpandq ymm20, ymm30, ymm11
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpandq ymm6, ymm21, ymm26
	shl rsi, 59
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpandq ymm8, ymm7, ymm27
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpaddq ymm6, ymm6, ymm8
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 58
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpxorq ymm30, ymm30, ymm30
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	vpxorq ymm12, ymm12, ymm12
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 57
	cmove rax, r13
	add rsi, rbx
	vpmadd52huq ymm30, ymm24, ymm21
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpmadd52huq ymm12, ymm25, ymm7
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 56
	cmove r13, rax
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3560]
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpermq ymm29, ymm22, 177
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpmadd52luq ymm12, ymm24, ymm22
	shl rsi, 55
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpmadd52luq ymm30, ymm25, ymm29
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3592]
	mov rsi, rax
	shl rsi, 54
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpaddq ymm30, ymm30, ymm12
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpsubq ymm30, ymm30, ymm6
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 53
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	vpaddq ymm30, ymm30, ymm31
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpsraq ymm31, ymm30, 52
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 52
	cmove r13, rax
	vpandq ymm21, ymm30, ymm11
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	vpandq ymm6, ymm22, ymm26
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 51
	vpandq ymm8, ymm29, ymm27
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm6, ymm6, ymm8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	vpxorq ymm30, ymm30, ymm30
	shl rsi, 50
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	vpxorq ymm12, ymm12, ymm12
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	vpmadd52huq ymm30, ymm24, ymm22
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 49
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	vpmadd52huq ymm12, ymm25, ymm29
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3592]
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	vpermq ymm7, ymm23, 177
	sub r8, 16384
	mov rsi, r13
	shr rsi, 47
	sub rsi, 16384
	shl r13, 17
	shr r13, 48
	vpmadd52luq ymm12, ymm24, ymm23
	sub r13, 16384
	mov rax, r14
	imul rax, r8
	mov rdx, r15
	imul rdx, rcx
	add rax, rdx
	shr rax, 15
	vpmadd52luq ymm30, ymm25, ymm7
	imul r14, r13
	imul r15, rsi
	add r15, r14
	shr r15, 15
	mov r14, rax
	mov rax, r13
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3624]
	imul rax, r9
	imul r9, r8
	mov rdx, rcx
	imul rdx, r11
	add r9, rdx
	imul r11, rsi
	vpaddq ymm30, ymm30, ymm12
	add r11, rax
	mov rax, r13
	imul rax, r10
	imul r10, r8
	mov rdx, rcx
	imul rdx, r12
	add r10, rdx
	vpsubq ymm30, ymm30, ymm6
	imul r12, rsi
	add r12, rax
	mov r8, r14
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	vpsubq ymm30, ymm30, ymm13
	mov r13, r15
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpaddq ymm30, ymm30, ymm31
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 63
	cmove rax, r13
	vpsraq ymm31, ymm30, 52
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpandq ymm22, ymm30, ymm11
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 62
	vpandq ymm6, ymm23, ymm26
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	vpandq ymm8, ymm7, ymm27
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	vpaddq ymm6, ymm6, ymm8
	shl rsi, 61
	cmove rax, r13
	add rsi, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpxorq ymm30, ymm30, ymm30
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	vpxorq ymm12, ymm12, ymm12
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 60
	cmove r13, rax
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	vpmadd52huq ymm30, ymm24, ymm23
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	sub rdx, r8
	vpmadd52huq ymm12, ymm25, ymm7
	mov rcx, -2
	sub rcx, rbx
	mov rsi, r13
	shl rsi, 59
	cmove rax, r13
	add rsi, rbx
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3624]
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	vpaddq ymm30, ymm30, ymm12
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rsi, rax
	shl rsi, 58
	cmove r13, rax
	vpsubq ymm30, ymm30, ymm6
	add rsi, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	vpsubq ymm30, ymm30, ymm9
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	vpaddq ymm23, ymm30, ymm31
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rsi, r13
	shr rsi, 47
	sub rsi, 16384
	shl r13, 17
	vmovdqu64 YMMWORD PTR [rdi+3688], ymm16
	shr r13, 48
	sub r13, 16384
	mov rax, r13
	imul rax, r9
	imul r9, r8
	mov rdx, rcx
	vmovdqu64 YMMWORD PTR [rdi+3720], ymm17
	imul rdx, r11
	add r9, rdx
	imul r11, rsi
	add r11, rax
	mov rax, r13
	imul rax, r10
	vmovdqu64 YMMWORD PTR [rdi+3752], ymm18
	imul r10, r8
	mov rdx, rcx
	imul rdx, r12
	add r10, rdx
	imul r12, rsi
	add r12, rax
	xor rbx, -1
	mov rcx, QWORD PTR [rdi+3688]
	mov rax, QWORD PTR [rdi+3720]
	mov rdx, rax
	shl rax, 52
	or rcx, rax
	mov QWORD PTR [rdi+3784], rcx
	shr rdx, 12
	mov rax, QWORD PTR [rdi+3752]
	shl rax, 40
	or rdx, rax
	mov QWORD PTR [rdi+3792], rdx
	mov rcx, QWORD PTR [rdi+3696]
	mov rax, QWORD PTR [rdi+3728]
	mov rdx, rax
	shl rax, 52
	or rcx, rax
	mov QWORD PTR [rdi+3800], rcx
	shr rdx, 12
	mov rax, QWORD PTR [rdi+3760]
	shl rax, 40
	or rdx, rax
	mov QWORD PTR [rdi+3808], rdx
	mov rcx, QWORD PTR [rdi+3784]
	mov rax, r9
	mul rcx
	mov rsi, rax
	mov r8, rdx
	mov rax, QWORD PTR [rdi+3792]
	imul rax, r9
	add r8, rax
	mov rax, r9
	sar rax, 63
	and rax, rcx
	sub r8, rax
	mov rcx, QWORD PTR [rdi+3800]
	mov rax, r10
	mul rcx
	add rsi, rax
	adc r8, rdx
	mov rax, QWORD PTR [rdi+3808]
	imul rax, r10
	add r8, rax
	mov rax, r10
	sar rax, 63
	and rax, rcx
	sub r8, rax
	shld r8, rsi, 13
	neg r8
	mov r14, r8
	mov rcx, QWORD PTR [rdi+3784]
	mov rax, r11
	mul rcx
	mov rsi, rax
	mov r8, rdx
	mov rax, QWORD PTR [rdi+3792]
	imul rax, r11
	add r8, rax
	mov rax, r11
	sar rax, 63
	and rax, rcx
	sub r8, rax
	mov rcx, QWORD PTR [rdi+3800]
	mov rax, r12
	mul rcx
	add rsi, rax
	adc r8, rdx
	mov rax, QWORD PTR [rdi+3808]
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
	vmovq xmm6, r9
	vmovq xmm7, r12
	vpermq ymm8, ymm7, 81
	vporq ymm8, ymm8, ymm6
	vpermq ymm6, ymm6, 68
	vpermq ymm7, ymm7, 17
	vporq ymm6, ymm6, ymm7
	vpaddq ymm24, ymm6, ymm8
	vmovq xmm6, r10
	vmovq xmm7, r11
	vpermq ymm8, ymm7, 81
	vporq ymm8, ymm8, ymm6
	vpermq ymm6, ymm6, 68
	vpermq ymm7, ymm7, 17
	vporq ymm6, ymm6, ymm7
	vpaddq ymm25, ymm6, ymm8
	vpsraq ymm26, ymm24, 63
	vpsraq ymm27, ymm25, 63
	vpaddq ymm8, ymm24, ymm25
	vpsraq ymm9, ymm8, 1
	vpbroadcastq ymm6, QWORD PTR [rdi+3816]
	vpsubq ymm9, ymm9, ymm6
	vpsllq ymm13, ymm8, 63
	vpsrlq ymm13, ymm13, 12
	mov rax, QWORD PTR [rdi+3832]
	sub rax, 1
	mov QWORD PTR [rdi+3832], rax
	jne 20b
	xor rbx, -1
	vpermq ymm29, ymm16, 177
	mov r8, r14
	and r8, 32767
	movabs rax, 2147483648
	vmovdqa64 ymm8, ymm11
	add r8, rax
	mov r13, r15
	vpmadd52luq ymm8, ymm24, ymm16
	and r13, 32767
	movabs rax, 140737488355328
	vpmadd52luq ymm8, ymm25, ymm29
	add r13, rax
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpsrlq ymm31, ymm8, 52
	sub rdx, r8
	mov rcx, -2
	vmovdqu64 ymm28, YMMWORD PTR [rdi+3656]
	sub rcx, rbx
	mov rsi, r13
	vpmadd52luq ymm28, ymm8, YMMWORD PTR [rdi+3656]
	shl rsi, 63
	cmove rax, r13
	add rsi, rbx
	vpandq ymm6, ymm16, ymm26
	cmovb rax, rdx
	cmovb r8, r13
	vpandq ymm8, ymm29, ymm27
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm6, ymm6, ymm8
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpxorq ymm30, ymm30, ymm30
	sub rdx, r8
	mov rcx, -2
	vpxorq ymm12, ymm12, ymm12
	sub rcx, rbx
	mov rsi, rax
	vpmadd52huq ymm30, ymm24, ymm16
	shl rsi, 62
	cmove r13, rax
	add rsi, rbx
	vpmadd52huq ymm12, ymm25, ymm29
	cmovb r13, rdx
	cmovb r8, rax
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3400]
	cmovb rbx, rcx
	add r8, r8
	vpermq ymm7, ymm17, 177
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpmadd52luq ymm12, ymm24, ymm17
	sub rdx, r8
	mov rcx, -2
	vpmadd52luq ymm30, ymm25, ymm7
	sub rcx, rbx
	mov rsi, r13
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3432]
	shl rsi, 61
	cmove rax, r13
	add rsi, rbx
	vpaddq ymm30, ymm30, ymm12
	cmovb rax, rdx
	cmovb r8, r13
	vpsubq ymm30, ymm30, ymm6
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm30, ymm30, ymm31
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpsraq ymm31, ymm30, 52
	sub rdx, r8
	mov rcx, -2
	vpandq ymm16, ymm30, ymm11
	sub rcx, rbx
	mov rsi, rax
	vpandq ymm6, ymm17, ymm26
	shl rsi, 60
	cmove r13, rax
	add rsi, rbx
	vpandq ymm8, ymm7, ymm27
	cmovb r13, rdx
	cmovb r8, rax
	vpaddq ymm6, ymm6, ymm8
	cmovb rbx, rcx
	add r8, r8
	vpxorq ymm30, ymm30, ymm30
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpxorq ymm12, ymm12, ymm12
	sub rdx, r8
	mov rcx, -2
	vpmadd52huq ymm30, ymm24, ymm17
	sub rcx, rbx
	mov rsi, r13
	vpmadd52huq ymm12, ymm25, ymm7
	shl rsi, 59
	cmove rax, r13
	add rsi, rbx
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3432]
	cmovb rax, rdx
	cmovb r8, r13
	vpermq ymm29, ymm18, 177
	cmovb rbx, rcx
	add r8, r8
	vpmadd52luq ymm12, ymm24, ymm18
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpmadd52luq ymm30, ymm25, ymm29
	sub rdx, r8
	mov rcx, -2
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3464]
	sub rcx, rbx
	mov rsi, rax
	vpaddq ymm30, ymm30, ymm12
	shl rsi, 58
	cmove r13, rax
	add rsi, rbx
	vpsubq ymm30, ymm30, ymm6
	cmovb r13, rdx
	cmovb r8, rax
	vpaddq ymm30, ymm30, ymm31
	cmovb rbx, rcx
	add r8, r8
	vpsraq ymm31, ymm30, 52
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpandq ymm17, ymm30, ymm11
	sub rdx, r8
	mov rcx, -2
	vpandq ymm6, ymm18, ymm26
	sub rcx, rbx
	mov rsi, r13
	vpandq ymm8, ymm29, ymm27
	shl rsi, 57
	cmove rax, r13
	add rsi, rbx
	vpaddq ymm6, ymm6, ymm8
	cmovb rax, rdx
	cmovb r8, r13
	vpxorq ymm30, ymm30, ymm30
	cmovb rbx, rcx
	add r8, r8
	vpxorq ymm12, ymm12, ymm12
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpmadd52huq ymm30, ymm24, ymm18
	sub rdx, r8
	mov rcx, -2
	vpmadd52huq ymm12, ymm25, ymm29
	sub rcx, rbx
	mov rsi, rax
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3464]
	shl rsi, 56
	cmove r13, rax
	add rsi, rbx
	vpermq ymm7, ymm19, 177
	cmovb r13, rdx
	cmovb r8, rax
	vpmadd52luq ymm12, ymm24, ymm19
	cmovb rbx, rcx
	add r8, r8
	vpmadd52luq ymm30, ymm25, ymm7
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3496]
	sub rdx, r8
	mov rcx, -2
	vpaddq ymm30, ymm30, ymm12
	sub rcx, rbx
	mov rsi, r13
	vpsubq ymm30, ymm30, ymm6
	shl rsi, 55
	cmove rax, r13
	add rsi, rbx
	vpaddq ymm30, ymm30, ymm31
	cmovb rax, rdx
	cmovb r8, r13
	vpsraq ymm31, ymm30, 52
	cmovb rbx, rcx
	add r8, r8
	vpandq ymm18, ymm30, ymm11
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpandq ymm6, ymm19, ymm26
	sub rdx, r8
	mov rcx, -2
	vpandq ymm8, ymm7, ymm27
	sub rcx, rbx
	mov rsi, rax
	vpaddq ymm6, ymm6, ymm8
	shl rsi, 54
	cmove r13, rax
	add rsi, rbx
	vpxorq ymm30, ymm30, ymm30
	cmovb r13, rdx
	cmovb r8, rax
	vpxorq ymm12, ymm12, ymm12
	cmovb rbx, rcx
	add r8, r8
	vpmadd52huq ymm30, ymm24, ymm19
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpmadd52huq ymm12, ymm25, ymm7
	sub rdx, r8
	mov rcx, -2
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3496]
	sub rcx, rbx
	mov rsi, r13
	vpermq ymm29, ymm20, 177
	shl rsi, 53
	cmove rax, r13
	add rsi, rbx
	vpmadd52luq ymm12, ymm24, ymm20
	cmovb rax, rdx
	cmovb r8, r13
	vpmadd52luq ymm30, ymm25, ymm29
	cmovb rbx, rcx
	add r8, r8
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3528]
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpaddq ymm30, ymm30, ymm12
	sub rdx, r8
	mov rcx, -2
	vpsubq ymm30, ymm30, ymm6
	sub rcx, rbx
	mov rsi, rax
	vpaddq ymm30, ymm30, ymm31
	shl rsi, 52
	cmove r13, rax
	add rsi, rbx
	vpsraq ymm31, ymm30, 52
	cmovb r13, rdx
	cmovb r8, rax
	vpandq ymm19, ymm30, ymm11
	cmovb rbx, rcx
	add r8, r8
	vpandq ymm6, ymm20, ymm26
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpandq ymm8, ymm29, ymm27
	sub rdx, r8
	mov rcx, -2
	vpaddq ymm6, ymm6, ymm8
	sub rcx, rbx
	mov rsi, r13
	vpxorq ymm30, ymm30, ymm30
	shl rsi, 51
	cmove rax, r13
	add rsi, rbx
	vpxorq ymm12, ymm12, ymm12
	cmovb rax, rdx
	cmovb r8, r13
	vpmadd52huq ymm30, ymm24, ymm20
	cmovb rbx, rcx
	add r8, r8
	vpmadd52huq ymm12, ymm25, ymm29
	sub rbx, 2
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3528]
	sub rdx, r8
	mov rcx, -2
	vpermq ymm7, ymm21, 177
	sub rcx, rbx
	mov rsi, rax
	vpmadd52luq ymm12, ymm24, ymm21
	shl rsi, 50
	cmove r13, rax
	add rsi, rbx
	vpmadd52luq ymm30, ymm25, ymm7
	cmovb r13, rdx
	cmovb r8, rax
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3560]
	cmovb rbx, rcx
	add r8, r8
	vpaddq ymm30, ymm30, ymm12
	sub rbx, 2
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpsubq ymm30, ymm30, ymm6
	sub rdx, r8
	mov rcx, -2
	vpaddq ymm30, ymm30, ymm31
	sub rcx, rbx
	mov rsi, r13
	vpsraq ymm31, ymm30, 52
	shl rsi, 49
	cmove rax, r13
	add rsi, rbx
	vpandq ymm20, ymm30, ymm11
	cmovb rax, rdx
	cmovb r8, r13
	vpandq ymm6, ymm21, ymm26
	cmovb rbx, rcx
	add r8, r8
	vpandq ymm8, ymm7, ymm27
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	vpaddq ymm6, ymm6, ymm8
	add r8, rcx
	add r13, rcx
	vpxorq ymm30, ymm30, ymm30
	mov rcx, r8
	shr rcx, 47
	vpxorq ymm12, ymm12, ymm12
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	vpmadd52huq ymm30, ymm24, ymm21
	sub r8, 16384
	mov rsi, r13
	vpmadd52huq ymm12, ymm25, ymm7
	shr rsi, 47
	sub rsi, 16384
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3560]
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	vpermq ymm29, ymm22, 177
	mov rax, r14
	imul rax, r8
	vpmadd52luq ymm12, ymm24, ymm22
	mov rdx, r15
	imul rdx, rcx
	vpmadd52luq ymm30, ymm25, ymm29
	add rax, rdx
	shr rax, 15
	imul r14, r13
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3592]
	imul r15, rsi
	add r15, r14
	vpaddq ymm30, ymm30, ymm12
	shr r15, 15
	mov r14, rax
	vpsubq ymm30, ymm30, ymm6
	mov r9, r8
	mov r10, rcx
	mov r11, r13
	vpaddq ymm30, ymm30, ymm31
	mov r12, rsi
	mov r8, r14
	vpsraq ymm31, ymm30, 52
	and r8, 32767
	movabs rax, 2147483648
	vpandq ymm21, ymm30, ymm11
	add r8, rax
	mov r13, r15
	and r13, 32767
	vpandq ymm6, ymm22, ymm26
	movabs rax, 140737488355328
	add r13, rax
	vpandq ymm8, ymm29, ymm27
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpaddq ymm6, ymm6, ymm8
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpxorq ymm30, ymm30, ymm30
	mov rsi, r13
	shl rsi, 63
	vpxorq ymm12, ymm12, ymm12
	cmove rax, r13
	add rsi, rbx
	vpmadd52huq ymm30, ymm24, ymm22
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpmadd52huq ymm12, ymm25, ymm29
	add r8, r8
	sub rbx, 2
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3592]
	lea r13, QWORD PTR [rax+r8*1]
	mov rdx, rax
	vpermq ymm7, ymm23, 177
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpmadd52luq ymm12, ymm24, ymm23
	mov rsi, rax
	shl rsi, 62
	vpmadd52luq ymm30, ymm25, ymm7
	cmove r13, rax
	add rsi, rbx
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3624]
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	vpaddq ymm30, ymm30, ymm12
	add r8, r8
	sub rbx, 2
	vpsubq ymm30, ymm30, ymm6
	lea rax, QWORD PTR [r13+r8*1]
	mov rdx, r13
	vpsubq ymm30, ymm30, ymm13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	vpaddq ymm30, ymm30, ymm31
	mov rsi, r13
	shl rsi, 61
	vpsraq ymm31, ymm30, 52
	cmove rax, r13
	add rsi, rbx
	vpandq ymm22, ymm30, ymm11
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	vpandq ymm6, ymm23, ymm26
	add r8, r8
	sub rbx, 2
	vpandq ymm8, ymm7, ymm27
	mov r13, rax
	movabs rcx, 2305878194659524608
	vpaddq ymm6, ymm6, ymm8
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	vpxorq ymm30, ymm30, ymm30
	shr rcx, 47
	sub rcx, 16384
	vpxorq ymm12, ymm12, ymm12
	shl r8, 17
	shr r8, 48
	vpmadd52huq ymm30, ymm24, ymm23
	sub r8, 16384
	mov rsi, r13
	shr rsi, 47
	vpmadd52huq ymm12, ymm25, ymm7
	sub rsi, 16384
	shl r13, 17
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3624]
	shr r13, 48
	sub r13, 16384
	vpaddq ymm30, ymm30, ymm12
	mov rax, r13
	imul rax, r9
	imul r9, r8
	vpsubq ymm30, ymm30, ymm6
	mov rdx, rcx
	imul rdx, r11
	vpsubq ymm30, ymm30, ymm9
	add r9, rdx
	imul r11, rsi
	vpaddq ymm23, ymm30, ymm31
	add r11, rax
	mov rax, r13
	imul rax, r10
	vmovdqu64 YMMWORD PTR [rdi+3688], ymm16
	imul r10, r8
	mov rdx, rcx
	vmovdqu64 YMMWORD PTR [rdi+3720], ymm17
	imul rdx, r12
	add r10, rdx
	vmovdqu64 YMMWORD PTR [rdi+3752], ymm18
	imul r12, rsi
	add r12, rax
	xor rbx, -1
	shl r9, 33
	shl r10, 33
	shl r11, 33
	shl r12, 33
	neg r9
	neg r10
	neg r11
	neg r12
	vmovq xmm6, r9
	vmovq xmm7, r12
	vpermq ymm8, ymm7, 81
	vporq ymm8, ymm8, ymm6
	vpermq ymm6, ymm6, 68
	vpermq ymm7, ymm7, 17
	vporq ymm6, ymm6, ymm7
	vpaddq ymm24, ymm6, ymm8
	vmovq xmm6, r10
	vmovq xmm7, r11
	vpermq ymm8, ymm7, 81
	vporq ymm8, ymm8, ymm6
	vpermq ymm6, ymm6, 68
	vpermq ymm7, ymm7, 17
	vporq ymm6, ymm6, ymm7
	vpaddq ymm25, ymm6, ymm8
	vpsraq ymm26, ymm24, 63
	vpsraq ymm27, ymm25, 63
	vpaddq ymm8, ymm24, ymm25
	vpsraq ymm9, ymm8, 1
	vpbroadcastq ymm6, QWORD PTR [rdi+3816]
	vpsubq ymm9, ymm9, ymm6
	vpsllq ymm13, ymm8, 63
	vpsrlq ymm13, ymm13, 12
	vpermq ymm29, ymm16, 177
	vmovdqa64 ymm8, ymm11
	vpmadd52luq ymm8, ymm24, ymm16
	vpmadd52luq ymm8, ymm25, ymm29
	vpsrlq ymm31, ymm8, 52
	vmovdqu64 ymm28, YMMWORD PTR [rdi+3656]
	vpmadd52luq ymm28, ymm8, YMMWORD PTR [rdi+3656]
	vpandq ymm6, ymm16, ymm26
	vpandq ymm8, ymm29, ymm27
	vpaddq ymm6, ymm6, ymm8
	vpxorq ymm30, ymm30, ymm30
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm30, ymm24, ymm16
	vpmadd52huq ymm12, ymm25, ymm29
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3400]
	vpermq ymm7, ymm17, 177
	vpmadd52luq ymm12, ymm24, ymm17
	vpmadd52luq ymm30, ymm25, ymm7
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3432]
	vpaddq ymm30, ymm30, ymm12
	vpsubq ymm30, ymm30, ymm6
	vpaddq ymm30, ymm30, ymm31
	vpsraq ymm31, ymm30, 52
	vpandq ymm16, ymm30, ymm11
	vpandq ymm6, ymm17, ymm26
	vpandq ymm8, ymm7, ymm27
	vpaddq ymm6, ymm6, ymm8
	vpxorq ymm30, ymm30, ymm30
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm30, ymm24, ymm17
	vpmadd52huq ymm12, ymm25, ymm7
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3432]
	vpermq ymm29, ymm18, 177
	vpmadd52luq ymm12, ymm24, ymm18
	vpmadd52luq ymm30, ymm25, ymm29
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3464]
	vpaddq ymm30, ymm30, ymm12
	vpsubq ymm30, ymm30, ymm6
	vpaddq ymm30, ymm30, ymm31
	vpsraq ymm31, ymm30, 52
	vpandq ymm17, ymm30, ymm11
	vpandq ymm6, ymm18, ymm26
	vpandq ymm8, ymm29, ymm27
	vpaddq ymm6, ymm6, ymm8
	vpxorq ymm30, ymm30, ymm30
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm30, ymm24, ymm18
	vpmadd52huq ymm12, ymm25, ymm29
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3464]
	vpermq ymm7, ymm19, 177
	vpmadd52luq ymm12, ymm24, ymm19
	vpmadd52luq ymm30, ymm25, ymm7
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3496]
	vpaddq ymm30, ymm30, ymm12
	vpsubq ymm30, ymm30, ymm6
	vpaddq ymm30, ymm30, ymm31
	vpsraq ymm31, ymm30, 52
	vpandq ymm18, ymm30, ymm11
	vpandq ymm6, ymm19, ymm26
	vpandq ymm8, ymm7, ymm27
	vpaddq ymm6, ymm6, ymm8
	vpxorq ymm30, ymm30, ymm30
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm30, ymm24, ymm19
	vpmadd52huq ymm12, ymm25, ymm7
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3496]
	vpermq ymm29, ymm20, 177
	vpmadd52luq ymm12, ymm24, ymm20
	vpmadd52luq ymm30, ymm25, ymm29
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3528]
	vpaddq ymm30, ymm30, ymm12
	vpsubq ymm30, ymm30, ymm6
	vpaddq ymm30, ymm30, ymm31
	vpsraq ymm31, ymm30, 52
	vpandq ymm19, ymm30, ymm11
	vpandq ymm6, ymm20, ymm26
	vpandq ymm8, ymm29, ymm27
	vpaddq ymm6, ymm6, ymm8
	vpxorq ymm30, ymm30, ymm30
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm30, ymm24, ymm20
	vpmadd52huq ymm12, ymm25, ymm29
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3528]
	vpermq ymm7, ymm21, 177
	vpmadd52luq ymm12, ymm24, ymm21
	vpmadd52luq ymm30, ymm25, ymm7
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3560]
	vpaddq ymm30, ymm30, ymm12
	vpsubq ymm30, ymm30, ymm6
	vpaddq ymm30, ymm30, ymm31
	vpsraq ymm31, ymm30, 52
	vpandq ymm20, ymm30, ymm11
	vpandq ymm6, ymm21, ymm26
	vpandq ymm8, ymm7, ymm27
	vpaddq ymm6, ymm6, ymm8
	vpxorq ymm30, ymm30, ymm30
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm30, ymm24, ymm21
	vpmadd52huq ymm12, ymm25, ymm7
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3560]
	vpermq ymm29, ymm22, 177
	vpmadd52luq ymm12, ymm24, ymm22
	vpmadd52luq ymm30, ymm25, ymm29
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3592]
	vpaddq ymm30, ymm30, ymm12
	vpsubq ymm30, ymm30, ymm6
	vpaddq ymm30, ymm30, ymm31
	vpsraq ymm31, ymm30, 52
	vpandq ymm21, ymm30, ymm11
	vpandq ymm6, ymm22, ymm26
	vpandq ymm8, ymm29, ymm27
	vpaddq ymm6, ymm6, ymm8
	vpxorq ymm30, ymm30, ymm30
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm30, ymm24, ymm22
	vpmadd52huq ymm12, ymm25, ymm29
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3592]
	vpermq ymm7, ymm23, 177
	vpmadd52luq ymm12, ymm24, ymm23
	vpmadd52luq ymm30, ymm25, ymm7
	vpmadd52luq ymm12, ymm28, YMMWORD PTR [rdi+3624]
	vpaddq ymm30, ymm30, ymm12
	vpsubq ymm30, ymm30, ymm6
	vpsubq ymm30, ymm30, ymm13
	vpaddq ymm30, ymm30, ymm31
	vpsraq ymm31, ymm30, 52
	vpandq ymm22, ymm30, ymm11
	vpandq ymm6, ymm23, ymm26
	vpandq ymm8, ymm7, ymm27
	vpaddq ymm6, ymm6, ymm8
	vpxorq ymm30, ymm30, ymm30
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm30, ymm24, ymm23
	vpmadd52huq ymm12, ymm25, ymm7
	vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3624]
	vpaddq ymm30, ymm30, ymm12
	vpsubq ymm30, ymm30, ymm6
	vpsubq ymm30, ymm30, ymm9
	vpaddq ymm23, ymm30, ymm31
	vmovdqu64 YMMWORD PTR [rdi+3688], ymm23
	mov r10, QWORD PTR [rdi+3688]
	sub r10, QWORD PTR [rdi+3816]
	add r10, 1
	mov rax, r10
	neg rax
	or rax, r10
	sar rax, 63
	xor rax, -1
	mov r10, rax
	vmovdqu64 YMMWORD PTR [rdi+3568], ymm16
	vmovdqu64 YMMWORD PTR [rdi+3600], ymm17
	vmovdqu64 YMMWORD PTR [rdi+3632], ymm18
	vmovdqu64 YMMWORD PTR [rdi+3664], ymm19
	vmovdqu64 YMMWORD PTR [rdi+3696], ymm20
	vmovdqu64 YMMWORD PTR [rdi+3728], ymm21
	vmovdqu64 YMMWORD PTR [rdi+3760], ymm22
	vmovdqu64 YMMWORD PTR [rdi+3792], ymm23
	vzeroupper
	movabs r9, 2251799813685248
	mov r8, QWORD PTR [rdi+3584]
	mov rax, QWORD PTR [rdi+3616]
	shl rax, 52
	or r8, rax
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3616]
	shr r8, 12
	mov rax, QWORD PTR [rdi+3648]
	shl rax, 40
	or r8, rax
	mov QWORD PTR [rdi+3520], r8
	mov r8, QWORD PTR [rdi+3648]
	shr r8, 24
	mov rax, QWORD PTR [rdi+3680]
	shl rax, 28
	or r8, rax
	mov QWORD PTR [rdi+3528], r8
	mov r8, QWORD PTR [rdi+3680]
	shr r8, 36
	mov rax, QWORD PTR [rdi+3712]
	shl rax, 16
	or r8, rax
	mov QWORD PTR [rdi+3536], r8
	mov r8, QWORD PTR [rdi+3712]
	shr r8, 48
	mov rax, QWORD PTR [rdi+3744]
	shl rax, 4
	or r8, rax
	mov rax, QWORD PTR [rdi+3776]
	shl rax, 56
	or r8, rax
	mov QWORD PTR [rdi+3544], r8
	mov rcx, QWORD PTR [rdi+3808]
	sub rcx, r9
	mov r8, QWORD PTR [rdi+3776]
	shr r8, 8
	mov rax, rcx
	shl rax, 44
	or r8, rax
	mov QWORD PTR [rdi+3552], r8
	mov r8, rcx
	sar r8, 20
	mov QWORD PTR [rdi+3560], r8
	mov QWORD PTR [rdi+3448], r10
	mov QWORD PTR [rdi+3440], r10
	xor r8d, r8d
	mov QWORD PTR [rdi+3728], r8
	mov rdx, QWORD PTR [rdi+3560]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+880]
	and r8, r13
	mov QWORD PTR [rdi+3680], r8
	mov r8, QWORD PTR [rdi+888]
	and r8, r13
	mov QWORD PTR [rdi+3688], r8
	mov r8, QWORD PTR [rdi+896]
	and r8, r13
	mov QWORD PTR [rdi+3696], r8
	mov r8, QWORD PTR [rdi+904]
	and r8, r13
	mov QWORD PTR [rdi+3704], r8
	mov r8, QWORD PTR [rdi+912]
	and r8, r13
	mov QWORD PTR [rdi+3712], r8
	mov r8, QWORD PTR [rdi+920]
	and r8, r13
	mov QWORD PTR [rdi+3720], r8
	mov r8, QWORD PTR [rdi+3512]
	add r8, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3520], r8
	mov r8, QWORD PTR [rdi+3528]
	adc r8, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3528], r8
	mov r8, QWORD PTR [rdi+3536]
	adc r8, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3536], r8
	mov r8, QWORD PTR [rdi+3544]
	adc r8, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3544], r8
	mov r8, QWORD PTR [rdi+3552]
	adc r8, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3552], r8
	mov r8, QWORD PTR [rdi+3560]
	adc r8, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3560], r8
	mov r13, -1
	mov r8, QWORD PTR [rdi+880]
	and r8, r13
	mov QWORD PTR [rdi+3680], r8
	mov r8, QWORD PTR [rdi+888]
	and r8, r13
	mov QWORD PTR [rdi+3688], r8
	mov r8, QWORD PTR [rdi+896]
	and r8, r13
	mov QWORD PTR [rdi+3696], r8
	mov r8, QWORD PTR [rdi+904]
	and r8, r13
	mov QWORD PTR [rdi+3704], r8
	mov r8, QWORD PTR [rdi+912]
	and r8, r13
	mov QWORD PTR [rdi+3712], r8
	mov r8, QWORD PTR [rdi+920]
	and r8, r13
	mov QWORD PTR [rdi+3720], r8
	mov r8, QWORD PTR [rdi+3512]
	sub r8, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	sbb r8, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3520], r8
	mov r8, QWORD PTR [rdi+3528]
	sbb r8, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3528], r8
	mov r8, QWORD PTR [rdi+3536]
	sbb r8, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3536], r8
	mov r8, QWORD PTR [rdi+3544]
	sbb r8, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3544], r8
	mov r8, QWORD PTR [rdi+3552]
	sbb r8, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3552], r8
	mov r8, QWORD PTR [rdi+3560]
	sbb r8, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3560], r8
	mov rdx, QWORD PTR [rdi+3560]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+880]
	and r8, r13
	mov QWORD PTR [rdi+3680], r8
	mov r8, QWORD PTR [rdi+888]
	and r8, r13
	mov QWORD PTR [rdi+3688], r8
	mov r8, QWORD PTR [rdi+896]
	and r8, r13
	mov QWORD PTR [rdi+3696], r8
	mov r8, QWORD PTR [rdi+904]
	and r8, r13
	mov QWORD PTR [rdi+3704], r8
	mov r8, QWORD PTR [rdi+912]
	and r8, r13
	mov QWORD PTR [rdi+3712], r8
	mov r8, QWORD PTR [rdi+920]
	and r8, r13
	mov QWORD PTR [rdi+3720], r8
	mov r8, QWORD PTR [rdi+3512]
	add r8, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3520], r8
	mov r8, QWORD PTR [rdi+3528]
	adc r8, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3528], r8
	mov r8, QWORD PTR [rdi+3536]
	adc r8, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3536], r8
	mov r8, QWORD PTR [rdi+3544]
	adc r8, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3544], r8
	mov r8, QWORD PTR [rdi+3552]
	adc r8, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3552], r8
	mov r8, QWORD PTR [rdi+3560]
	adc r8, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3560], r8
	mov rdx, QWORD PTR [rdi+3448]
	mov rcx, rdx
	shr rcx, 63
	xor eax, eax
	sub rax, rcx
	mov rcx, rax
	mov r8, QWORD PTR [rdi+880]
	sub r8, QWORD PTR [rdi+3512]
	mov QWORD PTR [rdi+1456], r8
	mov r8, QWORD PTR [rdi+888]
	sbb r8, QWORD PTR [rdi+3520]
	mov QWORD PTR [rdi+1464], r8
	mov r8, QWORD PTR [rdi+896]
	sbb r8, QWORD PTR [rdi+3528]
	mov QWORD PTR [rdi+1472], r8
	mov r8, QWORD PTR [rdi+904]
	sbb r8, QWORD PTR [rdi+3536]
	mov QWORD PTR [rdi+1480], r8
	mov r8, QWORD PTR [rdi+912]
	sbb r8, QWORD PTR [rdi+3544]
	mov QWORD PTR [rdi+1488], r8
	mov r8, QWORD PTR [rdi+920]
	sbb r8, QWORD PTR [rdi+3552]
	mov QWORD PTR [rdi+1496], r8
	mov rax, rcx
	mov rdx, QWORD PTR [rdi+1456]
	mov r8, QWORD PTR [rdi+3512]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1456], rdx
	mov rdx, QWORD PTR [rdi+1464]
	mov r8, QWORD PTR [rdi+3520]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1464], rdx
	mov rdx, QWORD PTR [rdi+1472]
	mov r8, QWORD PTR [rdi+3528]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1472], rdx
	mov rdx, QWORD PTR [rdi+1480]
	mov r8, QWORD PTR [rdi+3536]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1480], rdx
	mov rdx, QWORD PTR [rdi+1488]
	mov r8, QWORD PTR [rdi+3544]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1488], rdx
	mov rdx, QWORD PTR [rdi+1496]
	mov r8, QWORD PTR [rdi+3552]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1496], rdx
	movq rbx, xmm0
	movq r12, xmm2
	movq r13, xmm3
	movq r14, xmm4
	movq r15, xmm5
	ret
	.p2align 6
