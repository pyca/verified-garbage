// The functions of `src/internal/vg_ed448_verify_equation_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_verify_equation_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov r8, rdi
	mov r9, rsi
	mov rdi, rcx
	mov rsi, rdx
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rsi+rbx*1]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2560], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2561], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2562], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2563], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2564], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2565], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2566], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2567], dl
	add rbx, 1
	cmp rbx, 57
	jne 20b
	xor edx, edx
	mov BYTE PTR [rdi+2559], dl
	mov BYTE PTR [rdi+3016], dl
	mov BYTE PTR [rdi+3017], dl
	mov BYTE PTR [rdi+3018], dl
	mov BYTE PTR [rdi+3019], dl
	mov rsi, r9
	add rsi, 57
	xor ebx, ebx
21:
	movzx eax, BYTE PTR [rsi+rbx*1]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2048], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2049], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2050], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2051], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2052], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2053], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2054], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2055], dl
	add rbx, 1
	cmp rbx, 57
	jne 21b
	xor edx, edx
	mov BYTE PTR [rdi+2047], dl
	mov BYTE PTR [rdi+2504], dl
	mov BYTE PTR [rdi+2505], dl
	mov BYTE PTR [rdi+2506], dl
	mov BYTE PTR [rdi+2507], dl
	mov QWORD PTR [rdi+1664], r8
	mov QWORD PTR [rdi+1672], r9
	xor eax, eax
	mov QWORD PTR [rdi+1688], rax
	movabs r8, -2556006723728458995
	movabs r9, -2408513697996967766
	movabs r10, 4301259484579875183
	movabs r11, 2201345046
	mov r12, 0
	mov r13, 0
	movabs r14, -4611686018427387904
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+8]
	mov r10, QWORD PTR [rsi+16]
	mov r11, QWORD PTR [rsi+24]
	mov r12, QWORD PTR [rsi+32]
	mov r13, QWORD PTR [rsi+40]
	mov r14, QWORD PTR [rsi+48]
	add r8, QWORD PTR [rdi+128]
	adc r9, QWORD PTR [rdi+136]
	adc r10, QWORD PTR [rdi+144]
	adc r11, QWORD PTR [rdi+152]
	adc r12, QWORD PTR [rdi+160]
	adc r13, QWORD PTR [rdi+168]
	adc r14, QWORD PTR [rdi+176]
	mov edx, 0
	adc rdx, 0
	movzx eax, BYTE PTR [rsi+56]
	or rdx, rax
	mov rax, QWORD PTR [rdi+1688]
	or rax, rdx
	mov QWORD PTR [rdi+1688], rax
	mov rsi, QWORD PTR [rdi+1672]
	mov QWORD PTR [rdi+1880], rsi
	mov ebx, 2
	mov QWORD PTR [rdi+1888], rbx
22:
	mov r8, QWORD PTR [rdi+448]
	mov r9, QWORD PTR [rdi+456]
	mov r10, QWORD PTR [rdi+464]
	mov r11, QWORD PTR [rdi+472]
	mov r12, QWORD PTR [rdi+480]
	mov r13, QWORD PTR [rdi+488]
	mov r14, QWORD PTR [rdi+496]
	mov QWORD PTR [rdi+1768], r8
	mov QWORD PTR [rdi+1776], r9
	mov QWORD PTR [rdi+1784], r10
	mov QWORD PTR [rdi+1792], r11
	mov QWORD PTR [rdi+1800], r12
	mov QWORD PTR [rdi+1808], r13
	mov QWORD PTR [rdi+1816], r14
	mov r8, QWORD PTR [rdi+512]
	mov r9, QWORD PTR [rdi+520]
	mov r10, QWORD PTR [rdi+528]
	mov r11, QWORD PTR [rdi+536]
	mov r12, QWORD PTR [rdi+544]
	mov r13, QWORD PTR [rdi+552]
	mov r14, QWORD PTR [rdi+560]
	mov QWORD PTR [rdi+1824], r8
	mov QWORD PTR [rdi+1832], r9
	mov QWORD PTR [rdi+1840], r10
	mov QWORD PTR [rdi+1848], r11
	mov QWORD PTR [rdi+1856], r12
	mov QWORD PTR [rdi+1864], r13
	mov QWORD PTR [rdi+1872], r14
	mov r8, 0
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+64], r8
	mov QWORD PTR [rdi+72], r9
	mov QWORD PTR [rdi+80], r10
	mov QWORD PTR [rdi+88], r11
	mov QWORD PTR [rdi+96], r12
	mov QWORD PTR [rdi+104], r13
	mov QWORD PTR [rdi+112], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	movabs r8, 2749069528532828254
	movabs r9, 4844607530355168142
	movabs r10, 1346042987506197777
	movabs r11, -1554336549866068892
	movabs r12, -7055903183279810713
	movabs r13, 2458144774905870042
	movabs r14, 5699710800930606573
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	movabs r8, -7491604544318539244
	movabs r9, -162952930493216595
	movabs r10, 4239012173876836804
	movabs r11, -8685020228626627881
	movabs r12, 5470311636975982656
	movabs r13, -8613661815248140446
	movabs r14, 7583857750517922852
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+704], r8
	mov QWORD PTR [rdi+712], r9
	mov QWORD PTR [rdi+720], r10
	mov QWORD PTR [rdi+728], r11
	mov QWORD PTR [rdi+736], r12
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov r8, -39082
	mov r9, -1
	mov r10, -1
	movabs r11, -4294967297
	mov r12, -1
	mov r13, -1
	mov r14, -1
	mov QWORD PTR [rdi+768], r8
	mov QWORD PTR [rdi+776], r9
	mov QWORD PTR [rdi+784], r10
	mov QWORD PTR [rdi+792], r11
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r14
	mov rsi, QWORD PTR [rdi+1880]
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+8]
	mov r10, QWORD PTR [rsi+16]
	mov r11, QWORD PTR [rsi+24]
	mov r12, QWORD PTR [rsi+32]
	mov r13, QWORD PTR [rsi+40]
	mov r14, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+512], r8
	mov QWORD PTR [rdi+520], r9
	mov QWORD PTR [rdi+528], r10
	mov QWORD PTR [rdi+536], r11
	mov QWORD PTR [rdi+544], r12
	mov QWORD PTR [rdi+552], r13
	mov QWORD PTR [rdi+560], r14
	movzx edx, BYTE PTR [rsi+56]
	mov rax, rdx
	shr rax, 7
	mov QWORD PTR [rdi+1696], rax
	and rdx, 127
	mov rax, QWORD PTR [rdi+1688]
	or rax, rdx
	mov QWORD PTR [rdi+1688], rax
	mov r15d, 1
	mov r8, QWORD PTR [rdi+512]
	mov r9, QWORD PTR [rdi+520]
	mov r10, QWORD PTR [rdi+528]
	mov r11, QWORD PTR [rdi+536]
	mov r12, QWORD PTR [rdi+544]
	mov r13, QWORD PTR [rdi+552]
	mov r14, QWORD PTR [rdi+560]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+512]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+520]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+528]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+536]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+544]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+552]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+560]
	xor r14, rax
	and r14, r15
	xor r14, rax
	xor edx, edx
	mov rax, QWORD PTR [rdi+512]
	xor rax, r8
	or rdx, rax
	mov rax, QWORD PTR [rdi+520]
	xor rax, r9
	or rdx, rax
	mov rax, QWORD PTR [rdi+528]
	xor rax, r10
	or rdx, rax
	mov rax, QWORD PTR [rdi+536]
	xor rax, r11
	or rdx, rax
	mov rax, QWORD PTR [rdi+544]
	xor rax, r12
	or rdx, rax
	mov rax, QWORD PTR [rdi+552]
	xor rax, r13
	or rdx, rax
	mov rax, QWORD PTR [rdi+560]
	xor rax, r14
	or rdx, rax
	mov rax, QWORD PTR [rdi+1688]
	or rax, rdx
	mov QWORD PTR [rdi+1688], rax
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 512
	call {vg_gf448_r64_sqr_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	mov r8, QWORD PTR [rdi+832]
	mov r9, QWORD PTR [rdi+840]
	mov r10, QWORD PTR [rdi+848]
	mov r11, QWORD PTR [rdi+856]
	mov r12, QWORD PTR [rdi+864]
	mov r13, QWORD PTR [rdi+872]
	mov r14, QWORD PTR [rdi+880]
	sub r8, QWORD PTR [rdi+704]
	sbb r9, QWORD PTR [rdi+712]
	sbb r10, QWORD PTR [rdi+720]
	sbb r11, QWORD PTR [rdi+728]
	sbb r12, QWORD PTR [rdi+736]
	sbb r13, QWORD PTR [rdi+744]
	sbb r14, QWORD PTR [rdi+752]
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov QWORD PTR [rdi+896], r8
	mov QWORD PTR [rdi+904], r9
	mov QWORD PTR [rdi+912], r10
	mov QWORD PTR [rdi+920], r11
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r14
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 768
	mov rbx, rdi
	add rbx, 832
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	movq rbx, xmm6
	movq rsi, xmm7
	mov r8, QWORD PTR [rdi+256]
	mov r9, QWORD PTR [rdi+264]
	mov r10, QWORD PTR [rdi+272]
	mov r11, QWORD PTR [rdi+280]
	mov r12, QWORD PTR [rdi+288]
	mov r13, QWORD PTR [rdi+296]
	mov r14, QWORD PTR [rdi+304]
	sub r8, QWORD PTR [rdi+704]
	sbb r9, QWORD PTR [rdi+712]
	sbb r10, QWORD PTR [rdi+720]
	sbb r11, QWORD PTR [rdi+728]
	sbb r12, QWORD PTR [rdi+736]
	sbb r13, QWORD PTR [rdi+744]
	sbb r14, QWORD PTR [rdi+752]
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 896
	mov rbx, rdi
	add rbx, 256
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+320], r8
	mov QWORD PTR [rdi+328], r9
	mov QWORD PTR [rdi+336], r10
	mov QWORD PTR [rdi+344], r11
	mov QWORD PTR [rdi+352], r12
	mov QWORD PTR [rdi+360], r13
	mov QWORD PTR [rdi+368], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 320
	call {vg_gf448_r64_sqr_adx}
	mov QWORD PTR [rdi+320], r8
	mov QWORD PTR [rdi+328], r9
	mov QWORD PTR [rdi+336], r10
	mov QWORD PTR [rdi+344], r11
	mov QWORD PTR [rdi+352], r12
	mov QWORD PTR [rdi+360], r13
	mov QWORD PTR [rdi+368], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 896
	call {vg_gf448_r64_sqr_adx}
	mov QWORD PTR [rdi+384], r8
	mov QWORD PTR [rdi+392], r9
	mov QWORD PTR [rdi+400], r10
	mov QWORD PTR [rdi+408], r11
	mov QWORD PTR [rdi+416], r12
	mov QWORD PTR [rdi+424], r13
	mov QWORD PTR [rdi+432], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 384
	mov rbx, rdi
	add rbx, 896
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+384], r8
	mov QWORD PTR [rdi+392], r9
	mov QWORD PTR [rdi+400], r10
	mov QWORD PTR [rdi+408], r11
	mov QWORD PTR [rdi+416], r12
	mov QWORD PTR [rdi+424], r13
	mov QWORD PTR [rdi+432], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 384
	mov rbx, rdi
	add rbx, 256
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+448], r8
	mov QWORD PTR [rdi+456], r9
	mov QWORD PTR [rdi+464], r10
	mov QWORD PTR [rdi+472], r11
	mov QWORD PTR [rdi+480], r12
	mov QWORD PTR [rdi+488], r13
	mov QWORD PTR [rdi+496], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 448
	mov rbx, rdi
	add rbx, 320
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	mov r8, QWORD PTR [rdi+832]
	mov r9, QWORD PTR [rdi+840]
	mov r10, QWORD PTR [rdi+848]
	mov r11, QWORD PTR [rdi+856]
	mov r12, QWORD PTR [rdi+864]
	mov r13, QWORD PTR [rdi+872]
	mov r14, QWORD PTR [rdi+880]
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r14
	mov r12, QWORD PTR [rdi+1664]
	mov r13, QWORD PTR [rdi+1888]
	mov ebx, 1
	mov eax, 832
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 2
	mov eax, 1024
	mov edx, 1024
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 4
	mov eax, 1088
	mov edx, 1088
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 8
	mov eax, 1152
	mov edx, 1152
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 16
	mov eax, 1216
	mov edx, 1216
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 32
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 64
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 64
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 16
	mov eax, 1216
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 8
	mov eax, 1152
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 4
	mov eax, 1088
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 2
	mov eax, 1024
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 1
	mov eax, 832
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 223
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov QWORD PTR [rdi+1664], r12
	mov QWORD PTR [rdi+1888], r13
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 448
	mov rbx, rdi
	add rbx, 1408
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+448], r8
	mov QWORD PTR [rdi+456], r9
	mov QWORD PTR [rdi+464], r10
	mov QWORD PTR [rdi+472], r11
	mov QWORD PTR [rdi+480], r12
	mov QWORD PTR [rdi+488], r13
	mov QWORD PTR [rdi+496], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 448
	call {vg_gf448_r64_sqr_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 256
	mov rbx, rdi
	add rbx, 832
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	mov r15d, 1
	mov r8, QWORD PTR [rdi+832]
	mov r9, QWORD PTR [rdi+840]
	mov r10, QWORD PTR [rdi+848]
	mov r11, QWORD PTR [rdi+856]
	mov r12, QWORD PTR [rdi+864]
	mov r13, QWORD PTR [rdi+872]
	mov r14, QWORD PTR [rdi+880]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+832]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+840]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+848]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+856]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+864]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+872]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+880]
	xor r14, rax
	and r14, r15
	xor r14, rax
	mov QWORD PTR [rdi+1712], r8
	mov QWORD PTR [rdi+1720], r9
	mov QWORD PTR [rdi+1728], r10
	mov QWORD PTR [rdi+1736], r11
	mov QWORD PTR [rdi+1744], r12
	mov QWORD PTR [rdi+1752], r13
	mov QWORD PTR [rdi+1760], r14
	mov r15d, 1
	mov r8, QWORD PTR [rdi+896]
	mov r9, QWORD PTR [rdi+904]
	mov r10, QWORD PTR [rdi+912]
	mov r11, QWORD PTR [rdi+920]
	mov r12, QWORD PTR [rdi+928]
	mov r13, QWORD PTR [rdi+936]
	mov r14, QWORD PTR [rdi+944]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+896]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+904]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+912]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+920]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+928]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+936]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+944]
	xor r14, rax
	and r14, r15
	xor r14, rax
	xor edx, edx
	mov rax, QWORD PTR [rdi+1712]
	xor rax, r8
	or rdx, rax
	mov rax, QWORD PTR [rdi+1720]
	xor rax, r9
	or rdx, rax
	mov rax, QWORD PTR [rdi+1728]
	xor rax, r10
	or rdx, rax
	mov rax, QWORD PTR [rdi+1736]
	xor rax, r11
	or rdx, rax
	mov rax, QWORD PTR [rdi+1744]
	xor rax, r12
	or rdx, rax
	mov rax, QWORD PTR [rdi+1752]
	xor rax, r13
	or rdx, rax
	mov rax, QWORD PTR [rdi+1760]
	xor rax, r14
	or rdx, rax
	mov rax, QWORD PTR [rdi+1688]
	or rax, rdx
	mov QWORD PTR [rdi+1688], rax
	mov r15d, 1
	mov r8, QWORD PTR [rdi+448]
	mov r9, QWORD PTR [rdi+456]
	mov r10, QWORD PTR [rdi+464]
	mov r11, QWORD PTR [rdi+472]
	mov r12, QWORD PTR [rdi+480]
	mov r13, QWORD PTR [rdi+488]
	mov r14, QWORD PTR [rdi+496]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+448]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+456]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+464]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+472]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+480]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+488]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+496]
	xor r14, rax
	and r14, r15
	xor r14, rax
	mov rcx, r8
	and rcx, 1
	mov rax, QWORD PTR [rdi+1696]
	xor rcx, rax
	xor edx, edx
	sub rdx, rcx
	mov QWORD PTR [rdi+1704], rdx
	mov rdx, r8
	or rdx, r9
	or rdx, r10
	or rdx, r11
	or rdx, r12
	or rdx, r13
	or rdx, r14
	cmp rdx, 1
	mov edx, 0
	adc rdx, 0
	and rdx, rax
	mov rax, QWORD PTR [rdi+1688]
	or rax, rdx
	mov QWORD PTR [rdi+1688], rax
	mov r8, QWORD PTR [rdi+448]
	mov r9, QWORD PTR [rdi+456]
	mov r10, QWORD PTR [rdi+464]
	mov r11, QWORD PTR [rdi+472]
	mov r12, QWORD PTR [rdi+480]
	mov r13, QWORD PTR [rdi+488]
	mov r14, QWORD PTR [rdi+496]
	sub r8, QWORD PTR [rdi+448]
	sbb r9, QWORD PTR [rdi+456]
	sbb r10, QWORD PTR [rdi+464]
	sbb r11, QWORD PTR [rdi+472]
	sbb r12, QWORD PTR [rdi+480]
	sbb r13, QWORD PTR [rdi+488]
	sbb r14, QWORD PTR [rdi+496]
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	mov r8, QWORD PTR [rdi+832]
	mov r9, QWORD PTR [rdi+840]
	mov r10, QWORD PTR [rdi+848]
	mov r11, QWORD PTR [rdi+856]
	mov r12, QWORD PTR [rdi+864]
	mov r13, QWORD PTR [rdi+872]
	mov r14, QWORD PTR [rdi+880]
	sub r8, QWORD PTR [rdi+448]
	sbb r9, QWORD PTR [rdi+456]
	sbb r10, QWORD PTR [rdi+464]
	sbb r11, QWORD PTR [rdi+472]
	sbb r12, QWORD PTR [rdi+480]
	sbb r13, QWORD PTR [rdi+488]
	sbb r14, QWORD PTR [rdi+496]
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	mov rcx, QWORD PTR [rdi+1704]
	mov rax, QWORD PTR [rdi+448]
	mov rdx, QWORD PTR [rdi+832]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+448], rax
	mov QWORD PTR [rdi+832], rdx
	mov rax, QWORD PTR [rdi+456]
	mov rdx, QWORD PTR [rdi+840]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+456], rax
	mov QWORD PTR [rdi+840], rdx
	mov rax, QWORD PTR [rdi+464]
	mov rdx, QWORD PTR [rdi+848]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+464], rax
	mov QWORD PTR [rdi+848], rdx
	mov rax, QWORD PTR [rdi+472]
	mov rdx, QWORD PTR [rdi+856]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+472], rax
	mov QWORD PTR [rdi+856], rdx
	mov rax, QWORD PTR [rdi+480]
	mov rdx, QWORD PTR [rdi+864]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+480], rax
	mov QWORD PTR [rdi+864], rdx
	mov rax, QWORD PTR [rdi+488]
	mov rdx, QWORD PTR [rdi+872]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+488], rax
	mov QWORD PTR [rdi+872], rdx
	mov rax, QWORD PTR [rdi+496]
	mov rdx, QWORD PTR [rdi+880]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+496], rax
	mov QWORD PTR [rdi+880], rdx
	mov rsi, QWORD PTR [rdi+1664]
	mov QWORD PTR [rdi+1880], rsi
	mov rbx, QWORD PTR [rdi+1888]
	sub rbx, 1
	mov QWORD PTR [rdi+1888], rbx
	jne 22b
	mov r8, 0
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+64], r8
	mov QWORD PTR [rdi+72], r9
	mov QWORD PTR [rdi+80], r10
	mov QWORD PTR [rdi+88], r11
	mov QWORD PTR [rdi+96], r12
	mov QWORD PTR [rdi+104], r13
	mov QWORD PTR [rdi+112], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	movabs r8, 2749069528532828254
	movabs r9, 4844607530355168142
	movabs r10, 1346042987506197777
	movabs r11, -1554336549866068892
	movabs r12, -7055903183279810713
	movabs r13, 2458144774905870042
	movabs r14, 5699710800930606573
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	movabs r8, -7491604544318539244
	movabs r9, -162952930493216595
	movabs r10, 4239012173876836804
	movabs r11, -8685020228626627881
	movabs r12, 5470311636975982656
	movabs r13, -8613661815248140446
	movabs r14, 7583857750517922852
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+704], r8
	mov QWORD PTR [rdi+712], r9
	mov QWORD PTR [rdi+720], r10
	mov QWORD PTR [rdi+728], r11
	mov QWORD PTR [rdi+736], r12
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov r8, -39082
	mov r9, -1
	mov r10, -1
	movabs r11, -4294967297
	mov r12, -1
	mov r13, -1
	mov r14, -1
	mov QWORD PTR [rdi+768], r8
	mov QWORD PTR [rdi+776], r9
	mov QWORD PTR [rdi+784], r10
	mov QWORD PTR [rdi+792], r11
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r14
	mov r8, QWORD PTR [rdi+64]
	mov r9, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+80]
	mov r11, QWORD PTR [rdi+88]
	mov r12, QWORD PTR [rdi+96]
	mov r13, QWORD PTR [rdi+104]
	mov r14, QWORD PTR [rdi+112]
	sub r8, QWORD PTR [rdi+448]
	sbb r9, QWORD PTR [rdi+456]
	sbb r10, QWORD PTR [rdi+464]
	sbb r11, QWORD PTR [rdi+472]
	sbb r12, QWORD PTR [rdi+480]
	sbb r13, QWORD PTR [rdi+488]
	sbb r14, QWORD PTR [rdi+496]
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov QWORD PTR [rdi+448], r8
	mov QWORD PTR [rdi+456], r9
	mov QWORD PTR [rdi+464], r10
	mov QWORD PTR [rdi+472], r11
	mov QWORD PTR [rdi+480], r12
	mov QWORD PTR [rdi+488], r13
	mov QWORD PTR [rdi+496], r14
	mov r8, QWORD PTR [rdi+448]
	mov r9, QWORD PTR [rdi+456]
	mov r10, QWORD PTR [rdi+464]
	mov r11, QWORD PTR [rdi+472]
	mov r12, QWORD PTR [rdi+480]
	mov r13, QWORD PTR [rdi+488]
	mov r14, QWORD PTR [rdi+496]
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	mov r8, QWORD PTR [rdi+512]
	mov r9, QWORD PTR [rdi+520]
	mov r10, QWORD PTR [rdi+528]
	mov r11, QWORD PTR [rdi+536]
	mov r12, QWORD PTR [rdi+544]
	mov r13, QWORD PTR [rdi+552]
	mov r14, QWORD PTR [rdi+560]
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r14
	mov edx, 0
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 192
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 384
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 576
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 768
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 960
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 1152
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 1344
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 1536
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 1728
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 1920
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 2112
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 2304
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 2496
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 2688
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 2880
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 3072
	call {vg_ed448_r64_table_store}
	xor ebx, ebx
	mov ecx, 16
23:
	movzx eax, BYTE PTR [rdi+rbx*1+2052]
	movzx edx, BYTE PTR [rdi+rbx*1+2051]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2050]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2049]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2048]
	add rax, rax
	add rax, rdx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	cmp rbx, 456
	jne 23b
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	xor ebx, ebx
	mov ecx, 16
24:
	movzx eax, BYTE PTR [rdi+rbx*1+2564]
	movzx edx, BYTE PTR [rdi+rbx*1+2563]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2562]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2561]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2560]
	add rax, rax
	add rax, rdx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	cmp rbx, 456
	jne 24b
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	mov r8, 0
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+64], r8
	mov QWORD PTR [rdi+72], r9
	mov QWORD PTR [rdi+80], r10
	mov QWORD PTR [rdi+88], r11
	mov QWORD PTR [rdi+96], r12
	mov QWORD PTR [rdi+104], r13
	mov QWORD PTR [rdi+112], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov ebx, 461
25:
	sub rbx, 1
	call {vg_ed448_r64_point_double_adx}
	movzx r15d, BYTE PTR [rdi+rbx*1+3072]
	test r15, r15
	jne 26f
	jmp 27f
26:
	mov eax, 256
	sub rax, r15
	cmp r15, 128
	cmovae r15, rax
	call {vg_ed448_r64_base_select}
	mov r8, 0
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	mov r8, QWORD PTR [rdi+256]
	mov r9, QWORD PTR [rdi+264]
	mov r10, QWORD PTR [rdi+272]
	mov r11, QWORD PTR [rdi+280]
	mov r12, QWORD PTR [rdi+288]
	mov r13, QWORD PTR [rdi+296]
	mov r14, QWORD PTR [rdi+304]
	sub r8, QWORD PTR [rdi+576]
	sbb r9, QWORD PTR [rdi+584]
	sbb r10, QWORD PTR [rdi+592]
	sbb r11, QWORD PTR [rdi+600]
	sbb r12, QWORD PTR [rdi+608]
	sbb r13, QWORD PTR [rdi+616]
	sbb r14, QWORD PTR [rdi+624]
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	mov r8, QWORD PTR [rdi+576]
	mov r9, QWORD PTR [rdi+584]
	mov r10, QWORD PTR [rdi+592]
	mov r11, QWORD PTR [rdi+600]
	mov r12, QWORD PTR [rdi+608]
	mov r13, QWORD PTR [rdi+616]
	mov r14, QWORD PTR [rdi+624]
	movzx eax, BYTE PTR [rdi+rbx*1+3072]
	and rax, 128
	cmp rax, 128
	cmove r8, QWORD PTR [rdi+256]
	cmove r9, QWORD PTR [rdi+264]
	cmove r10, QWORD PTR [rdi+272]
	cmove r11, QWORD PTR [rdi+280]
	cmove r12, QWORD PTR [rdi+288]
	cmove r13, QWORD PTR [rdi+296]
	cmove r14, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
27:
	movzx r15d, BYTE PTR [rdi+rbx*1+3536]
	test r15, r15
	jne 28f
	jmp 29f
28:
	mov eax, 256
	sub rax, r15
	cmp r15, 128
	cmovae r15, rax
	mov rax, r15
	mov edx, 192
	mul rdx
	mov r15, rax
	mov r8, QWORD PTR [rdi+r15*1+4096]
	mov r9, QWORD PTR [rdi+r15*1+4104]
	mov r10, QWORD PTR [rdi+r15*1+4112]
	mov r11, QWORD PTR [rdi+r15*1+4120]
	mov r12, QWORD PTR [rdi+r15*1+4128]
	mov r13, QWORD PTR [rdi+r15*1+4136]
	mov r14, QWORD PTR [rdi+r15*1+4144]
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	mov r8, QWORD PTR [rdi+r15*1+4160]
	mov r9, QWORD PTR [rdi+r15*1+4168]
	mov r10, QWORD PTR [rdi+r15*1+4176]
	mov r11, QWORD PTR [rdi+r15*1+4184]
	mov r12, QWORD PTR [rdi+r15*1+4192]
	mov r13, QWORD PTR [rdi+r15*1+4200]
	mov r14, QWORD PTR [rdi+r15*1+4208]
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r14
	mov r8, QWORD PTR [rdi+r15*1+4224]
	mov r9, QWORD PTR [rdi+r15*1+4232]
	mov r10, QWORD PTR [rdi+r15*1+4240]
	mov r11, QWORD PTR [rdi+r15*1+4248]
	mov r12, QWORD PTR [rdi+r15*1+4256]
	mov r13, QWORD PTR [rdi+r15*1+4264]
	mov r14, QWORD PTR [rdi+r15*1+4272]
	mov QWORD PTR [rdi+704], r8
	mov QWORD PTR [rdi+712], r9
	mov QWORD PTR [rdi+720], r10
	mov QWORD PTR [rdi+728], r11
	mov QWORD PTR [rdi+736], r12
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov r8, 0
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	mov r8, QWORD PTR [rdi+256]
	mov r9, QWORD PTR [rdi+264]
	mov r10, QWORD PTR [rdi+272]
	mov r11, QWORD PTR [rdi+280]
	mov r12, QWORD PTR [rdi+288]
	mov r13, QWORD PTR [rdi+296]
	mov r14, QWORD PTR [rdi+304]
	sub r8, QWORD PTR [rdi+576]
	sbb r9, QWORD PTR [rdi+584]
	sbb r10, QWORD PTR [rdi+592]
	sbb r11, QWORD PTR [rdi+600]
	sbb r12, QWORD PTR [rdi+608]
	sbb r13, QWORD PTR [rdi+616]
	sbb r14, QWORD PTR [rdi+624]
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	mov r8, QWORD PTR [rdi+576]
	mov r9, QWORD PTR [rdi+584]
	mov r10, QWORD PTR [rdi+592]
	mov r11, QWORD PTR [rdi+600]
	mov r12, QWORD PTR [rdi+608]
	mov r13, QWORD PTR [rdi+616]
	mov r14, QWORD PTR [rdi+624]
	movzx eax, BYTE PTR [rdi+rbx*1+3536]
	and rax, 128
	cmp rax, 128
	cmove r8, QWORD PTR [rdi+256]
	cmove r9, QWORD PTR [rdi+264]
	cmove r10, QWORD PTR [rdi+272]
	cmove r11, QWORD PTR [rdi+280]
	cmove r12, QWORD PTR [rdi+288]
	cmove r13, QWORD PTR [rdi+296]
	cmove r14, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 192
	mov rbx, rdi
	add rbx, 704
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	movq rbx, xmm6
	movq rsi, xmm7
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
29:
	test rbx, rbx
	jne 25b
	mov ebx, 2
210:
	call {vg_ed448_r64_point_double_adx}
	sub rbx, 1
	jne 210b
	mov r8, QWORD PTR [rdi+64]
	mov r9, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+80]
	mov r11, QWORD PTR [rdi+88]
	mov r12, QWORD PTR [rdi+96]
	mov r13, QWORD PTR [rdi+104]
	mov r14, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	mov r8, QWORD PTR [rdi+128]
	mov r9, QWORD PTR [rdi+136]
	mov r10, QWORD PTR [rdi+144]
	mov r11, QWORD PTR [rdi+152]
	mov r12, QWORD PTR [rdi+160]
	mov r13, QWORD PTR [rdi+168]
	mov r14, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+320], r8
	mov QWORD PTR [rdi+328], r9
	mov QWORD PTR [rdi+336], r10
	mov QWORD PTR [rdi+344], r11
	mov QWORD PTR [rdi+352], r12
	mov QWORD PTR [rdi+360], r13
	mov QWORD PTR [rdi+368], r14
	mov r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+216]
	mov r12, QWORD PTR [rdi+224]
	mov r13, QWORD PTR [rdi+232]
	mov r14, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+384], r8
	mov QWORD PTR [rdi+392], r9
	mov QWORD PTR [rdi+400], r10
	mov QWORD PTR [rdi+408], r11
	mov QWORD PTR [rdi+416], r12
	mov QWORD PTR [rdi+424], r13
	mov QWORD PTR [rdi+432], r14
	mov r8, QWORD PTR [rdi+1768]
	mov r9, QWORD PTR [rdi+1776]
	mov r10, QWORD PTR [rdi+1784]
	mov r11, QWORD PTR [rdi+1792]
	mov r12, QWORD PTR [rdi+1800]
	mov r13, QWORD PTR [rdi+1808]
	mov r14, QWORD PTR [rdi+1816]
	mov QWORD PTR [rdi+64], r8
	mov QWORD PTR [rdi+72], r9
	mov QWORD PTR [rdi+80], r10
	mov QWORD PTR [rdi+88], r11
	mov QWORD PTR [rdi+96], r12
	mov QWORD PTR [rdi+104], r13
	mov QWORD PTR [rdi+112], r14
	mov r8, QWORD PTR [rdi+1824]
	mov r9, QWORD PTR [rdi+1832]
	mov r10, QWORD PTR [rdi+1840]
	mov r11, QWORD PTR [rdi+1848]
	mov r12, QWORD PTR [rdi+1856]
	mov r13, QWORD PTR [rdi+1864]
	mov r14, QWORD PTR [rdi+1872]
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov ebx, 2
211:
	call {vg_ed448_r64_point_double_adx}
	sub rbx, 1
	jne 211b
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 256
	mov rbx, rdi
	add rbx, 192
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 64
	mov rbx, rdi
	add rbx, 384
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+896], r8
	mov QWORD PTR [rdi+904], r9
	mov QWORD PTR [rdi+912], r10
	mov QWORD PTR [rdi+920], r11
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r14
	movq rbx, xmm6
	movq rsi, xmm7
	mov r15d, 1
	mov r8, QWORD PTR [rdi+832]
	mov r9, QWORD PTR [rdi+840]
	mov r10, QWORD PTR [rdi+848]
	mov r11, QWORD PTR [rdi+856]
	mov r12, QWORD PTR [rdi+864]
	mov r13, QWORD PTR [rdi+872]
	mov r14, QWORD PTR [rdi+880]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+832]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+840]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+848]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+856]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+864]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+872]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+880]
	xor r14, rax
	and r14, r15
	xor r14, rax
	mov QWORD PTR [rdi+1712], r8
	mov QWORD PTR [rdi+1720], r9
	mov QWORD PTR [rdi+1728], r10
	mov QWORD PTR [rdi+1736], r11
	mov QWORD PTR [rdi+1744], r12
	mov QWORD PTR [rdi+1752], r13
	mov QWORD PTR [rdi+1760], r14
	mov r15d, 1
	mov r8, QWORD PTR [rdi+896]
	mov r9, QWORD PTR [rdi+904]
	mov r10, QWORD PTR [rdi+912]
	mov r11, QWORD PTR [rdi+920]
	mov r12, QWORD PTR [rdi+928]
	mov r13, QWORD PTR [rdi+936]
	mov r14, QWORD PTR [rdi+944]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+896]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+904]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+912]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+920]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+928]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+936]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+944]
	xor r14, rax
	and r14, r15
	xor r14, rax
	xor edx, edx
	mov rax, QWORD PTR [rdi+1712]
	xor rax, r8
	or rdx, rax
	mov rax, QWORD PTR [rdi+1720]
	xor rax, r9
	or rdx, rax
	mov rax, QWORD PTR [rdi+1728]
	xor rax, r10
	or rdx, rax
	mov rax, QWORD PTR [rdi+1736]
	xor rax, r11
	or rdx, rax
	mov rax, QWORD PTR [rdi+1744]
	xor rax, r12
	or rdx, rax
	mov rax, QWORD PTR [rdi+1752]
	xor rax, r13
	or rdx, rax
	mov rax, QWORD PTR [rdi+1760]
	xor rax, r14
	or rdx, rax
	mov rax, QWORD PTR [rdi+1688]
	or rax, rdx
	mov QWORD PTR [rdi+1688], rax
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 320
	mov rbx, rdi
	add rbx, 192
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 128
	mov rbx, rdi
	add rbx, 384
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+896], r8
	mov QWORD PTR [rdi+904], r9
	mov QWORD PTR [rdi+912], r10
	mov QWORD PTR [rdi+920], r11
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r14
	movq rbx, xmm6
	movq rsi, xmm7
	mov r15d, 1
	mov r8, QWORD PTR [rdi+832]
	mov r9, QWORD PTR [rdi+840]
	mov r10, QWORD PTR [rdi+848]
	mov r11, QWORD PTR [rdi+856]
	mov r12, QWORD PTR [rdi+864]
	mov r13, QWORD PTR [rdi+872]
	mov r14, QWORD PTR [rdi+880]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+832]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+840]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+848]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+856]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+864]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+872]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+880]
	xor r14, rax
	and r14, r15
	xor r14, rax
	mov QWORD PTR [rdi+1712], r8
	mov QWORD PTR [rdi+1720], r9
	mov QWORD PTR [rdi+1728], r10
	mov QWORD PTR [rdi+1736], r11
	mov QWORD PTR [rdi+1744], r12
	mov QWORD PTR [rdi+1752], r13
	mov QWORD PTR [rdi+1760], r14
	mov r15d, 1
	mov r8, QWORD PTR [rdi+896]
	mov r9, QWORD PTR [rdi+904]
	mov r10, QWORD PTR [rdi+912]
	mov r11, QWORD PTR [rdi+920]
	mov r12, QWORD PTR [rdi+928]
	mov r13, QWORD PTR [rdi+936]
	mov r14, QWORD PTR [rdi+944]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+896]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+904]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+912]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+920]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+928]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+936]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+944]
	xor r14, rax
	and r14, r15
	xor r14, rax
	xor edx, edx
	mov rax, QWORD PTR [rdi+1712]
	xor rax, r8
	or rdx, rax
	mov rax, QWORD PTR [rdi+1720]
	xor rax, r9
	or rdx, rax
	mov rax, QWORD PTR [rdi+1728]
	xor rax, r10
	or rdx, rax
	mov rax, QWORD PTR [rdi+1736]
	xor rax, r11
	or rdx, rax
	mov rax, QWORD PTR [rdi+1744]
	xor rax, r12
	or rdx, rax
	mov rax, QWORD PTR [rdi+1752]
	xor rax, r13
	or rdx, rax
	mov rax, QWORD PTR [rdi+1760]
	xor rax, r14
	or rdx, rax
	mov rax, QWORD PTR [rdi+1688]
	or rax, rdx
	mov QWORD PTR [rdi+1688], rax
	mov rdx, QWORD PTR [rdi+1688]
	cmp rdx, 1
	mov edx, 0
	adc rdx, 0
	mov rax, rdx
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.cfi_endproc
	.p2align 6
