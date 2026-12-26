// The functions of `src/internal/vg_ffdh_exp_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_exp_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rdi+48]
	xor rax, 32
	mov rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdx+168]
	cmp rdx, 257
	sbb rcx, rcx
	add rcx, 1
	or rax, rcx
	je 20f
	mov rax, QWORD PTR [rdi+48]
	xor rax, 48
	mov rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdx+168]
	cmp rdx, 385
	sbb rcx, rcx
	add rcx, 1
	or rax, rcx
	je 22f
	mov rax, QWORD PTR [rdi+48]
	xor rax, 64
	mov rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdx+168]
	cmp rdx, 513
	sbb rcx, rcx
	add rcx, 1
	or rax, rcx
	je 24f
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+160]
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rax+168]
	mov QWORD PTR [rdi+144], rdx
	xor edx, edx
	mov QWORD PTR [rdi+152], rdx
	mov rax, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+200], rax
	mov QWORD PTR [rdi+208], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
26:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 26b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+96]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
27:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 27b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+96]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
28:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 28b
	mov eax, 14
	mov QWORD PTR [rdi+160], rax
29:
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
210:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 210b
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 29b
211:
	mov rax, QWORD PTR [rdi+136]
	mov rcx, QWORD PTR [rdi+152]
	movzx eax, BYTE PTR [rax+rcx*1]
	mov QWORD PTR [rdi+168], rax
	mov eax, 2
	mov QWORD PTR [rdi+160], rax
212:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov rdx, QWORD PTR [rdi+168]
	mov rax, rdx
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	mov QWORD PTR [rdi+168], rax
	shr rdx, 4
	and rdx, 15
	mov QWORD PTR [rdi+216], rdx
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [rdi+208], rax
	xor eax, eax
	mov QWORD PTR [rdi+224], rax
	call {vg_bignum_tab_select}
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 212b
	mov rax, QWORD PTR [rdi+152]
	add rax, 1
	mov QWORD PTR [rdi+152], rax
	cmp rax, QWORD PTR [rdi+144]
	jne 211b
	jmp 25f
24:
	mov r8, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdx+168]
	add rcx, rcx
	mov edx, 1024
	sub rdx, rcx
	mov rax, rdi
	add rax, 4480
	mov QWORD PTR [rdi+232], rax
	mov QWORD PTR [rax+14664], rdx
	mov QWORD PTR [rax+14672], r8
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
213:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 213b
	mov ecx, 128
	mov QWORD PTR [rdi+240], rcx
214:
	mov rbx, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor r15d, r15d
	xor r14d, r14d
215:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [r8+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 215b
	xor eax, eax
	add r15, r15
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	xor r15d, r15d
	xor r14d, r14d
216:
	add r15, r15
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 216b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	sbb rax, 0
	sbb r15, r15
	xor r14d, r14d
217:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, r15
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 217b
	mov rcx, QWORD PTR [rdi+240]
	sub rcx, 1
	mov QWORD PTR [rdi+240], rcx
	jne 214b
	mov r8d, 5
218:
	cmp r8, 5
	je 219f
	cmp r8, 4
	je 221f
	cmp r8, 3
	je 223f
	cmp r8, 2
	je 225f
	mov rsi, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+232]
	add r11, 14016
	movabs r12, 4503599627370495
	jmp 226f
225:
	mov rsi, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+232]
	add r11, 672
	movabs r12, 4503599627370495
226:
	jmp 224f
223:
	mov rsi, QWORD PTR [rdi+96]
	mov r11, QWORD PTR [rdi+232]
	add r11, 1312
	movabs r12, 4503599627370495
224:
	jmp 222f
221:
	mov rsi, QWORD PTR [rdi+104]
	mov r11, QWORD PTR [rdi+232]
	add r11, 13344
	movabs r12, 4503599627370495
222:
	jmp 220f
219:
	mov rsi, QWORD PTR [rdi+64]
	mov r11, QWORD PTR [rdi+232]
	add r11, 0
	movabs r12, 4503599627370495
220:
	call {vg_ifma_to52_4096}
	sub r8, 1
	jne 218b
	mov r11, QWORD PTR [rdi+232]
	add r11, 0
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [r11+640], rax
	mov QWORD PTR [r11+648], rax
	mov QWORD PTR [r11+656], rax
	mov QWORD PTR [r11+664], rax
	xor eax, eax
	mov QWORD PTR [r11+12832], rax
	mov QWORD PTR [r11+12840], rax
	mov QWORD PTR [r11+12848], rax
	mov QWORD PTR [r11+12856], rax
	mov QWORD PTR [r11+12864], rax
	mov QWORD PTR [r11+12872], rax
	mov QWORD PTR [r11+12880], rax
	mov QWORD PTR [r11+12888], rax
	mov QWORD PTR [r11+12896], rax
	mov QWORD PTR [r11+12904], rax
	mov QWORD PTR [r11+12912], rax
	mov QWORD PTR [r11+12920], rax
	mov QWORD PTR [r11+12928], rax
	mov QWORD PTR [r11+12936], rax
	mov QWORD PTR [r11+12944], rax
	mov QWORD PTR [r11+12952], rax
	mov QWORD PTR [r11+12960], rax
	mov QWORD PTR [r11+12968], rax
	mov QWORD PTR [r11+12976], rax
	mov QWORD PTR [r11+12984], rax
	mov QWORD PTR [r11+12992], rax
	mov QWORD PTR [r11+13000], rax
	mov QWORD PTR [r11+13008], rax
	mov QWORD PTR [r11+13016], rax
	mov QWORD PTR [r11+13024], rax
	mov QWORD PTR [r11+13032], rax
	mov QWORD PTR [r11+13040], rax
	mov QWORD PTR [r11+13048], rax
	mov QWORD PTR [r11+13056], rax
	mov QWORD PTR [r11+13064], rax
	mov QWORD PTR [r11+13072], rax
	mov QWORD PTR [r11+13080], rax
	mov QWORD PTR [r11+13088], rax
	mov QWORD PTR [r11+13096], rax
	mov QWORD PTR [r11+13104], rax
	mov QWORD PTR [r11+13112], rax
	mov QWORD PTR [r11+13120], rax
	mov QWORD PTR [r11+13128], rax
	mov QWORD PTR [r11+13136], rax
	mov QWORD PTR [r11+13144], rax
	mov QWORD PTR [r11+13152], rax
	mov QWORD PTR [r11+13160], rax
	mov QWORD PTR [r11+13168], rax
	mov QWORD PTR [r11+13176], rax
	mov QWORD PTR [r11+13184], rax
	mov QWORD PTR [r11+13192], rax
	mov QWORD PTR [r11+13200], rax
	mov QWORD PTR [r11+13208], rax
	mov QWORD PTR [r11+13216], rax
	mov QWORD PTR [r11+13224], rax
	mov QWORD PTR [r11+13232], rax
	mov QWORD PTR [r11+13240], rax
	mov QWORD PTR [r11+13248], rax
	mov QWORD PTR [r11+13256], rax
	mov QWORD PTR [r11+13264], rax
	mov QWORD PTR [r11+13272], rax
	mov QWORD PTR [r11+13280], rax
	mov QWORD PTR [r11+13288], rax
	mov QWORD PTR [r11+13296], rax
	mov QWORD PTR [r11+13304], rax
	mov QWORD PTR [r11+13312], rax
	mov QWORD PTR [r11+13320], rax
	mov QWORD PTR [r11+13328], rax
	mov QWORD PTR [r11+13336], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+160]
	mov rcx, QWORD PTR [rax+168]
	add r11, 13344
	sub r11, rcx
227:
	movzx eax, BYTE PTR [rsi]
	mov BYTE PTR [r11], al
	add rsi, 1
	add r11, 1
	sub rcx, 1
	jne 227b
	mov rbx, QWORD PTR [rdi+232]
	mov r14, QWORD PTR [rbx+14664]
	mov r13d, 2592
228:
	cmp r13, 3872
	jb 229f
	mov r8, rbx
	add r8, r13
	sub r8, 640
	mov r9, rbx
	add r9, 1312
	mov r11, rbx
	add r11, r13
	jmp 230f
229:
	mov r8, rbx
	add r8, r13
	sub r8, 1920
	mov r9, rbx
	add r9, 13344
	mov r11, r8
230:
	call {vg_ifma_mont_mul_4096}
	cmp r13, 3232
	je 231f
	jmp 232f
231:
	vmovdqu64 ymm0, YMMWORD PTR [rbx+672]
	vmovdqu64 YMMWORD PTR [rbx+2592], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+704]
	vmovdqu64 YMMWORD PTR [rbx+2624], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+736]
	vmovdqu64 YMMWORD PTR [rbx+2656], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+768]
	vmovdqu64 YMMWORD PTR [rbx+2688], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+800]
	vmovdqu64 YMMWORD PTR [rbx+2720], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+832]
	vmovdqu64 YMMWORD PTR [rbx+2752], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+864]
	vmovdqu64 YMMWORD PTR [rbx+2784], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+896]
	vmovdqu64 YMMWORD PTR [rbx+2816], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+928]
	vmovdqu64 YMMWORD PTR [rbx+2848], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+960]
	vmovdqu64 YMMWORD PTR [rbx+2880], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+992]
	vmovdqu64 YMMWORD PTR [rbx+2912], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1024]
	vmovdqu64 YMMWORD PTR [rbx+2944], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1056]
	vmovdqu64 YMMWORD PTR [rbx+2976], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1088]
	vmovdqu64 YMMWORD PTR [rbx+3008], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1120]
	vmovdqu64 YMMWORD PTR [rbx+3040], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1152]
	vmovdqu64 YMMWORD PTR [rbx+3072], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1184]
	vmovdqu64 YMMWORD PTR [rbx+3104], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1216]
	vmovdqu64 YMMWORD PTR [rbx+3136], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1248]
	vmovdqu64 YMMWORD PTR [rbx+3168], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1280]
	vmovdqu64 YMMWORD PTR [rbx+3200], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1312]
	vmovdqu64 YMMWORD PTR [rbx+3232], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1344]
	vmovdqu64 YMMWORD PTR [rbx+3264], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1376]
	vmovdqu64 YMMWORD PTR [rbx+3296], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1408]
	vmovdqu64 YMMWORD PTR [rbx+3328], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1440]
	vmovdqu64 YMMWORD PTR [rbx+3360], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1472]
	vmovdqu64 YMMWORD PTR [rbx+3392], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1504]
	vmovdqu64 YMMWORD PTR [rbx+3424], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1536]
	vmovdqu64 YMMWORD PTR [rbx+3456], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1568]
	vmovdqu64 YMMWORD PTR [rbx+3488], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1600]
	vmovdqu64 YMMWORD PTR [rbx+3520], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1632]
	vmovdqu64 YMMWORD PTR [rbx+3552], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1664]
	vmovdqu64 YMMWORD PTR [rbx+3584], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1696]
	vmovdqu64 YMMWORD PTR [rbx+3616], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1728]
	vmovdqu64 YMMWORD PTR [rbx+3648], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1760]
	vmovdqu64 YMMWORD PTR [rbx+3680], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1792]
	vmovdqu64 YMMWORD PTR [rbx+3712], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1824]
	vmovdqu64 YMMWORD PTR [rbx+3744], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1856]
	vmovdqu64 YMMWORD PTR [rbx+3776], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1888]
	vmovdqu64 YMMWORD PTR [rbx+3808], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1920]
	vmovdqu64 YMMWORD PTR [rbx+3840], ymm0
232:
	add r13, 640
	cmp r13, 12832
	jne 228b
	mov r13, r14
233:
	cmp r13, 1024
	je 234f
	mov r8, r13
	shr r8, 1
	mov rdx, r13
	and rdx, 1
	sub rdx, 1
	movzx eax, BYTE PTR [rbx+r8*1+12832]
	mov rcx, rax
	shr rcx, 4
	and rax, 15
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [rbx+13984], rax
	mov r8, rbx
	add r8, 2592
	mov rdx, QWORD PTR [rbx+13984]
	xor ecx, ecx
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm8, ymm8, ymm8
	vpxorq ymm9, ymm9, ymm9
	vpxorq ymm10, ymm10, ymm10
	vpxorq ymm11, ymm11, ymm11
	vpxorq ymm12, ymm12, ymm12
	vpxorq ymm13, ymm13, ymm13
	vpxorq ymm14, ymm14, ymm14
	vpxorq ymm15, ymm15, ymm15
	vpxorq ymm16, ymm16, ymm16
	vpxorq ymm17, ymm17, ymm17
	vpxorq ymm18, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
236:
	mov rax, rcx
	xor rax, rdx
	cmp rax, 1
	sbb rax, rax
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vmovdqu64 ymm21, YMMWORD PTR [r8]
	vpternlogq ymm0, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+32]
	vpternlogq ymm1, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+64]
	vpternlogq ymm2, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+96]
	vpternlogq ymm3, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+128]
	vpternlogq ymm4, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+160]
	vpternlogq ymm5, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+192]
	vpternlogq ymm6, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+224]
	vpternlogq ymm7, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+256]
	vpternlogq ymm8, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+288]
	vpternlogq ymm9, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+320]
	vpternlogq ymm10, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+352]
	vpternlogq ymm11, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+384]
	vpternlogq ymm12, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+416]
	vpternlogq ymm13, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+448]
	vpternlogq ymm14, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+480]
	vpternlogq ymm15, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+512]
	vpternlogq ymm16, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+544]
	vpternlogq ymm17, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+576]
	vpternlogq ymm18, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [r8+608]
	vpternlogq ymm19, ymm21, ymm20, 248
	add r8, 640
	add rcx, 1
	cmp rcx, 16
	jne 236b
	vmovdqu64 YMMWORD PTR [rbx+1952], ymm0
	vmovdqu64 YMMWORD PTR [rbx+1984], ymm1
	vmovdqu64 YMMWORD PTR [rbx+2016], ymm2
	vmovdqu64 YMMWORD PTR [rbx+2048], ymm3
	vmovdqu64 YMMWORD PTR [rbx+2080], ymm4
	vmovdqu64 YMMWORD PTR [rbx+2112], ymm5
	vmovdqu64 YMMWORD PTR [rbx+2144], ymm6
	vmovdqu64 YMMWORD PTR [rbx+2176], ymm7
	vmovdqu64 YMMWORD PTR [rbx+2208], ymm8
	vmovdqu64 YMMWORD PTR [rbx+2240], ymm9
	vmovdqu64 YMMWORD PTR [rbx+2272], ymm10
	vmovdqu64 YMMWORD PTR [rbx+2304], ymm11
	vmovdqu64 YMMWORD PTR [rbx+2336], ymm12
	vmovdqu64 YMMWORD PTR [rbx+2368], ymm13
	vmovdqu64 YMMWORD PTR [rbx+2400], ymm14
	vmovdqu64 YMMWORD PTR [rbx+2432], ymm15
	vmovdqu64 YMMWORD PTR [rbx+2464], ymm16
	vmovdqu64 YMMWORD PTR [rbx+2496], ymm17
	vmovdqu64 YMMWORD PTR [rbx+2528], ymm18
	vmovdqu64 YMMWORD PTR [rbx+2560], ymm19
	mov r15d, 5
	jmp 235f
234:
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14016]
	vmovdqu64 YMMWORD PTR [rbx+1952], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14048]
	vmovdqu64 YMMWORD PTR [rbx+1984], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14080]
	vmovdqu64 YMMWORD PTR [rbx+2016], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14112]
	vmovdqu64 YMMWORD PTR [rbx+2048], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14144]
	vmovdqu64 YMMWORD PTR [rbx+2080], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14176]
	vmovdqu64 YMMWORD PTR [rbx+2112], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14208]
	vmovdqu64 YMMWORD PTR [rbx+2144], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14240]
	vmovdqu64 YMMWORD PTR [rbx+2176], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14272]
	vmovdqu64 YMMWORD PTR [rbx+2208], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14304]
	vmovdqu64 YMMWORD PTR [rbx+2240], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14336]
	vmovdqu64 YMMWORD PTR [rbx+2272], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14368]
	vmovdqu64 YMMWORD PTR [rbx+2304], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14400]
	vmovdqu64 YMMWORD PTR [rbx+2336], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14432]
	vmovdqu64 YMMWORD PTR [rbx+2368], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14464]
	vmovdqu64 YMMWORD PTR [rbx+2400], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14496]
	vmovdqu64 YMMWORD PTR [rbx+2432], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14528]
	vmovdqu64 YMMWORD PTR [rbx+2464], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14560]
	vmovdqu64 YMMWORD PTR [rbx+2496], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14592]
	vmovdqu64 YMMWORD PTR [rbx+2528], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+14624]
	vmovdqu64 YMMWORD PTR [rbx+2560], ymm0
	mov r15d, 1
235:
237:
	cmp r15, 1
	je 238f
	mov r8, rbx
	add r8, 672
	mov r9, rbx
	add r9, 672
	mov r11, rbx
	add r11, 672
	jmp 239f
238:
	mov r8, rbx
	add r8, 672
	mov r9, rbx
	add r9, 1952
	mov r11, rbx
	add r11, 672
239:
	call {vg_ifma_mont_mul_4096}
	sub r15, 1
	jne 237b
	add r13, 1
	cmp r13, 1025
	jne 233b
	vzeroupper
	call {vg_ffdh_ifma_to64_4096}
	xor r15d, r15d
	xor r14d, r14d
240:
	add r15, r15
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 240b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	sbb rax, 0
	sbb r15, r15
	xor r14d, r14d
241:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, r15
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 241b
	mov rax, QWORD PTR [rdi+232]
	mov rcx, QWORD PTR [rax+14672]
	mov QWORD PTR [rdi+240], rcx
25:
	jmp 23f
22:
	mov r8, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdx+168]
	add rcx, rcx
	mov edx, 768
	sub rdx, rcx
	mov rax, rdi
	add rax, 3456
	mov QWORD PTR [rdi+232], rax
	mov QWORD PTR [rax+11016], rdx
	mov QWORD PTR [rax+11024], r8
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
242:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 242b
	mov ecx, 96
	mov QWORD PTR [rdi+240], rcx
243:
	mov rbx, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor r15d, r15d
	xor r14d, r14d
244:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [r8+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 244b
	xor eax, eax
	add r15, r15
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	xor r15d, r15d
	xor r14d, r14d
245:
	add r15, r15
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 245b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	sbb rax, 0
	sbb r15, r15
	xor r14d, r14d
246:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, r15
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 246b
	mov rcx, QWORD PTR [rdi+240]
	sub rcx, 1
	mov QWORD PTR [rdi+240], rcx
	jne 243b
	mov r8d, 5
247:
	cmp r8, 5
	je 248f
	cmp r8, 4
	je 250f
	cmp r8, 3
	je 252f
	cmp r8, 2
	je 254f
	mov rsi, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+232]
	add r11, 10528
	movabs r12, 4503599627370495
	jmp 255f
254:
	mov rsi, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+232]
	add r11, 512
	movabs r12, 4503599627370495
255:
	jmp 253f
252:
	mov rsi, QWORD PTR [rdi+96]
	mov r11, QWORD PTR [rdi+232]
	add r11, 992
	movabs r12, 4503599627370495
253:
	jmp 251f
250:
	mov rsi, QWORD PTR [rdi+104]
	mov r11, QWORD PTR [rdi+232]
	add r11, 10016
	movabs r12, 4503599627370495
251:
	jmp 249f
248:
	mov rsi, QWORD PTR [rdi+64]
	mov r11, QWORD PTR [rdi+232]
	add r11, 0
	movabs r12, 4503599627370495
249:
	call {vg_ifma_to52_3072}
	sub r8, 1
	jne 247b
	mov r11, QWORD PTR [rdi+232]
	add r11, 0
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [r11+480], rax
	mov QWORD PTR [r11+488], rax
	mov QWORD PTR [r11+496], rax
	mov QWORD PTR [r11+504], rax
	xor eax, eax
	mov QWORD PTR [r11+9632], rax
	mov QWORD PTR [r11+9640], rax
	mov QWORD PTR [r11+9648], rax
	mov QWORD PTR [r11+9656], rax
	mov QWORD PTR [r11+9664], rax
	mov QWORD PTR [r11+9672], rax
	mov QWORD PTR [r11+9680], rax
	mov QWORD PTR [r11+9688], rax
	mov QWORD PTR [r11+9696], rax
	mov QWORD PTR [r11+9704], rax
	mov QWORD PTR [r11+9712], rax
	mov QWORD PTR [r11+9720], rax
	mov QWORD PTR [r11+9728], rax
	mov QWORD PTR [r11+9736], rax
	mov QWORD PTR [r11+9744], rax
	mov QWORD PTR [r11+9752], rax
	mov QWORD PTR [r11+9760], rax
	mov QWORD PTR [r11+9768], rax
	mov QWORD PTR [r11+9776], rax
	mov QWORD PTR [r11+9784], rax
	mov QWORD PTR [r11+9792], rax
	mov QWORD PTR [r11+9800], rax
	mov QWORD PTR [r11+9808], rax
	mov QWORD PTR [r11+9816], rax
	mov QWORD PTR [r11+9824], rax
	mov QWORD PTR [r11+9832], rax
	mov QWORD PTR [r11+9840], rax
	mov QWORD PTR [r11+9848], rax
	mov QWORD PTR [r11+9856], rax
	mov QWORD PTR [r11+9864], rax
	mov QWORD PTR [r11+9872], rax
	mov QWORD PTR [r11+9880], rax
	mov QWORD PTR [r11+9888], rax
	mov QWORD PTR [r11+9896], rax
	mov QWORD PTR [r11+9904], rax
	mov QWORD PTR [r11+9912], rax
	mov QWORD PTR [r11+9920], rax
	mov QWORD PTR [r11+9928], rax
	mov QWORD PTR [r11+9936], rax
	mov QWORD PTR [r11+9944], rax
	mov QWORD PTR [r11+9952], rax
	mov QWORD PTR [r11+9960], rax
	mov QWORD PTR [r11+9968], rax
	mov QWORD PTR [r11+9976], rax
	mov QWORD PTR [r11+9984], rax
	mov QWORD PTR [r11+9992], rax
	mov QWORD PTR [r11+10000], rax
	mov QWORD PTR [r11+10008], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+160]
	mov rcx, QWORD PTR [rax+168]
	add r11, 10016
	sub r11, rcx
256:
	movzx eax, BYTE PTR [rsi]
	mov BYTE PTR [r11], al
	add rsi, 1
	add r11, 1
	sub rcx, 1
	jne 256b
	mov rbx, QWORD PTR [rdi+232]
	mov r14, QWORD PTR [rbx+11016]
	mov r13d, 1952
257:
	cmp r13, 2912
	jb 258f
	mov r8, rbx
	add r8, r13
	sub r8, 480
	mov r9, rbx
	add r9, 992
	mov r11, rbx
	add r11, r13
	jmp 259f
258:
	mov r8, rbx
	add r8, r13
	sub r8, 1440
	mov r9, rbx
	add r9, 10016
	mov r11, r8
259:
	call {vg_ifma_mont_mul_3072}
	cmp r13, 2432
	je 260f
	jmp 261f
260:
	vmovdqu64 ymm0, YMMWORD PTR [rbx+512]
	vmovdqu64 YMMWORD PTR [rbx+1952], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+544]
	vmovdqu64 YMMWORD PTR [rbx+1984], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+576]
	vmovdqu64 YMMWORD PTR [rbx+2016], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+608]
	vmovdqu64 YMMWORD PTR [rbx+2048], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+640]
	vmovdqu64 YMMWORD PTR [rbx+2080], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+672]
	vmovdqu64 YMMWORD PTR [rbx+2112], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+704]
	vmovdqu64 YMMWORD PTR [rbx+2144], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+736]
	vmovdqu64 YMMWORD PTR [rbx+2176], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+768]
	vmovdqu64 YMMWORD PTR [rbx+2208], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+800]
	vmovdqu64 YMMWORD PTR [rbx+2240], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+832]
	vmovdqu64 YMMWORD PTR [rbx+2272], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+864]
	vmovdqu64 YMMWORD PTR [rbx+2304], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+896]
	vmovdqu64 YMMWORD PTR [rbx+2336], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+928]
	vmovdqu64 YMMWORD PTR [rbx+2368], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+960]
	vmovdqu64 YMMWORD PTR [rbx+2400], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+992]
	vmovdqu64 YMMWORD PTR [rbx+2432], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1024]
	vmovdqu64 YMMWORD PTR [rbx+2464], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1056]
	vmovdqu64 YMMWORD PTR [rbx+2496], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1088]
	vmovdqu64 YMMWORD PTR [rbx+2528], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1120]
	vmovdqu64 YMMWORD PTR [rbx+2560], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1152]
	vmovdqu64 YMMWORD PTR [rbx+2592], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1184]
	vmovdqu64 YMMWORD PTR [rbx+2624], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1216]
	vmovdqu64 YMMWORD PTR [rbx+2656], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1248]
	vmovdqu64 YMMWORD PTR [rbx+2688], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1280]
	vmovdqu64 YMMWORD PTR [rbx+2720], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1312]
	vmovdqu64 YMMWORD PTR [rbx+2752], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1344]
	vmovdqu64 YMMWORD PTR [rbx+2784], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1376]
	vmovdqu64 YMMWORD PTR [rbx+2816], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1408]
	vmovdqu64 YMMWORD PTR [rbx+2848], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1440]
	vmovdqu64 YMMWORD PTR [rbx+2880], ymm0
261:
	add r13, 480
	cmp r13, 9632
	jne 257b
	mov r13, r14
262:
	cmp r13, 768
	je 263f
	mov r8, r13
	shr r8, 1
	mov rdx, r13
	and rdx, 1
	sub rdx, 1
	movzx eax, BYTE PTR [rbx+r8*1+9632]
	mov rcx, rax
	shr rcx, 4
	and rax, 15
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [rbx+10496], rax
	mov r8, rbx
	add r8, 1952
	mov rdx, QWORD PTR [rbx+10496]
	xor ecx, ecx
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm8, ymm8, ymm8
	vpxorq ymm9, ymm9, ymm9
	vpxorq ymm10, ymm10, ymm10
	vpxorq ymm11, ymm11, ymm11
	vpxorq ymm12, ymm12, ymm12
	vpxorq ymm13, ymm13, ymm13
	vpxorq ymm14, ymm14, ymm14
265:
	mov rax, rcx
	xor rax, rdx
	cmp rax, 1
	sbb rax, rax
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vmovdqu64 ymm16, YMMWORD PTR [r8]
	vpternlogq ymm0, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+32]
	vpternlogq ymm1, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+64]
	vpternlogq ymm2, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+96]
	vpternlogq ymm3, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+128]
	vpternlogq ymm4, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+160]
	vpternlogq ymm5, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+192]
	vpternlogq ymm6, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+224]
	vpternlogq ymm7, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+256]
	vpternlogq ymm8, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+288]
	vpternlogq ymm9, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+320]
	vpternlogq ymm10, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+352]
	vpternlogq ymm11, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+384]
	vpternlogq ymm12, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+416]
	vpternlogq ymm13, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [r8+448]
	vpternlogq ymm14, ymm16, ymm15, 248
	add r8, 480
	add rcx, 1
	cmp rcx, 16
	jne 265b
	vmovdqu64 YMMWORD PTR [rbx+1472], ymm0
	vmovdqu64 YMMWORD PTR [rbx+1504], ymm1
	vmovdqu64 YMMWORD PTR [rbx+1536], ymm2
	vmovdqu64 YMMWORD PTR [rbx+1568], ymm3
	vmovdqu64 YMMWORD PTR [rbx+1600], ymm4
	vmovdqu64 YMMWORD PTR [rbx+1632], ymm5
	vmovdqu64 YMMWORD PTR [rbx+1664], ymm6
	vmovdqu64 YMMWORD PTR [rbx+1696], ymm7
	vmovdqu64 YMMWORD PTR [rbx+1728], ymm8
	vmovdqu64 YMMWORD PTR [rbx+1760], ymm9
	vmovdqu64 YMMWORD PTR [rbx+1792], ymm10
	vmovdqu64 YMMWORD PTR [rbx+1824], ymm11
	vmovdqu64 YMMWORD PTR [rbx+1856], ymm12
	vmovdqu64 YMMWORD PTR [rbx+1888], ymm13
	vmovdqu64 YMMWORD PTR [rbx+1920], ymm14
	mov r15d, 5
	jmp 264f
263:
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10528]
	vmovdqu64 YMMWORD PTR [rbx+1472], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10560]
	vmovdqu64 YMMWORD PTR [rbx+1504], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10592]
	vmovdqu64 YMMWORD PTR [rbx+1536], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10624]
	vmovdqu64 YMMWORD PTR [rbx+1568], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10656]
	vmovdqu64 YMMWORD PTR [rbx+1600], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10688]
	vmovdqu64 YMMWORD PTR [rbx+1632], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10720]
	vmovdqu64 YMMWORD PTR [rbx+1664], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10752]
	vmovdqu64 YMMWORD PTR [rbx+1696], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10784]
	vmovdqu64 YMMWORD PTR [rbx+1728], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10816]
	vmovdqu64 YMMWORD PTR [rbx+1760], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10848]
	vmovdqu64 YMMWORD PTR [rbx+1792], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10880]
	vmovdqu64 YMMWORD PTR [rbx+1824], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10912]
	vmovdqu64 YMMWORD PTR [rbx+1856], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10944]
	vmovdqu64 YMMWORD PTR [rbx+1888], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+10976]
	vmovdqu64 YMMWORD PTR [rbx+1920], ymm0
	mov r15d, 1
264:
266:
	cmp r15, 1
	je 267f
	mov r8, rbx
	add r8, 512
	mov r9, rbx
	add r9, 512
	mov r11, rbx
	add r11, 512
	jmp 268f
267:
	mov r8, rbx
	add r8, 512
	mov r9, rbx
	add r9, 1472
	mov r11, rbx
	add r11, 512
268:
	call {vg_ifma_mont_mul_3072}
	sub r15, 1
	jne 266b
	add r13, 1
	cmp r13, 769
	jne 262b
	vzeroupper
	call {vg_ffdh_ifma_to64_3072}
	xor r15d, r15d
	xor r14d, r14d
269:
	add r15, r15
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 269b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	sbb rax, 0
	sbb r15, r15
	xor r14d, r14d
270:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, r15
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 270b
	mov rax, QWORD PTR [rdi+232]
	mov rcx, QWORD PTR [rax+11024]
	mov QWORD PTR [rdi+240], rcx
23:
	jmp 21f
20:
	mov r8, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdx+168]
	add rcx, rcx
	mov edx, 512
	sub rdx, rcx
	mov rax, rdi
	add rax, 2432
	mov QWORD PTR [rdi+232], rax
	mov QWORD PTR [rax+7368], rdx
	mov QWORD PTR [rax+7376], r8
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
271:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 271b
	mov ecx, 64
	mov QWORD PTR [rdi+240], rcx
272:
	mov rbx, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor r15d, r15d
	xor r14d, r14d
273:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [r8+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 273b
	xor eax, eax
	add r15, r15
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	xor r15d, r15d
	xor r14d, r14d
274:
	add r15, r15
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 274b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	sbb rax, 0
	sbb r15, r15
	xor r14d, r14d
275:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, r15
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 275b
	mov rcx, QWORD PTR [rdi+240]
	sub rcx, 1
	mov QWORD PTR [rdi+240], rcx
	jne 272b
	mov r8d, 5
276:
	cmp r8, 5
	je 277f
	cmp r8, 4
	je 279f
	cmp r8, 3
	je 281f
	cmp r8, 2
	je 283f
	mov rsi, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+232]
	add r11, 7040
	movabs r12, 4503599627370495
	jmp 284f
283:
	mov rsi, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+232]
	add r11, 352
	movabs r12, 4503599627370495
284:
	jmp 282f
281:
	mov rsi, QWORD PTR [rdi+96]
	mov r11, QWORD PTR [rdi+232]
	add r11, 672
	movabs r12, 4503599627370495
282:
	jmp 280f
279:
	mov rsi, QWORD PTR [rdi+104]
	mov r11, QWORD PTR [rdi+232]
	add r11, 6688
	movabs r12, 4503599627370495
280:
	jmp 278f
277:
	mov rsi, QWORD PTR [rdi+64]
	mov r11, QWORD PTR [rdi+232]
	add r11, 0
	movabs r12, 4503599627370495
278:
	call {vg_ifma_to52_2048}
	sub r8, 1
	jne 276b
	mov r11, QWORD PTR [rdi+232]
	add r11, 0
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [r11+320], rax
	mov QWORD PTR [r11+328], rax
	mov QWORD PTR [r11+336], rax
	mov QWORD PTR [r11+344], rax
	xor eax, eax
	mov QWORD PTR [r11+6432], rax
	mov QWORD PTR [r11+6440], rax
	mov QWORD PTR [r11+6448], rax
	mov QWORD PTR [r11+6456], rax
	mov QWORD PTR [r11+6464], rax
	mov QWORD PTR [r11+6472], rax
	mov QWORD PTR [r11+6480], rax
	mov QWORD PTR [r11+6488], rax
	mov QWORD PTR [r11+6496], rax
	mov QWORD PTR [r11+6504], rax
	mov QWORD PTR [r11+6512], rax
	mov QWORD PTR [r11+6520], rax
	mov QWORD PTR [r11+6528], rax
	mov QWORD PTR [r11+6536], rax
	mov QWORD PTR [r11+6544], rax
	mov QWORD PTR [r11+6552], rax
	mov QWORD PTR [r11+6560], rax
	mov QWORD PTR [r11+6568], rax
	mov QWORD PTR [r11+6576], rax
	mov QWORD PTR [r11+6584], rax
	mov QWORD PTR [r11+6592], rax
	mov QWORD PTR [r11+6600], rax
	mov QWORD PTR [r11+6608], rax
	mov QWORD PTR [r11+6616], rax
	mov QWORD PTR [r11+6624], rax
	mov QWORD PTR [r11+6632], rax
	mov QWORD PTR [r11+6640], rax
	mov QWORD PTR [r11+6648], rax
	mov QWORD PTR [r11+6656], rax
	mov QWORD PTR [r11+6664], rax
	mov QWORD PTR [r11+6672], rax
	mov QWORD PTR [r11+6680], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+160]
	mov rcx, QWORD PTR [rax+168]
	add r11, 6688
	sub r11, rcx
285:
	movzx eax, BYTE PTR [rsi]
	mov BYTE PTR [r11], al
	add rsi, 1
	add r11, 1
	sub rcx, 1
	jne 285b
	mov rbx, QWORD PTR [rdi+232]
	mov r14, QWORD PTR [rbx+7368]
	mov r13d, 1312
286:
	cmp r13, 1952
	jb 287f
	mov r8, rbx
	add r8, r13
	sub r8, 320
	mov r9, rbx
	add r9, 672
	mov r11, rbx
	add r11, r13
	jmp 288f
287:
	mov r8, rbx
	add r8, r13
	sub r8, 960
	mov r9, rbx
	add r9, 6688
	mov r11, r8
288:
	call {vg_ifma_mont_mul_2048}
	cmp r13, 1632
	je 289f
	jmp 290f
289:
	vmovdqu64 ymm0, YMMWORD PTR [rbx+352]
	vmovdqu64 YMMWORD PTR [rbx+1312], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+384]
	vmovdqu64 YMMWORD PTR [rbx+1344], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+416]
	vmovdqu64 YMMWORD PTR [rbx+1376], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+448]
	vmovdqu64 YMMWORD PTR [rbx+1408], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+480]
	vmovdqu64 YMMWORD PTR [rbx+1440], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+512]
	vmovdqu64 YMMWORD PTR [rbx+1472], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+544]
	vmovdqu64 YMMWORD PTR [rbx+1504], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+576]
	vmovdqu64 YMMWORD PTR [rbx+1536], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+608]
	vmovdqu64 YMMWORD PTR [rbx+1568], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+640]
	vmovdqu64 YMMWORD PTR [rbx+1600], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+672]
	vmovdqu64 YMMWORD PTR [rbx+1632], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+704]
	vmovdqu64 YMMWORD PTR [rbx+1664], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+736]
	vmovdqu64 YMMWORD PTR [rbx+1696], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+768]
	vmovdqu64 YMMWORD PTR [rbx+1728], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+800]
	vmovdqu64 YMMWORD PTR [rbx+1760], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+832]
	vmovdqu64 YMMWORD PTR [rbx+1792], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+864]
	vmovdqu64 YMMWORD PTR [rbx+1824], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+896]
	vmovdqu64 YMMWORD PTR [rbx+1856], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+928]
	vmovdqu64 YMMWORD PTR [rbx+1888], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+960]
	vmovdqu64 YMMWORD PTR [rbx+1920], ymm0
290:
	add r13, 320
	cmp r13, 6432
	jne 286b
	mov r13, r14
291:
	cmp r13, 512
	je 292f
	mov r8, r13
	shr r8, 1
	mov rdx, r13
	and rdx, 1
	sub rdx, 1
	movzx eax, BYTE PTR [rbx+r8*1+6432]
	mov rcx, rax
	shr rcx, 4
	and rax, 15
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [rbx+7008], rax
	mov r8, rbx
	add r8, 1312
	mov rdx, QWORD PTR [rbx+7008]
	xor ecx, ecx
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm8, ymm8, ymm8
	vpxorq ymm9, ymm9, ymm9
294:
	mov rax, rcx
	xor rax, rdx
	cmp rax, 1
	sbb rax, rax
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vmovdqu64 ymm11, YMMWORD PTR [r8]
	vpternlogq ymm0, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [r8+32]
	vpternlogq ymm1, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [r8+64]
	vpternlogq ymm2, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [r8+96]
	vpternlogq ymm3, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [r8+128]
	vpternlogq ymm4, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [r8+160]
	vpternlogq ymm5, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [r8+192]
	vpternlogq ymm6, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [r8+224]
	vpternlogq ymm7, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [r8+256]
	vpternlogq ymm8, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [r8+288]
	vpternlogq ymm9, ymm11, ymm10, 248
	add r8, 320
	add rcx, 1
	cmp rcx, 16
	jne 294b
	vmovdqu64 YMMWORD PTR [rbx+992], ymm0
	vmovdqu64 YMMWORD PTR [rbx+1024], ymm1
	vmovdqu64 YMMWORD PTR [rbx+1056], ymm2
	vmovdqu64 YMMWORD PTR [rbx+1088], ymm3
	vmovdqu64 YMMWORD PTR [rbx+1120], ymm4
	vmovdqu64 YMMWORD PTR [rbx+1152], ymm5
	vmovdqu64 YMMWORD PTR [rbx+1184], ymm6
	vmovdqu64 YMMWORD PTR [rbx+1216], ymm7
	vmovdqu64 YMMWORD PTR [rbx+1248], ymm8
	vmovdqu64 YMMWORD PTR [rbx+1280], ymm9
	mov r15d, 5
	jmp 293f
292:
	vmovdqu64 ymm0, YMMWORD PTR [rbx+7040]
	vmovdqu64 YMMWORD PTR [rbx+992], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+7072]
	vmovdqu64 YMMWORD PTR [rbx+1024], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+7104]
	vmovdqu64 YMMWORD PTR [rbx+1056], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+7136]
	vmovdqu64 YMMWORD PTR [rbx+1088], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+7168]
	vmovdqu64 YMMWORD PTR [rbx+1120], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+7200]
	vmovdqu64 YMMWORD PTR [rbx+1152], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+7232]
	vmovdqu64 YMMWORD PTR [rbx+1184], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+7264]
	vmovdqu64 YMMWORD PTR [rbx+1216], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+7296]
	vmovdqu64 YMMWORD PTR [rbx+1248], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+7328]
	vmovdqu64 YMMWORD PTR [rbx+1280], ymm0
	mov r15d, 1
293:
295:
	cmp r15, 1
	je 296f
	mov r8, rbx
	add r8, 352
	mov r9, rbx
	add r9, 352
	mov r11, rbx
	add r11, 352
	jmp 297f
296:
	mov r8, rbx
	add r8, 352
	mov r9, rbx
	add r9, 992
	mov r11, rbx
	add r11, 352
297:
	call {vg_ifma_mont_mul_2048}
	sub r15, 1
	jne 295b
	add r13, 1
	cmp r13, 513
	jne 291b
	vzeroupper
	call {vg_ffdh_ifma_to64_2048}
	xor r15d, r15d
	xor r14d, r14d
298:
	add r15, r15
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 298b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	sbb rax, 0
	sbb r15, r15
	xor r14d, r14d
299:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, r15
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 299b
	mov rax, QWORD PTR [rdi+232]
	mov rcx, QWORD PTR [rax+7376]
	mov QWORD PTR [rdi+240], rcx
21:
	ret
	.cfi_endproc
	.p2align 6
