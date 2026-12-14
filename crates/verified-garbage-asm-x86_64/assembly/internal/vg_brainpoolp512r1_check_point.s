// The functions of `src/internal/vg_brainpoolp512r1_check_point.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_check_point:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	movq xmm0, rbx
	movq xmm1, rbp
	movq xmm2, r12
	movq xmm3, r13
	movq xmm4, r14
	movq xmm5, r15
	mov rdx, QWORD PTR [rdi+2176]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+2184]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+2192]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+2200]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+2208]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+2216]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+2224]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+2232]
	sbb rdx, QWORD PTR [rdi+120]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rdx, QWORD PTR [rdi+2368]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+2376]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+2384]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+2392]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+2400]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+2408]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+2416]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+2424]
	sbb rdx, QWORD PTR [rdi+120]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov r12, 2176
	mov r13, 2560
	mov r14, 2240
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 2368
	mov r13, 2560
	mov r14, 2304
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 2304
	mov r13, 2304
	mov r14, 2432
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 2240
	mov r13, 2240
	mov r14, 2688
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 2688
	mov r13, 2240
	mov r14, 2752
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 448
	mov r13, 2240
	mov r14, 2688
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+2752]
	mov r9, QWORD PTR [rdi+2760]
	mov r10, QWORD PTR [rdi+2768]
	mov r11, QWORD PTR [rdi+2776]
	mov r12, QWORD PTR [rdi+2784]
	mov r13, QWORD PTR [rdi+2792]
	mov r14, QWORD PTR [rdi+2800]
	mov r15, QWORD PTR [rdi+2808]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+2688]
	adc r9, QWORD PTR [rdi+2696]
	adc r10, QWORD PTR [rdi+2704]
	adc r11, QWORD PTR [rdi+2712]
	adc r12, QWORD PTR [rdi+2720]
	adc r13, QWORD PTR [rdi+2728]
	adc r14, QWORD PTR [rdi+2736]
	adc r15, QWORD PTR [rdi+2744]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+2496], r8
	mov QWORD PTR [rdi+2504], r9
	mov QWORD PTR [rdi+2512], r10
	mov QWORD PTR [rdi+2520], r11
	mov QWORD PTR [rdi+2528], r12
	mov QWORD PTR [rdi+2536], r13
	mov QWORD PTR [rdi+2544], r14
	mov QWORD PTR [rdi+2552], r15
	mov r8, QWORD PTR [rdi+2496]
	mov r9, QWORD PTR [rdi+2504]
	mov r10, QWORD PTR [rdi+2512]
	mov r11, QWORD PTR [rdi+2520]
	mov r12, QWORD PTR [rdi+2528]
	mov r13, QWORD PTR [rdi+2536]
	mov r14, QWORD PTR [rdi+2544]
	mov r15, QWORD PTR [rdi+2552]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+2624]
	adc r9, QWORD PTR [rdi+2632]
	adc r10, QWORD PTR [rdi+2640]
	adc r11, QWORD PTR [rdi+2648]
	adc r12, QWORD PTR [rdi+2656]
	adc r13, QWORD PTR [rdi+2664]
	adc r14, QWORD PTR [rdi+2672]
	adc r15, QWORD PTR [rdi+2680]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+2752], r8
	mov QWORD PTR [rdi+2760], r9
	mov QWORD PTR [rdi+2768], r10
	mov QWORD PTR [rdi+2776], r11
	mov QWORD PTR [rdi+2784], r12
	mov QWORD PTR [rdi+2792], r13
	mov QWORD PTR [rdi+2800], r14
	mov QWORD PTR [rdi+2808], r15
	mov r8, QWORD PTR [rdi+2432]
	mov r9, QWORD PTR [rdi+2440]
	mov r10, QWORD PTR [rdi+2448]
	mov r11, QWORD PTR [rdi+2456]
	mov r12, QWORD PTR [rdi+2464]
	mov r13, QWORD PTR [rdi+2472]
	mov r14, QWORD PTR [rdi+2480]
	mov r15, QWORD PTR [rdi+2488]
	sub r8, QWORD PTR [rdi+2752]
	sbb r9, QWORD PTR [rdi+2760]
	sbb r10, QWORD PTR [rdi+2768]
	sbb r11, QWORD PTR [rdi+2776]
	sbb r12, QWORD PTR [rdi+2784]
	sbb r13, QWORD PTR [rdi+2792]
	sbb r14, QWORD PTR [rdi+2800]
	sbb r15, QWORD PTR [rdi+2808]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
	and rdx, rax
	mov QWORD PTR [rdi+248], rdx
	add r8, QWORD PTR [rdi+192]
	adc r9, QWORD PTR [rdi+200]
	adc r10, QWORD PTR [rdi+208]
	adc r11, QWORD PTR [rdi+216]
	adc r12, QWORD PTR [rdi+224]
	adc r13, QWORD PTR [rdi+232]
	adc r14, QWORD PTR [rdi+240]
	adc r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+2688], r8
	mov QWORD PTR [rdi+2696], r9
	mov QWORD PTR [rdi+2704], r10
	mov QWORD PTR [rdi+2712], r11
	mov QWORD PTR [rdi+2720], r12
	mov QWORD PTR [rdi+2728], r13
	mov QWORD PTR [rdi+2736], r14
	mov QWORD PTR [rdi+2744], r15
	mov rdx, QWORD PTR [rdi+2688]
	or rdx, QWORD PTR [rdi+2696]
	or rdx, QWORD PTR [rdi+2704]
	or rdx, QWORD PTR [rdi+2712]
	or rdx, QWORD PTR [rdi+2720]
	or rdx, QWORD PTR [rdi+2728]
	or rdx, QWORD PTR [rdi+2736]
	or rdx, QWORD PTR [rdi+2744]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rcx, QWORD PTR [rdi+2880]
	mov rax, QWORD PTR [rdi+576]
	mov rdx, QWORD PTR [rdi+2240]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2496], rax
	mov rax, QWORD PTR [rdi+584]
	mov rdx, QWORD PTR [rdi+2248]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2504], rax
	mov rax, QWORD PTR [rdi+592]
	mov rdx, QWORD PTR [rdi+2256]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2512], rax
	mov rax, QWORD PTR [rdi+600]
	mov rdx, QWORD PTR [rdi+2264]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2520], rax
	mov rax, QWORD PTR [rdi+608]
	mov rdx, QWORD PTR [rdi+2272]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2528], rax
	mov rax, QWORD PTR [rdi+616]
	mov rdx, QWORD PTR [rdi+2280]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2536], rax
	mov rax, QWORD PTR [rdi+624]
	mov rdx, QWORD PTR [rdi+2288]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2544], rax
	mov rax, QWORD PTR [rdi+632]
	mov rdx, QWORD PTR [rdi+2296]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2552], rax
	mov rax, QWORD PTR [rdi+640]
	mov rdx, QWORD PTR [rdi+2304]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2816], rax
	mov rax, QWORD PTR [rdi+648]
	mov rdx, QWORD PTR [rdi+2312]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2824], rax
	mov rax, QWORD PTR [rdi+656]
	mov rdx, QWORD PTR [rdi+2320]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2832], rax
	mov rax, QWORD PTR [rdi+664]
	mov rdx, QWORD PTR [rdi+2328]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2840], rax
	mov rax, QWORD PTR [rdi+672]
	mov rdx, QWORD PTR [rdi+2336]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2848], rax
	mov rax, QWORD PTR [rdi+680]
	mov rdx, QWORD PTR [rdi+2344]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2856], rax
	mov rax, QWORD PTR [rdi+688]
	mov rdx, QWORD PTR [rdi+2352]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2864], rax
	mov rax, QWORD PTR [rdi+696]
	mov rdx, QWORD PTR [rdi+2360]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2872], rax
	movq rbx, xmm0
	movq rbp, xmm1
	movq r12, xmm2
	movq r13, xmm3
	movq r14, xmm4
	movq r15, xmm5
	ret
	.cfi_endproc
	.p2align 6
