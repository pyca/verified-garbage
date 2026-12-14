// The functions of `src/internal/vg_ecdsa_brainpoolp512r1_sign_k.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_sign_k:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	call {vg_brainpoolp512r1_setup}
	movabs rax, 2683077471635210187
	mov QWORD PTR [rdi+4608], rax
	movabs rax, 8153510112293622417
	mov QWORD PTR [rdi+4616], rax
	movabs rax, 6862588026110474204
	mov QWORD PTR [rdi+4624], rax
	movabs rax, -3071224188654359309
	mov QWORD PTR [rdi+4632], rax
	movabs rax, -7724181770045326393
	mov QWORD PTR [rdi+4640], rax
	movabs rax, 1902692941086529272
	mov QWORD PTR [rdi+4648], rax
	movabs rax, 6923594659194929660
	mov QWORD PTR [rdi+4656], rax
	movabs rax, 3067286850059836858
	mov QWORD PTR [rdi+4664], rax
	xor eax, eax
	mov QWORD PTR [rdi+4672], rax
	mov r8, QWORD PTR [rdi+4608]
	add r8, QWORD PTR [rdi+2048]
	mov QWORD PTR [rdi+4608], r8
	mov r8, QWORD PTR [rdi+4616]
	adc r8, QWORD PTR [rdi+2056]
	mov QWORD PTR [rdi+4616], r8
	mov r8, QWORD PTR [rdi+4624]
	adc r8, QWORD PTR [rdi+2064]
	mov QWORD PTR [rdi+4624], r8
	mov r8, QWORD PTR [rdi+4632]
	adc r8, QWORD PTR [rdi+2072]
	mov QWORD PTR [rdi+4632], r8
	mov r8, QWORD PTR [rdi+4640]
	adc r8, QWORD PTR [rdi+2080]
	mov QWORD PTR [rdi+4640], r8
	mov r8, QWORD PTR [rdi+4648]
	adc r8, QWORD PTR [rdi+2088]
	mov QWORD PTR [rdi+4648], r8
	mov r8, QWORD PTR [rdi+4656]
	adc r8, QWORD PTR [rdi+2096]
	mov QWORD PTR [rdi+4656], r8
	mov r8, QWORD PTR [rdi+4664]
	adc r8, QWORD PTR [rdi+2104]
	mov QWORD PTR [rdi+4664], r8
	mov r8, QWORD PTR [rdi+4672]
	adc r8, 0
	mov QWORD PTR [rdi+4672], r8
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+4608]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2944], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2945], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2946], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2947], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2948], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2949], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2950], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2951], dl
	add rbx, 1
	cmp rbx, 72
	jne 20b
	call {vg_brainpoolp512r1_comb_g}
	call {vg_brainpoolp512r1_inv_mod_p}
	call {vg_brainpoolp512r1_affine_x}
	mov r8, QWORD PTR [rdi+2304]
	mov r9, QWORD PTR [rdi+2312]
	mov r10, QWORD PTR [rdi+2320]
	mov r11, QWORD PTR [rdi+2328]
	mov r12, QWORD PTR [rdi+2336]
	mov r13, QWORD PTR [rdi+2344]
	mov r14, QWORD PTR [rdi+2352]
	mov r15, QWORD PTR [rdi+2360]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+256]
	adc r9, QWORD PTR [rdi+264]
	adc r10, QWORD PTR [rdi+272]
	adc r11, QWORD PTR [rdi+280]
	adc r12, QWORD PTR [rdi+288]
	adc r13, QWORD PTR [rdi+296]
	adc r14, QWORD PTR [rdi+304]
	adc r15, QWORD PTR [rdi+312]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+128]
	sbb r9, QWORD PTR [rdi+136]
	sbb r10, QWORD PTR [rdi+144]
	sbb r11, QWORD PTR [rdi+152]
	sbb r12, QWORD PTR [rdi+160]
	sbb r13, QWORD PTR [rdi+168]
	sbb r14, QWORD PTR [rdi+176]
	sbb r15, QWORD PTR [rdi+184]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+2368], r8
	mov QWORD PTR [rdi+2376], r9
	mov QWORD PTR [rdi+2384], r10
	mov QWORD PTR [rdi+2392], r11
	mov QWORD PTR [rdi+2400], r12
	mov QWORD PTR [rdi+2408], r13
	mov QWORD PTR [rdi+2416], r14
	mov QWORD PTR [rdi+2424], r15
	mov r12, 2048
	mov r13, 704
	mov r14, 2432
	call {vg_brainpoolp512r1_mul_n}
	mov rdx, QWORD PTR [rdi+2112]
	sub rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+2120]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2128]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2136]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2144]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2152]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2160]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2168]
	sbb rdx, QWORD PTR [rdi+184]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+2112]
	or rdx, QWORD PTR [rdi+2120]
	or rdx, QWORD PTR [rdi+2128]
	or rdx, QWORD PTR [rdi+2136]
	or rdx, QWORD PTR [rdi+2144]
	or rdx, QWORD PTR [rdi+2152]
	or rdx, QWORD PTR [rdi+2160]
	or rdx, QWORD PTR [rdi+2168]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rdx, QWORD PTR [rdi+2048]
	sub rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+2056]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2064]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2072]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2080]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2088]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2096]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2104]
	sbb rdx, QWORD PTR [rdi+184]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+2048]
	or rdx, QWORD PTR [rdi+2056]
	or rdx, QWORD PTR [rdi+2064]
	or rdx, QWORD PTR [rdi+2072]
	or rdx, QWORD PTR [rdi+2080]
	or rdx, QWORD PTR [rdi+2088]
	or rdx, QWORD PTR [rdi+2096]
	or rdx, QWORD PTR [rdi+2104]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rdx, QWORD PTR [rdi+2368]
	or rdx, QWORD PTR [rdi+2376]
	or rdx, QWORD PTR [rdi+2384]
	or rdx, QWORD PTR [rdi+2392]
	or rdx, QWORD PTR [rdi+2400]
	or rdx, QWORD PTR [rdi+2408]
	or rdx, QWORD PTR [rdi+2416]
	or rdx, QWORD PTR [rdi+2424]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	call {vg_brainpoolp512r1_inv_mod_n}
	mov r12, 2368
	mov r13, 704
	mov r14, 2496
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2112
	mov r13, 704
	mov r14, 2560
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2176
	mov r13, 704
	mov r14, 2624
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2496
	mov r13, 2560
	mov r14, 2688
	call {vg_brainpoolp512r1_mul_n}
	mov r8, QWORD PTR [rdi+2688]
	mov r9, QWORD PTR [rdi+2696]
	mov r10, QWORD PTR [rdi+2704]
	mov r11, QWORD PTR [rdi+2712]
	mov r12, QWORD PTR [rdi+2720]
	mov r13, QWORD PTR [rdi+2728]
	mov r14, QWORD PTR [rdi+2736]
	mov r15, QWORD PTR [rdi+2744]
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
	sub r8, QWORD PTR [rdi+128]
	sbb r9, QWORD PTR [rdi+136]
	sbb r10, QWORD PTR [rdi+144]
	sbb r11, QWORD PTR [rdi+152]
	sbb r12, QWORD PTR [rdi+160]
	sbb r13, QWORD PTR [rdi+168]
	sbb r14, QWORD PTR [rdi+176]
	sbb r15, QWORD PTR [rdi+184]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+2688], r8
	mov QWORD PTR [rdi+2696], r9
	mov QWORD PTR [rdi+2704], r10
	mov QWORD PTR [rdi+2712], r11
	mov QWORD PTR [rdi+2720], r12
	mov QWORD PTR [rdi+2728], r13
	mov QWORD PTR [rdi+2736], r14
	mov QWORD PTR [rdi+2744], r15
	mov r12, 1920
	mov r13, 2688
	mov r14, 2752
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2752
	mov r13, 320
	mov r14, 2816
	call {vg_brainpoolp512r1_mul_n}
	mov rdx, QWORD PTR [rdi+2816]
	or rdx, QWORD PTR [rdi+2824]
	or rdx, QWORD PTR [rdi+2832]
	or rdx, QWORD PTR [rdi+2840]
	or rdx, QWORD PTR [rdi+2848]
	or rdx, QWORD PTR [rdi+2856]
	or rdx, QWORD PTR [rdi+2864]
	or rdx, QWORD PTR [rdi+2872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rcx, QWORD PTR [rdi+2880]
	mov rax, QWORD PTR [rdi+2368]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [rdi+2376]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+48], rax
	mov rax, QWORD PTR [rdi+2384]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+2392]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+2400]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+2408]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+2416]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+2424]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+2816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+120], rax
	mov rax, QWORD PTR [rdi+2824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+112], rax
	mov rax, QWORD PTR [rdi+2832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+104], rax
	mov rax, QWORD PTR [rdi+2840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+96], rax
	mov rax, QWORD PTR [rdi+2848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+88], rax
	mov rax, QWORD PTR [rdi+2856]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+80], rax
	mov rax, QWORD PTR [rdi+2864]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+72], rax
	mov rax, QWORD PTR [rdi+2872]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+64], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.cfi_endproc
	.p2align 6
