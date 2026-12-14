// The functions of `src/internal/vg_brainpoolp320r1_inv_mod_n.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_inv_mod_n:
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
	mov ebx, 1
	mov r14d, 13
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+2848], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+2856], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+2864], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+2872], rax
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+2880], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+2888], r8
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+2896], rax
	mov rax, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+2904], rax
	mov rax, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+2912], rax
	mov rax, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+2920], rax
	mov rax, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+2928], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+2936], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+2944], r8
	mov QWORD PTR [rdi+2952], r8
	mov QWORD PTR [rdi+2960], r8
	mov QWORD PTR [rdi+2968], r8
	mov QWORD PTR [rdi+2976], r8
	mov QWORD PTR [rdi+2984], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+2992], r8
	mov QWORD PTR [rdi+3000], r8
	mov QWORD PTR [rdi+3008], r8
	mov QWORD PTR [rdi+3016], r8
	mov QWORD PTR [rdi+3024], r8
	mov QWORD PTR [rdi+3032], r8
	mov r8d, 1
	mov QWORD PTR [rdi+2992], r8
20:
	mov rax, QWORD PTR [rdi+2848]
	mov QWORD PTR [rdi+3136], rax
	mov rax, QWORD PTR [rdi+2896]
	mov QWORD PTR [rdi+3144], rax
	xor rbx, -1
	mov r8, QWORD PTR [rdi+3136]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3144]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	call {vg_divsteps14}
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 49
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, QWORD PTR [rdi+3136]
	mul r8
	mov QWORD PTR [rdi+3152], rax
	mov rax, QWORD PTR [rdi+3144]
	mul rcx
	add rax, QWORD PTR [rdi+3152]
	shr rax, 15
	mov QWORD PTR [rdi+3152], rax
	mov rax, QWORD PTR [rdi+3136]
	mul r13
	mov QWORD PTR [rdi+3136], rax
	mov rax, QWORD PTR [rdi+3144]
	mul rbp
	add rax, QWORD PTR [rdi+3136]
	shr rax, 15
	mov QWORD PTR [rdi+3144], rax
	mov rax, QWORD PTR [rdi+3152]
	mov QWORD PTR [rdi+3136], rax
	mov r9, r8
	mov r10, rcx
	mov r11, r13
	mov r12, rbp
	mov r8, QWORD PTR [rdi+3136]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3144]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	call {vg_divsteps14}
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 49
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, QWORD PTR [rdi+3136]
	mul r8
	mov QWORD PTR [rdi+3152], rax
	mov rax, QWORD PTR [rdi+3144]
	mul rcx
	add rax, QWORD PTR [rdi+3152]
	shr rax, 15
	mov QWORD PTR [rdi+3152], rax
	mov rax, QWORD PTR [rdi+3136]
	mul r13
	mov QWORD PTR [rdi+3136], rax
	mov rax, QWORD PTR [rdi+3144]
	mul rbp
	add rax, QWORD PTR [rdi+3136]
	shr rax, 15
	mov QWORD PTR [rdi+3144], rax
	mov rax, QWORD PTR [rdi+3152]
	mov QWORD PTR [rdi+3136], rax
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+3152], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+3152]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+3152], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+3152]
	mov r12, rax
	mov r8, QWORD PTR [rdi+3136]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3144]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	call {vg_divsteps14}
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 49
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, QWORD PTR [rdi+3136]
	mul r8
	mov QWORD PTR [rdi+3152], rax
	mov rax, QWORD PTR [rdi+3144]
	mul rcx
	add rax, QWORD PTR [rdi+3152]
	shr rax, 15
	mov QWORD PTR [rdi+3152], rax
	mov rax, QWORD PTR [rdi+3136]
	mul r13
	mov QWORD PTR [rdi+3136], rax
	mov rax, QWORD PTR [rdi+3144]
	mul rbp
	add rax, QWORD PTR [rdi+3136]
	shr rax, 15
	mov QWORD PTR [rdi+3144], rax
	mov rax, QWORD PTR [rdi+3152]
	mov QWORD PTR [rdi+3136], rax
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+3152], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+3152]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+3152], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+3152]
	mov r12, rax
	mov r8, QWORD PTR [rdi+3136]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3144]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	call {vg_divsteps14}
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+3152], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+3152]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+3152], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+3152]
	mov r12, rax
	xor rbx, -1
	call {vg_brainpoolp320r1_inv_fg}
	mov rax, QWORD PTR [rdi+3136]
	movabs rcx, 7873107118627373583
	mul rcx
	mov rcx, rax
	mov rdx, QWORD PTR [rdi+3176]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+3184], r8
	xor ebp, ebp
	mov r8, QWORD PTR [rdi+3136]
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3136], r8
	mov r8, QWORD PTR [rdi+3144]
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3144], r8
	mov r8, QWORD PTR [rdi+3152]
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3152], r8
	mov r8, QWORD PTR [rdi+3160]
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3160], r8
	mov r8, QWORD PTR [rdi+3168]
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3168], r8
	mov r8, QWORD PTR [rdi+3176]
	add r8, rbp
	mov QWORD PTR [rdi+3176], r8
	mov r8, QWORD PTR [rdi+3184]
	adc r8, 0
	mov QWORD PTR [rdi+3184], r8
	mov rax, QWORD PTR [rdi+3144]
	mov QWORD PTR [rdi+3040], rax
	mov rax, QWORD PTR [rdi+3152]
	mov QWORD PTR [rdi+3048], rax
	mov rax, QWORD PTR [rdi+3160]
	mov QWORD PTR [rdi+3056], rax
	mov rax, QWORD PTR [rdi+3168]
	mov QWORD PTR [rdi+3064], rax
	mov rax, QWORD PTR [rdi+3176]
	mov QWORD PTR [rdi+3072], rax
	mov rax, QWORD PTR [rdi+3184]
	mov QWORD PTR [rdi+3080], rax
	call {vg_brainpoolp320r1_inv_ab}
	mov rax, QWORD PTR [rdi+3136]
	movabs rcx, 7873107118627373583
	mul rcx
	mov rcx, rax
	mov rdx, QWORD PTR [rdi+3176]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+3184], r8
	xor ebp, ebp
	mov r8, QWORD PTR [rdi+3136]
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3136], r8
	mov r8, QWORD PTR [rdi+3144]
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3144], r8
	mov r8, QWORD PTR [rdi+3152]
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3152], r8
	mov r8, QWORD PTR [rdi+3160]
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3160], r8
	mov r8, QWORD PTR [rdi+3168]
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3168], r8
	mov r8, QWORD PTR [rdi+3176]
	add r8, rbp
	mov QWORD PTR [rdi+3176], r8
	mov r8, QWORD PTR [rdi+3184]
	adc r8, 0
	mov QWORD PTR [rdi+3184], r8
	mov rax, QWORD PTR [rdi+3144]
	mov QWORD PTR [rdi+2992], rax
	mov rax, QWORD PTR [rdi+3152]
	mov QWORD PTR [rdi+3000], rax
	mov rax, QWORD PTR [rdi+3160]
	mov QWORD PTR [rdi+3008], rax
	mov rax, QWORD PTR [rdi+3168]
	mov QWORD PTR [rdi+3016], rax
	mov rax, QWORD PTR [rdi+3176]
	mov QWORD PTR [rdi+3024], rax
	mov rax, QWORD PTR [rdi+3184]
	mov QWORD PTR [rdi+3032], rax
	mov rax, QWORD PTR [rdi+3040]
	mov QWORD PTR [rdi+2944], rax
	mov rax, QWORD PTR [rdi+3048]
	mov QWORD PTR [rdi+2952], rax
	mov rax, QWORD PTR [rdi+3056]
	mov QWORD PTR [rdi+2960], rax
	mov rax, QWORD PTR [rdi+3064]
	mov QWORD PTR [rdi+2968], rax
	mov rax, QWORD PTR [rdi+3072]
	mov QWORD PTR [rdi+2976], rax
	mov rax, QWORD PTR [rdi+3080]
	mov QWORD PTR [rdi+2984], rax
	sub r14, 1
	jne 20b
	xor r8d, r8d
	mov QWORD PTR [rdi+3128], r8
	mov rdx, QWORD PTR [rdi+2984]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+104]
	and r8, r13
	mov QWORD PTR [rdi+3088], r8
	mov r8, QWORD PTR [rdi+112]
	and r8, r13
	mov QWORD PTR [rdi+3096], r8
	mov r8, QWORD PTR [rdi+120]
	and r8, r13
	mov QWORD PTR [rdi+3104], r8
	mov r8, QWORD PTR [rdi+128]
	and r8, r13
	mov QWORD PTR [rdi+3112], r8
	mov r8, QWORD PTR [rdi+136]
	and r8, r13
	mov QWORD PTR [rdi+3120], r8
	mov r8, QWORD PTR [rdi+2944]
	add r8, QWORD PTR [rdi+3088]
	mov QWORD PTR [rdi+2944], r8
	mov r8, QWORD PTR [rdi+2952]
	adc r8, QWORD PTR [rdi+3096]
	mov QWORD PTR [rdi+2952], r8
	mov r8, QWORD PTR [rdi+2960]
	adc r8, QWORD PTR [rdi+3104]
	mov QWORD PTR [rdi+2960], r8
	mov r8, QWORD PTR [rdi+2968]
	adc r8, QWORD PTR [rdi+3112]
	mov QWORD PTR [rdi+2968], r8
	mov r8, QWORD PTR [rdi+2976]
	adc r8, QWORD PTR [rdi+3120]
	mov QWORD PTR [rdi+2976], r8
	mov r8, QWORD PTR [rdi+2984]
	adc r8, QWORD PTR [rdi+3128]
	mov QWORD PTR [rdi+2984], r8
	mov r13, -1
	mov r8, QWORD PTR [rdi+104]
	and r8, r13
	mov QWORD PTR [rdi+3088], r8
	mov r8, QWORD PTR [rdi+112]
	and r8, r13
	mov QWORD PTR [rdi+3096], r8
	mov r8, QWORD PTR [rdi+120]
	and r8, r13
	mov QWORD PTR [rdi+3104], r8
	mov r8, QWORD PTR [rdi+128]
	and r8, r13
	mov QWORD PTR [rdi+3112], r8
	mov r8, QWORD PTR [rdi+136]
	and r8, r13
	mov QWORD PTR [rdi+3120], r8
	mov r8, QWORD PTR [rdi+2944]
	sub r8, QWORD PTR [rdi+3088]
	mov QWORD PTR [rdi+2944], r8
	mov r8, QWORD PTR [rdi+2952]
	sbb r8, QWORD PTR [rdi+3096]
	mov QWORD PTR [rdi+2952], r8
	mov r8, QWORD PTR [rdi+2960]
	sbb r8, QWORD PTR [rdi+3104]
	mov QWORD PTR [rdi+2960], r8
	mov r8, QWORD PTR [rdi+2968]
	sbb r8, QWORD PTR [rdi+3112]
	mov QWORD PTR [rdi+2968], r8
	mov r8, QWORD PTR [rdi+2976]
	sbb r8, QWORD PTR [rdi+3120]
	mov QWORD PTR [rdi+2976], r8
	mov r8, QWORD PTR [rdi+2984]
	sbb r8, QWORD PTR [rdi+3128]
	mov QWORD PTR [rdi+2984], r8
	mov rdx, QWORD PTR [rdi+2984]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+104]
	and r8, r13
	mov QWORD PTR [rdi+3088], r8
	mov r8, QWORD PTR [rdi+112]
	and r8, r13
	mov QWORD PTR [rdi+3096], r8
	mov r8, QWORD PTR [rdi+120]
	and r8, r13
	mov QWORD PTR [rdi+3104], r8
	mov r8, QWORD PTR [rdi+128]
	and r8, r13
	mov QWORD PTR [rdi+3112], r8
	mov r8, QWORD PTR [rdi+136]
	and r8, r13
	mov QWORD PTR [rdi+3120], r8
	mov r8, QWORD PTR [rdi+2944]
	add r8, QWORD PTR [rdi+3088]
	mov QWORD PTR [rdi+2944], r8
	mov r8, QWORD PTR [rdi+2952]
	adc r8, QWORD PTR [rdi+3096]
	mov QWORD PTR [rdi+2952], r8
	mov r8, QWORD PTR [rdi+2960]
	adc r8, QWORD PTR [rdi+3104]
	mov QWORD PTR [rdi+2960], r8
	mov r8, QWORD PTR [rdi+2968]
	adc r8, QWORD PTR [rdi+3112]
	mov QWORD PTR [rdi+2968], r8
	mov r8, QWORD PTR [rdi+2976]
	adc r8, QWORD PTR [rdi+3120]
	mov QWORD PTR [rdi+2976], r8
	mov r8, QWORD PTR [rdi+2984]
	adc r8, QWORD PTR [rdi+3128]
	mov QWORD PTR [rdi+2984], r8
	mov rdx, QWORD PTR [rdi+2848]
	mov rcx, rdx
	shr rcx, 63
	xor eax, eax
	sub rax, rcx
	mov rcx, rax
	movabs rax, -566355618420371156
	movabs rdx, -8183763132099608091
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3040], rax
	movabs rax, -8343509684773957684
	movabs rdx, -6840325022670517988
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3048], rax
	movabs rax, -3689102026112727421
	movabs rdx, 3225178100156238879
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3056], rax
	movabs rax, -3613471196735089150
	movabs rdx, 1396706628807559779
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3064], rax
	movabs rax, 5480196893277410486
	movabs rdx, -8696251773490529535
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3072], rax
	mov r8, 2944
	mov r9, 3040
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1224], r13
	mov QWORD PTR [rdi+1232], r14
	mov QWORD PTR [rdi+1240], r8
	mov QWORD PTR [rdi+1248], r9
	mov QWORD PTR [rdi+1256], r10
	movq rbx, xmm0
	movq rbp, xmm1
	movq r12, xmm2
	movq r13, xmm3
	movq r14, xmm4
	movq r15, xmm5
	ret
	.cfi_endproc
	.p2align 6
