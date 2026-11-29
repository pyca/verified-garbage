// The functions of `src/internal/vg_brainpoolp384r1_inv_mod_n.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_inv_mod_n:
	mov QWORD PTR [rdi+1504], rbx
	mov QWORD PTR [rdi+1512], rbp
	mov QWORD PTR [rdi+1520], r12
	mov QWORD PTR [rdi+1528], r13
	mov QWORD PTR [rdi+1536], r14
	mov QWORD PTR [rdi+1544], r15
	mov ebx, 1
	mov r14d, 15
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+3400], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+3408], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+3416], rax
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+3424], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+3432], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+3440], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+3448], r8
	mov rax, QWORD PTR [rdi+1840]
	mov QWORD PTR [rdi+3456], rax
	mov rax, QWORD PTR [rdi+1848]
	mov QWORD PTR [rdi+3464], rax
	mov rax, QWORD PTR [rdi+1856]
	mov QWORD PTR [rdi+3472], rax
	mov rax, QWORD PTR [rdi+1864]
	mov QWORD PTR [rdi+3480], rax
	mov rax, QWORD PTR [rdi+1872]
	mov QWORD PTR [rdi+3488], rax
	mov rax, QWORD PTR [rdi+1880]
	mov QWORD PTR [rdi+3496], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+3504], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+3512], r8
	mov QWORD PTR [rdi+3520], r8
	mov QWORD PTR [rdi+3528], r8
	mov QWORD PTR [rdi+3536], r8
	mov QWORD PTR [rdi+3544], r8
	mov QWORD PTR [rdi+3552], r8
	mov QWORD PTR [rdi+3560], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+3568], r8
	mov QWORD PTR [rdi+3576], r8
	mov QWORD PTR [rdi+3584], r8
	mov QWORD PTR [rdi+3592], r8
	mov QWORD PTR [rdi+3600], r8
	mov QWORD PTR [rdi+3608], r8
	mov QWORD PTR [rdi+3616], r8
	mov r8d, 1
	mov QWORD PTR [rdi+3568], r8
20:
	mov rax, QWORD PTR [rdi+3400]
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3456]
	mov QWORD PTR [rdi+3744], rax
	xor rbx, -1
	mov r8, QWORD PTR [rdi+3736]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3744]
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
	mov rax, QWORD PTR [rdi+3736]
	mul r8
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rcx
	add rax, QWORD PTR [rdi+3752]
	shr rax, 15
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3736]
	mul r13
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rbp
	add rax, QWORD PTR [rdi+3736]
	shr rax, 15
	mov QWORD PTR [rdi+3744], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3736], rax
	mov r9, r8
	mov r10, rcx
	mov r11, r13
	mov r12, rbp
	mov r8, QWORD PTR [rdi+3736]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3744]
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
	mov rax, QWORD PTR [rdi+3736]
	mul r8
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rcx
	add rax, QWORD PTR [rdi+3752]
	shr rax, 15
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3736]
	mul r13
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rbp
	add rax, QWORD PTR [rdi+3736]
	shr rax, 15
	mov QWORD PTR [rdi+3744], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3736], rax
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+3752]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+3752]
	mov r12, rax
	mov r8, QWORD PTR [rdi+3736]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3744]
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
	mov rax, QWORD PTR [rdi+3736]
	mul r8
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rcx
	add rax, QWORD PTR [rdi+3752]
	shr rax, 15
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3736]
	mul r13
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rbp
	add rax, QWORD PTR [rdi+3736]
	shr rax, 15
	mov QWORD PTR [rdi+3744], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3736], rax
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+3752]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+3752]
	mov r12, rax
	mov r8, QWORD PTR [rdi+3736]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3744]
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
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+3752]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+3752]
	mov r12, rax
	xor rbx, -1
	call {vg_brainpoolp384r1_inv_fg}
	mov rax, QWORD PTR [rdi+3736]
	movabs rcx, 6701036469587655571
	mul rcx
	mov rcx, rax
	mov rdx, QWORD PTR [rdi+3784]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+3792], r8
	xor ebp, ebp
	mov r8, QWORD PTR [rdi+3736]
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, QWORD PTR [rdi+3744]
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, QWORD PTR [rdi+3752]
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, QWORD PTR [rdi+3760]
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, QWORD PTR [rdi+3768]
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, QWORD PTR [rdi+3776]
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, QWORD PTR [rdi+3784]
	add r8, rbp
	mov QWORD PTR [rdi+3784], r8
	mov r8, QWORD PTR [rdi+3792]
	adc r8, 0
	mov QWORD PTR [rdi+3792], r8
	mov rax, QWORD PTR [rdi+3744]
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3632], rax
	mov rax, QWORD PTR [rdi+3760]
	mov QWORD PTR [rdi+3640], rax
	mov rax, QWORD PTR [rdi+3768]
	mov QWORD PTR [rdi+3648], rax
	mov rax, QWORD PTR [rdi+3776]
	mov QWORD PTR [rdi+3656], rax
	mov rax, QWORD PTR [rdi+3784]
	mov QWORD PTR [rdi+3664], rax
	mov rax, QWORD PTR [rdi+3792]
	mov QWORD PTR [rdi+3672], rax
	call {vg_brainpoolp384r1_inv_ab}
	mov rax, QWORD PTR [rdi+3736]
	movabs rcx, 6701036469587655571
	mul rcx
	mov rcx, rax
	mov rdx, QWORD PTR [rdi+3784]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+3792], r8
	xor ebp, ebp
	mov r8, QWORD PTR [rdi+3736]
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, QWORD PTR [rdi+3744]
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, QWORD PTR [rdi+3752]
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, QWORD PTR [rdi+3760]
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, QWORD PTR [rdi+3768]
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, QWORD PTR [rdi+3776]
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, QWORD PTR [rdi+3784]
	add r8, rbp
	mov QWORD PTR [rdi+3784], r8
	mov r8, QWORD PTR [rdi+3792]
	adc r8, 0
	mov QWORD PTR [rdi+3792], r8
	mov rax, QWORD PTR [rdi+3744]
	mov QWORD PTR [rdi+3568], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3576], rax
	mov rax, QWORD PTR [rdi+3760]
	mov QWORD PTR [rdi+3584], rax
	mov rax, QWORD PTR [rdi+3768]
	mov QWORD PTR [rdi+3592], rax
	mov rax, QWORD PTR [rdi+3776]
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+3784]
	mov QWORD PTR [rdi+3608], rax
	mov rax, QWORD PTR [rdi+3792]
	mov QWORD PTR [rdi+3616], rax
	mov rax, QWORD PTR [rdi+3624]
	mov QWORD PTR [rdi+3512], rax
	mov rax, QWORD PTR [rdi+3632]
	mov QWORD PTR [rdi+3520], rax
	mov rax, QWORD PTR [rdi+3640]
	mov QWORD PTR [rdi+3528], rax
	mov rax, QWORD PTR [rdi+3648]
	mov QWORD PTR [rdi+3536], rax
	mov rax, QWORD PTR [rdi+3656]
	mov QWORD PTR [rdi+3544], rax
	mov rax, QWORD PTR [rdi+3664]
	mov QWORD PTR [rdi+3552], rax
	mov rax, QWORD PTR [rdi+3672]
	mov QWORD PTR [rdi+3560], rax
	sub r14, 1
	jne 20b
	xor r8d, r8d
	mov QWORD PTR [rdi+3728], r8
	mov rdx, QWORD PTR [rdi+3560]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+112]
	and r8, r13
	mov QWORD PTR [rdi+3680], r8
	mov r8, QWORD PTR [rdi+120]
	and r8, r13
	mov QWORD PTR [rdi+3688], r8
	mov r8, QWORD PTR [rdi+128]
	and r8, r13
	mov QWORD PTR [rdi+3696], r8
	mov r8, QWORD PTR [rdi+136]
	and r8, r13
	mov QWORD PTR [rdi+3704], r8
	mov r8, QWORD PTR [rdi+144]
	and r8, r13
	mov QWORD PTR [rdi+3712], r8
	mov r8, QWORD PTR [rdi+152]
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
	mov r8, QWORD PTR [rdi+112]
	and r8, r13
	mov QWORD PTR [rdi+3680], r8
	mov r8, QWORD PTR [rdi+120]
	and r8, r13
	mov QWORD PTR [rdi+3688], r8
	mov r8, QWORD PTR [rdi+128]
	and r8, r13
	mov QWORD PTR [rdi+3696], r8
	mov r8, QWORD PTR [rdi+136]
	and r8, r13
	mov QWORD PTR [rdi+3704], r8
	mov r8, QWORD PTR [rdi+144]
	and r8, r13
	mov QWORD PTR [rdi+3712], r8
	mov r8, QWORD PTR [rdi+152]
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
	mov r8, QWORD PTR [rdi+112]
	and r8, r13
	mov QWORD PTR [rdi+3680], r8
	mov r8, QWORD PTR [rdi+120]
	and r8, r13
	mov QWORD PTR [rdi+3688], r8
	mov r8, QWORD PTR [rdi+128]
	and r8, r13
	mov QWORD PTR [rdi+3696], r8
	mov r8, QWORD PTR [rdi+136]
	and r8, r13
	mov QWORD PTR [rdi+3704], r8
	mov r8, QWORD PTR [rdi+144]
	and r8, r13
	mov QWORD PTR [rdi+3712], r8
	mov r8, QWORD PTR [rdi+152]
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
	mov rdx, QWORD PTR [rdi+3400]
	mov rcx, rdx
	shr rcx, 63
	xor eax, eax
	sub rax, rcx
	mov rcx, rax
	movabs rax, 6375506347161212985
	movabs rdx, -2085772714010112724
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3624], rax
	movabs rax, 4969387708852191355
	movabs rdx, -8483683403522375020
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3632], rax
	movabs rax, 8140238908115448504
	movabs rdx, -5900139630430571793
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3640], rax
	movabs rax, 4871571912807650813
	movabs rdx, -3345008826655391563
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3648], rax
	movabs rax, 8299760987833924933
	movabs rdx, -7192597316117085031
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3656], rax
	movabs rax, 1503928984486323496
	movabs rdx, 8636240597948024831
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3664], rax
	mov r8, 3512
	mov r9, 3624
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1456], r14
	mov QWORD PTR [rdi+1464], r15
	mov QWORD PTR [rdi+1472], r8
	mov QWORD PTR [rdi+1480], r9
	mov QWORD PTR [rdi+1488], r10
	mov QWORD PTR [rdi+1496], r11
	mov rbx, QWORD PTR [rdi+1504]
	mov rbp, QWORD PTR [rdi+1512]
	mov r12, QWORD PTR [rdi+1520]
	mov r13, QWORD PTR [rdi+1528]
	mov r14, QWORD PTR [rdi+1536]
	mov r15, QWORD PTR [rdi+1544]
	ret
	.p2align 6
