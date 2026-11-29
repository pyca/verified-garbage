// The functions of `src/internal/vg_brainpoolp384r1_inv_fg.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_inv_fg:
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3800], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3808], rdx
	mov rbp, r10
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3800]
	mov rax, rbp
	and rax, QWORD PTR [rdi+3808]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3400]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3456]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3408]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3464]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3416]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3472]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3424]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3480]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3432]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3488]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3440]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3496]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3448]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3504]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3784], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3736]
	mov r8, QWORD PTR [rdi+3744]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+3744]
	mov r8, QWORD PTR [rdi+3752]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3632], rax
	mov rax, QWORD PTR [rdi+3752]
	mov r8, QWORD PTR [rdi+3760]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3640], rax
	mov rax, QWORD PTR [rdi+3760]
	mov r8, QWORD PTR [rdi+3768]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3648], rax
	mov rax, QWORD PTR [rdi+3768]
	mov r8, QWORD PTR [rdi+3776]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3656], rax
	mov rax, QWORD PTR [rdi+3776]
	mov r8, QWORD PTR [rdi+3784]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3664], rax
	mov rdx, QWORD PTR [rdi+3784]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3672], rax
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3800], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3808], rdx
	mov rbp, r12
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3800]
	mov rax, rbp
	and rax, QWORD PTR [rdi+3808]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3400]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3456]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3408]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3464]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3416]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3472]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3424]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3480]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3432]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3488]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3440]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3496]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3448]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3504]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3784], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3736]
	mov r8, QWORD PTR [rdi+3744]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3680], rax
	mov rax, QWORD PTR [rdi+3744]
	mov r8, QWORD PTR [rdi+3752]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3688], rax
	mov rax, QWORD PTR [rdi+3752]
	mov r8, QWORD PTR [rdi+3760]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3696], rax
	mov rax, QWORD PTR [rdi+3760]
	mov r8, QWORD PTR [rdi+3768]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3704], rax
	mov rax, QWORD PTR [rdi+3768]
	mov r8, QWORD PTR [rdi+3776]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3712], rax
	mov rax, QWORD PTR [rdi+3776]
	mov r8, QWORD PTR [rdi+3784]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3720], rax
	mov rdx, QWORD PTR [rdi+3784]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3728], rax
	mov rax, QWORD PTR [rdi+3624]
	mov QWORD PTR [rdi+3400], rax
	mov rax, QWORD PTR [rdi+3632]
	mov QWORD PTR [rdi+3408], rax
	mov rax, QWORD PTR [rdi+3640]
	mov QWORD PTR [rdi+3416], rax
	mov rax, QWORD PTR [rdi+3648]
	mov QWORD PTR [rdi+3424], rax
	mov rax, QWORD PTR [rdi+3656]
	mov QWORD PTR [rdi+3432], rax
	mov rax, QWORD PTR [rdi+3664]
	mov QWORD PTR [rdi+3440], rax
	mov rax, QWORD PTR [rdi+3672]
	mov QWORD PTR [rdi+3448], rax
	mov rax, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3456], rax
	mov rax, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3464], rax
	mov rax, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3472], rax
	mov rax, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3480], rax
	mov rax, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3488], rax
	mov rax, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3496], rax
	mov rax, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3504], rax
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3800], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3808], rdx
	mov rbp, r10
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3800]
	mov rax, rbp
	and rax, QWORD PTR [rdi+3808]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3512]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3568]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3520]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3576]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3528]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3584]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3536]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3592]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3544]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3600]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3552]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3608]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3560]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3616]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3784], r8
	mov r8, r13
	xor r13d, r13d
	ret
	.p2align 6
