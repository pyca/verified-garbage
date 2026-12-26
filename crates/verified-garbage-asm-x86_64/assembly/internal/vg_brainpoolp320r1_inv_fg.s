// The functions of `src/internal/vg_brainpoolp320r1_inv_fg.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_inv_fg:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r13
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3192], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3200], rdx
	mov rsi, r10
	xor rsi, rdx
	sub rsi, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3192]
	mov rax, rsi
	and rax, QWORD PTR [rdi+3200]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2848]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2896]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3136], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2856]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2904]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3144], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2864]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2912]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3152], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2872]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2920]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3160], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2880]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2928]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3168], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2888]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2936]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3176], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3136]
	mov r8, QWORD PTR [rdi+3144]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3040], rax
	mov rax, QWORD PTR [rdi+3144]
	mov r8, QWORD PTR [rdi+3152]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3048], rax
	mov rax, QWORD PTR [rdi+3152]
	mov r8, QWORD PTR [rdi+3160]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3056], rax
	mov rax, QWORD PTR [rdi+3160]
	mov r8, QWORD PTR [rdi+3168]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3064], rax
	mov rax, QWORD PTR [rdi+3168]
	mov r8, QWORD PTR [rdi+3176]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3072], rax
	mov rdx, QWORD PTR [rdi+3176]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3080], rax
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3192], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3200], rdx
	mov rsi, r12
	xor rsi, rdx
	sub rsi, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3192]
	mov rax, rsi
	and rax, QWORD PTR [rdi+3200]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2848]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2896]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3136], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2856]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2904]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3144], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2864]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2912]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3152], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2872]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2920]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3160], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2880]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2928]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3168], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2888]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2936]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3176], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3136]
	mov r8, QWORD PTR [rdi+3144]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3088], rax
	mov rax, QWORD PTR [rdi+3144]
	mov r8, QWORD PTR [rdi+3152]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3096], rax
	mov rax, QWORD PTR [rdi+3152]
	mov r8, QWORD PTR [rdi+3160]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3104], rax
	mov rax, QWORD PTR [rdi+3160]
	mov r8, QWORD PTR [rdi+3168]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3112], rax
	mov rax, QWORD PTR [rdi+3168]
	mov r8, QWORD PTR [rdi+3176]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3120], rax
	mov rdx, QWORD PTR [rdi+3176]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3128], rax
	mov rax, QWORD PTR [rdi+3040]
	mov QWORD PTR [rdi+2848], rax
	mov rax, QWORD PTR [rdi+3048]
	mov QWORD PTR [rdi+2856], rax
	mov rax, QWORD PTR [rdi+3056]
	mov QWORD PTR [rdi+2864], rax
	mov rax, QWORD PTR [rdi+3064]
	mov QWORD PTR [rdi+2872], rax
	mov rax, QWORD PTR [rdi+3072]
	mov QWORD PTR [rdi+2880], rax
	mov rax, QWORD PTR [rdi+3080]
	mov QWORD PTR [rdi+2888], rax
	mov rax, QWORD PTR [rdi+3088]
	mov QWORD PTR [rdi+2896], rax
	mov rax, QWORD PTR [rdi+3096]
	mov QWORD PTR [rdi+2904], rax
	mov rax, QWORD PTR [rdi+3104]
	mov QWORD PTR [rdi+2912], rax
	mov rax, QWORD PTR [rdi+3112]
	mov QWORD PTR [rdi+2920], rax
	mov rax, QWORD PTR [rdi+3120]
	mov QWORD PTR [rdi+2928], rax
	mov rax, QWORD PTR [rdi+3128]
	mov QWORD PTR [rdi+2936], rax
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3192], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3200], rdx
	mov rsi, r10
	xor rsi, rdx
	sub rsi, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3192]
	mov rax, rsi
	and rax, QWORD PTR [rdi+3200]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2944]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2992]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3136], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2952]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3000]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3144], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2960]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3008]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3152], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2968]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3016]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3160], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2976]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3024]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3168], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2984]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3032]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3176], r8
	mov r8, r13
	xor r13d, r13d
	ret
	.cfi_endproc
	.p2align 6
