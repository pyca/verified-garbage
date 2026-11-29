// The functions of `src/internal/vg_brainpoolp256r1_inv_fg.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_inv_fg:
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+2584], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+2592], rdx
	mov rbp, r10
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+2584]
	mov rax, rbp
	and rax, QWORD PTR [rdi+2592]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2296]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2336]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2304]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2344]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2312]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2352]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2552], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2320]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2360]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2560], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2328]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2368]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2568], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2536]
	mov r8, QWORD PTR [rdi+2544]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+2456], rax
	mov rax, QWORD PTR [rdi+2544]
	mov r8, QWORD PTR [rdi+2552]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+2464], rax
	mov rax, QWORD PTR [rdi+2552]
	mov r8, QWORD PTR [rdi+2560]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+2472], rax
	mov rax, QWORD PTR [rdi+2560]
	mov r8, QWORD PTR [rdi+2568]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+2480], rax
	mov rdx, QWORD PTR [rdi+2568]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+2488], rax
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+2584], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+2592], rdx
	mov rbp, r12
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+2584]
	mov rax, rbp
	and rax, QWORD PTR [rdi+2592]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2296]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2336]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2304]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2344]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2312]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2352]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2552], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2320]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2360]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2560], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2328]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2368]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2568], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2536]
	mov r8, QWORD PTR [rdi+2544]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+2496], rax
	mov rax, QWORD PTR [rdi+2544]
	mov r8, QWORD PTR [rdi+2552]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+2504], rax
	mov rax, QWORD PTR [rdi+2552]
	mov r8, QWORD PTR [rdi+2560]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+2512], rax
	mov rax, QWORD PTR [rdi+2560]
	mov r8, QWORD PTR [rdi+2568]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+2520], rax
	mov rdx, QWORD PTR [rdi+2568]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+2528], rax
	mov rax, QWORD PTR [rdi+2456]
	mov QWORD PTR [rdi+2296], rax
	mov rax, QWORD PTR [rdi+2464]
	mov QWORD PTR [rdi+2304], rax
	mov rax, QWORD PTR [rdi+2472]
	mov QWORD PTR [rdi+2312], rax
	mov rax, QWORD PTR [rdi+2480]
	mov QWORD PTR [rdi+2320], rax
	mov rax, QWORD PTR [rdi+2488]
	mov QWORD PTR [rdi+2328], rax
	mov rax, QWORD PTR [rdi+2496]
	mov QWORD PTR [rdi+2336], rax
	mov rax, QWORD PTR [rdi+2504]
	mov QWORD PTR [rdi+2344], rax
	mov rax, QWORD PTR [rdi+2512]
	mov QWORD PTR [rdi+2352], rax
	mov rax, QWORD PTR [rdi+2520]
	mov QWORD PTR [rdi+2360], rax
	mov rax, QWORD PTR [rdi+2528]
	mov QWORD PTR [rdi+2368], rax
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+2584], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+2592], rdx
	mov rbp, r10
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+2584]
	mov rax, rbp
	and rax, QWORD PTR [rdi+2592]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2376]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2416]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2384]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2424]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2392]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2432]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2552], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2400]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2440]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2560], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2408]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2448]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2568], r8
	mov r8, r13
	xor r13d, r13d
	ret
	.p2align 6
