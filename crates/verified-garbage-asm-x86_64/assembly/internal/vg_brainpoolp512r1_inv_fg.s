// The functions of `src/internal/vg_brainpoolp512r1_inv_fg.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_inv_fg:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r13
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5016], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5024], rdx
	mov rsi, r10
	xor rsi, rdx
	sub rsi, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5016]
	mov rax, rsi
	and rax, QWORD PTR [rdi+5024]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4504]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4576]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4936], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4512]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4584]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4944], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4520]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4592]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4952], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4528]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4600]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4960], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4536]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4608]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4968], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4544]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4616]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4976], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4552]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4624]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4984], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4560]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4632]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4992], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4568]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4640]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5000], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4936]
	mov r8, QWORD PTR [rdi+4944]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4792], rax
	mov rax, QWORD PTR [rdi+4944]
	mov r8, QWORD PTR [rdi+4952]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4800], rax
	mov rax, QWORD PTR [rdi+4952]
	mov r8, QWORD PTR [rdi+4960]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4808], rax
	mov rax, QWORD PTR [rdi+4960]
	mov r8, QWORD PTR [rdi+4968]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4816], rax
	mov rax, QWORD PTR [rdi+4968]
	mov r8, QWORD PTR [rdi+4976]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4824], rax
	mov rax, QWORD PTR [rdi+4976]
	mov r8, QWORD PTR [rdi+4984]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4832], rax
	mov rax, QWORD PTR [rdi+4984]
	mov r8, QWORD PTR [rdi+4992]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4840], rax
	mov rax, QWORD PTR [rdi+4992]
	mov r8, QWORD PTR [rdi+5000]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4848], rax
	mov rdx, QWORD PTR [rdi+5000]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4856], rax
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5016], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5024], rdx
	mov rsi, r12
	xor rsi, rdx
	sub rsi, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5016]
	mov rax, rsi
	and rax, QWORD PTR [rdi+5024]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4504]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4576]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4936], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4512]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4584]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4944], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4520]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4592]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4952], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4528]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4600]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4960], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4536]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4608]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4968], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4544]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4616]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4976], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4552]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4624]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4984], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4560]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4632]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4992], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4568]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4640]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5000], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4936]
	mov r8, QWORD PTR [rdi+4944]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4864], rax
	mov rax, QWORD PTR [rdi+4944]
	mov r8, QWORD PTR [rdi+4952]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4872], rax
	mov rax, QWORD PTR [rdi+4952]
	mov r8, QWORD PTR [rdi+4960]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4880], rax
	mov rax, QWORD PTR [rdi+4960]
	mov r8, QWORD PTR [rdi+4968]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4888], rax
	mov rax, QWORD PTR [rdi+4968]
	mov r8, QWORD PTR [rdi+4976]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4896], rax
	mov rax, QWORD PTR [rdi+4976]
	mov r8, QWORD PTR [rdi+4984]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4904], rax
	mov rax, QWORD PTR [rdi+4984]
	mov r8, QWORD PTR [rdi+4992]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4912], rax
	mov rax, QWORD PTR [rdi+4992]
	mov r8, QWORD PTR [rdi+5000]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4920], rax
	mov rdx, QWORD PTR [rdi+5000]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+4928], rax
	mov rax, QWORD PTR [rdi+4792]
	mov QWORD PTR [rdi+4504], rax
	mov rax, QWORD PTR [rdi+4800]
	mov QWORD PTR [rdi+4512], rax
	mov rax, QWORD PTR [rdi+4808]
	mov QWORD PTR [rdi+4520], rax
	mov rax, QWORD PTR [rdi+4816]
	mov QWORD PTR [rdi+4528], rax
	mov rax, QWORD PTR [rdi+4824]
	mov QWORD PTR [rdi+4536], rax
	mov rax, QWORD PTR [rdi+4832]
	mov QWORD PTR [rdi+4544], rax
	mov rax, QWORD PTR [rdi+4840]
	mov QWORD PTR [rdi+4552], rax
	mov rax, QWORD PTR [rdi+4848]
	mov QWORD PTR [rdi+4560], rax
	mov rax, QWORD PTR [rdi+4856]
	mov QWORD PTR [rdi+4568], rax
	mov rax, QWORD PTR [rdi+4864]
	mov QWORD PTR [rdi+4576], rax
	mov rax, QWORD PTR [rdi+4872]
	mov QWORD PTR [rdi+4584], rax
	mov rax, QWORD PTR [rdi+4880]
	mov QWORD PTR [rdi+4592], rax
	mov rax, QWORD PTR [rdi+4888]
	mov QWORD PTR [rdi+4600], rax
	mov rax, QWORD PTR [rdi+4896]
	mov QWORD PTR [rdi+4608], rax
	mov rax, QWORD PTR [rdi+4904]
	mov QWORD PTR [rdi+4616], rax
	mov rax, QWORD PTR [rdi+4912]
	mov QWORD PTR [rdi+4624], rax
	mov rax, QWORD PTR [rdi+4920]
	mov QWORD PTR [rdi+4632], rax
	mov rax, QWORD PTR [rdi+4928]
	mov QWORD PTR [rdi+4640], rax
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5016], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5024], rdx
	mov rsi, r10
	xor rsi, rdx
	sub rsi, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5016]
	mov rax, rsi
	and rax, QWORD PTR [rdi+5024]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4648]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4720]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4936], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4656]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4728]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4944], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4664]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4736]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4952], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4672]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4744]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4960], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4680]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4752]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4968], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4688]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4760]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4976], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4696]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4768]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4984], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4704]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4776]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4992], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4712]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4784]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5000], r8
	mov r8, r13
	xor r13d, r13d
	ret
	.cfi_endproc
	.p2align 6
