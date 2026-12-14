// The functions of `src/internal/vg_brainpoolp512r1_inv_mod_p.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_inv_mod_p:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov QWORD PTR [rdi+1984], rbx
	mov QWORD PTR [rdi+1992], rbp
	mov QWORD PTR [rdi+2000], r12
	mov QWORD PTR [rdi+2008], r13
	mov QWORD PTR [rdi+2016], r14
	mov QWORD PTR [rdi+2024], r15
	mov ebx, 1
	mov r14d, 20
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+4504], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+4512], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+4520], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+4528], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+4536], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+4544], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+4552], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+4560], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+4568], r8
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+4576], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+4584], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+4592], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+4600], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+4608], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+4616], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+4624], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+4632], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+4640], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+4648], r8
	mov QWORD PTR [rdi+4656], r8
	mov QWORD PTR [rdi+4664], r8
	mov QWORD PTR [rdi+4672], r8
	mov QWORD PTR [rdi+4680], r8
	mov QWORD PTR [rdi+4688], r8
	mov QWORD PTR [rdi+4696], r8
	mov QWORD PTR [rdi+4704], r8
	mov QWORD PTR [rdi+4712], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+4720], r8
	mov QWORD PTR [rdi+4728], r8
	mov QWORD PTR [rdi+4736], r8
	mov QWORD PTR [rdi+4744], r8
	mov QWORD PTR [rdi+4752], r8
	mov QWORD PTR [rdi+4760], r8
	mov QWORD PTR [rdi+4768], r8
	mov QWORD PTR [rdi+4776], r8
	mov QWORD PTR [rdi+4784], r8
	mov r8d, 1
	mov QWORD PTR [rdi+4720], r8
20:
	mov rax, QWORD PTR [rdi+4504]
	mov QWORD PTR [rdi+4936], rax
	mov rax, QWORD PTR [rdi+4576]
	mov QWORD PTR [rdi+4944], rax
	xor rbx, -1
	mov r8, QWORD PTR [rdi+4936]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+4944]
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
	mov rax, QWORD PTR [rdi+4936]
	mul r8
	mov QWORD PTR [rdi+4952], rax
	mov rax, QWORD PTR [rdi+4944]
	mul rcx
	add rax, QWORD PTR [rdi+4952]
	shr rax, 15
	mov QWORD PTR [rdi+4952], rax
	mov rax, QWORD PTR [rdi+4936]
	mul r13
	mov QWORD PTR [rdi+4936], rax
	mov rax, QWORD PTR [rdi+4944]
	mul rbp
	add rax, QWORD PTR [rdi+4936]
	shr rax, 15
	mov QWORD PTR [rdi+4944], rax
	mov rax, QWORD PTR [rdi+4952]
	mov QWORD PTR [rdi+4936], rax
	mov r9, r8
	mov r10, rcx
	mov r11, r13
	mov r12, rbp
	mov r8, QWORD PTR [rdi+4936]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+4944]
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
	mov rax, QWORD PTR [rdi+4936]
	mul r8
	mov QWORD PTR [rdi+4952], rax
	mov rax, QWORD PTR [rdi+4944]
	mul rcx
	add rax, QWORD PTR [rdi+4952]
	shr rax, 15
	mov QWORD PTR [rdi+4952], rax
	mov rax, QWORD PTR [rdi+4936]
	mul r13
	mov QWORD PTR [rdi+4936], rax
	mov rax, QWORD PTR [rdi+4944]
	mul rbp
	add rax, QWORD PTR [rdi+4936]
	shr rax, 15
	mov QWORD PTR [rdi+4944], rax
	mov rax, QWORD PTR [rdi+4952]
	mov QWORD PTR [rdi+4936], rax
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+4952], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+4952]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+4952], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+4952]
	mov r12, rax
	mov r8, QWORD PTR [rdi+4936]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+4944]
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
	mov rax, QWORD PTR [rdi+4936]
	mul r8
	mov QWORD PTR [rdi+4952], rax
	mov rax, QWORD PTR [rdi+4944]
	mul rcx
	add rax, QWORD PTR [rdi+4952]
	shr rax, 15
	mov QWORD PTR [rdi+4952], rax
	mov rax, QWORD PTR [rdi+4936]
	mul r13
	mov QWORD PTR [rdi+4936], rax
	mov rax, QWORD PTR [rdi+4944]
	mul rbp
	add rax, QWORD PTR [rdi+4936]
	shr rax, 15
	mov QWORD PTR [rdi+4944], rax
	mov rax, QWORD PTR [rdi+4952]
	mov QWORD PTR [rdi+4936], rax
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+4952], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+4952]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+4952], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+4952]
	mov r12, rax
	mov r8, QWORD PTR [rdi+4936]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+4944]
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
	mov QWORD PTR [rdi+4952], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+4952]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+4952], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+4952]
	mov r12, rax
	xor rbx, -1
	call {vg_brainpoolp512r1_inv_fg}
	mov rax, QWORD PTR [rdi+4936]
	movabs rcx, -8963515518224306235
	mul rcx
	mov rcx, rax
	mov rdx, QWORD PTR [rdi+5000]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+5008], r8
	xor ebp, ebp
	mov r8, QWORD PTR [rdi+4936]
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4936], r8
	mov r8, QWORD PTR [rdi+4944]
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4944], r8
	mov r8, QWORD PTR [rdi+4952]
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4952], r8
	mov r8, QWORD PTR [rdi+4960]
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4960], r8
	mov r8, QWORD PTR [rdi+4968]
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4968], r8
	mov r8, QWORD PTR [rdi+4976]
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4976], r8
	mov r8, QWORD PTR [rdi+4984]
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4984], r8
	mov r8, QWORD PTR [rdi+4992]
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4992], r8
	mov r8, QWORD PTR [rdi+5000]
	add r8, rbp
	mov QWORD PTR [rdi+5000], r8
	mov r8, QWORD PTR [rdi+5008]
	adc r8, 0
	mov QWORD PTR [rdi+5008], r8
	mov rax, QWORD PTR [rdi+4944]
	mov QWORD PTR [rdi+4792], rax
	mov rax, QWORD PTR [rdi+4952]
	mov QWORD PTR [rdi+4800], rax
	mov rax, QWORD PTR [rdi+4960]
	mov QWORD PTR [rdi+4808], rax
	mov rax, QWORD PTR [rdi+4968]
	mov QWORD PTR [rdi+4816], rax
	mov rax, QWORD PTR [rdi+4976]
	mov QWORD PTR [rdi+4824], rax
	mov rax, QWORD PTR [rdi+4984]
	mov QWORD PTR [rdi+4832], rax
	mov rax, QWORD PTR [rdi+4992]
	mov QWORD PTR [rdi+4840], rax
	mov rax, QWORD PTR [rdi+5000]
	mov QWORD PTR [rdi+4848], rax
	mov rax, QWORD PTR [rdi+5008]
	mov QWORD PTR [rdi+4856], rax
	call {vg_brainpoolp512r1_inv_ab}
	mov rax, QWORD PTR [rdi+4936]
	movabs rcx, -8963515518224306235
	mul rcx
	mov rcx, rax
	mov rdx, QWORD PTR [rdi+5000]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+5008], r8
	xor ebp, ebp
	mov r8, QWORD PTR [rdi+4936]
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4936], r8
	mov r8, QWORD PTR [rdi+4944]
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4944], r8
	mov r8, QWORD PTR [rdi+4952]
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4952], r8
	mov r8, QWORD PTR [rdi+4960]
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4960], r8
	mov r8, QWORD PTR [rdi+4968]
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4968], r8
	mov r8, QWORD PTR [rdi+4976]
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4976], r8
	mov r8, QWORD PTR [rdi+4984]
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4984], r8
	mov r8, QWORD PTR [rdi+4992]
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+4992], r8
	mov r8, QWORD PTR [rdi+5000]
	add r8, rbp
	mov QWORD PTR [rdi+5000], r8
	mov r8, QWORD PTR [rdi+5008]
	adc r8, 0
	mov QWORD PTR [rdi+5008], r8
	mov rax, QWORD PTR [rdi+4944]
	mov QWORD PTR [rdi+4720], rax
	mov rax, QWORD PTR [rdi+4952]
	mov QWORD PTR [rdi+4728], rax
	mov rax, QWORD PTR [rdi+4960]
	mov QWORD PTR [rdi+4736], rax
	mov rax, QWORD PTR [rdi+4968]
	mov QWORD PTR [rdi+4744], rax
	mov rax, QWORD PTR [rdi+4976]
	mov QWORD PTR [rdi+4752], rax
	mov rax, QWORD PTR [rdi+4984]
	mov QWORD PTR [rdi+4760], rax
	mov rax, QWORD PTR [rdi+4992]
	mov QWORD PTR [rdi+4768], rax
	mov rax, QWORD PTR [rdi+5000]
	mov QWORD PTR [rdi+4776], rax
	mov rax, QWORD PTR [rdi+5008]
	mov QWORD PTR [rdi+4784], rax
	mov rax, QWORD PTR [rdi+4792]
	mov QWORD PTR [rdi+4648], rax
	mov rax, QWORD PTR [rdi+4800]
	mov QWORD PTR [rdi+4656], rax
	mov rax, QWORD PTR [rdi+4808]
	mov QWORD PTR [rdi+4664], rax
	mov rax, QWORD PTR [rdi+4816]
	mov QWORD PTR [rdi+4672], rax
	mov rax, QWORD PTR [rdi+4824]
	mov QWORD PTR [rdi+4680], rax
	mov rax, QWORD PTR [rdi+4832]
	mov QWORD PTR [rdi+4688], rax
	mov rax, QWORD PTR [rdi+4840]
	mov QWORD PTR [rdi+4696], rax
	mov rax, QWORD PTR [rdi+4848]
	mov QWORD PTR [rdi+4704], rax
	mov rax, QWORD PTR [rdi+4856]
	mov QWORD PTR [rdi+4712], rax
	sub r14, 1
	jne 20b
	xor r8d, r8d
	mov QWORD PTR [rdi+4928], r8
	mov rdx, QWORD PTR [rdi+4712]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+64]
	and r8, r13
	mov QWORD PTR [rdi+4864], r8
	mov r8, QWORD PTR [rdi+72]
	and r8, r13
	mov QWORD PTR [rdi+4872], r8
	mov r8, QWORD PTR [rdi+80]
	and r8, r13
	mov QWORD PTR [rdi+4880], r8
	mov r8, QWORD PTR [rdi+88]
	and r8, r13
	mov QWORD PTR [rdi+4888], r8
	mov r8, QWORD PTR [rdi+96]
	and r8, r13
	mov QWORD PTR [rdi+4896], r8
	mov r8, QWORD PTR [rdi+104]
	and r8, r13
	mov QWORD PTR [rdi+4904], r8
	mov r8, QWORD PTR [rdi+112]
	and r8, r13
	mov QWORD PTR [rdi+4912], r8
	mov r8, QWORD PTR [rdi+120]
	and r8, r13
	mov QWORD PTR [rdi+4920], r8
	mov r8, QWORD PTR [rdi+4648]
	add r8, QWORD PTR [rdi+4864]
	mov QWORD PTR [rdi+4648], r8
	mov r8, QWORD PTR [rdi+4656]
	adc r8, QWORD PTR [rdi+4872]
	mov QWORD PTR [rdi+4656], r8
	mov r8, QWORD PTR [rdi+4664]
	adc r8, QWORD PTR [rdi+4880]
	mov QWORD PTR [rdi+4664], r8
	mov r8, QWORD PTR [rdi+4672]
	adc r8, QWORD PTR [rdi+4888]
	mov QWORD PTR [rdi+4672], r8
	mov r8, QWORD PTR [rdi+4680]
	adc r8, QWORD PTR [rdi+4896]
	mov QWORD PTR [rdi+4680], r8
	mov r8, QWORD PTR [rdi+4688]
	adc r8, QWORD PTR [rdi+4904]
	mov QWORD PTR [rdi+4688], r8
	mov r8, QWORD PTR [rdi+4696]
	adc r8, QWORD PTR [rdi+4912]
	mov QWORD PTR [rdi+4696], r8
	mov r8, QWORD PTR [rdi+4704]
	adc r8, QWORD PTR [rdi+4920]
	mov QWORD PTR [rdi+4704], r8
	mov r8, QWORD PTR [rdi+4712]
	adc r8, QWORD PTR [rdi+4928]
	mov QWORD PTR [rdi+4712], r8
	mov r13, -1
	mov r8, QWORD PTR [rdi+64]
	and r8, r13
	mov QWORD PTR [rdi+4864], r8
	mov r8, QWORD PTR [rdi+72]
	and r8, r13
	mov QWORD PTR [rdi+4872], r8
	mov r8, QWORD PTR [rdi+80]
	and r8, r13
	mov QWORD PTR [rdi+4880], r8
	mov r8, QWORD PTR [rdi+88]
	and r8, r13
	mov QWORD PTR [rdi+4888], r8
	mov r8, QWORD PTR [rdi+96]
	and r8, r13
	mov QWORD PTR [rdi+4896], r8
	mov r8, QWORD PTR [rdi+104]
	and r8, r13
	mov QWORD PTR [rdi+4904], r8
	mov r8, QWORD PTR [rdi+112]
	and r8, r13
	mov QWORD PTR [rdi+4912], r8
	mov r8, QWORD PTR [rdi+120]
	and r8, r13
	mov QWORD PTR [rdi+4920], r8
	mov r8, QWORD PTR [rdi+4648]
	sub r8, QWORD PTR [rdi+4864]
	mov QWORD PTR [rdi+4648], r8
	mov r8, QWORD PTR [rdi+4656]
	sbb r8, QWORD PTR [rdi+4872]
	mov QWORD PTR [rdi+4656], r8
	mov r8, QWORD PTR [rdi+4664]
	sbb r8, QWORD PTR [rdi+4880]
	mov QWORD PTR [rdi+4664], r8
	mov r8, QWORD PTR [rdi+4672]
	sbb r8, QWORD PTR [rdi+4888]
	mov QWORD PTR [rdi+4672], r8
	mov r8, QWORD PTR [rdi+4680]
	sbb r8, QWORD PTR [rdi+4896]
	mov QWORD PTR [rdi+4680], r8
	mov r8, QWORD PTR [rdi+4688]
	sbb r8, QWORD PTR [rdi+4904]
	mov QWORD PTR [rdi+4688], r8
	mov r8, QWORD PTR [rdi+4696]
	sbb r8, QWORD PTR [rdi+4912]
	mov QWORD PTR [rdi+4696], r8
	mov r8, QWORD PTR [rdi+4704]
	sbb r8, QWORD PTR [rdi+4920]
	mov QWORD PTR [rdi+4704], r8
	mov r8, QWORD PTR [rdi+4712]
	sbb r8, QWORD PTR [rdi+4928]
	mov QWORD PTR [rdi+4712], r8
	mov rdx, QWORD PTR [rdi+4712]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+64]
	and r8, r13
	mov QWORD PTR [rdi+4864], r8
	mov r8, QWORD PTR [rdi+72]
	and r8, r13
	mov QWORD PTR [rdi+4872], r8
	mov r8, QWORD PTR [rdi+80]
	and r8, r13
	mov QWORD PTR [rdi+4880], r8
	mov r8, QWORD PTR [rdi+88]
	and r8, r13
	mov QWORD PTR [rdi+4888], r8
	mov r8, QWORD PTR [rdi+96]
	and r8, r13
	mov QWORD PTR [rdi+4896], r8
	mov r8, QWORD PTR [rdi+104]
	and r8, r13
	mov QWORD PTR [rdi+4904], r8
	mov r8, QWORD PTR [rdi+112]
	and r8, r13
	mov QWORD PTR [rdi+4912], r8
	mov r8, QWORD PTR [rdi+120]
	and r8, r13
	mov QWORD PTR [rdi+4920], r8
	mov r8, QWORD PTR [rdi+4648]
	add r8, QWORD PTR [rdi+4864]
	mov QWORD PTR [rdi+4648], r8
	mov r8, QWORD PTR [rdi+4656]
	adc r8, QWORD PTR [rdi+4872]
	mov QWORD PTR [rdi+4656], r8
	mov r8, QWORD PTR [rdi+4664]
	adc r8, QWORD PTR [rdi+4880]
	mov QWORD PTR [rdi+4664], r8
	mov r8, QWORD PTR [rdi+4672]
	adc r8, QWORD PTR [rdi+4888]
	mov QWORD PTR [rdi+4672], r8
	mov r8, QWORD PTR [rdi+4680]
	adc r8, QWORD PTR [rdi+4896]
	mov QWORD PTR [rdi+4680], r8
	mov r8, QWORD PTR [rdi+4688]
	adc r8, QWORD PTR [rdi+4904]
	mov QWORD PTR [rdi+4688], r8
	mov r8, QWORD PTR [rdi+4696]
	adc r8, QWORD PTR [rdi+4912]
	mov QWORD PTR [rdi+4696], r8
	mov r8, QWORD PTR [rdi+4704]
	adc r8, QWORD PTR [rdi+4920]
	mov QWORD PTR [rdi+4704], r8
	mov r8, QWORD PTR [rdi+4712]
	adc r8, QWORD PTR [rdi+4928]
	mov QWORD PTR [rdi+4712], r8
	mov rdx, QWORD PTR [rdi+4504]
	mov rcx, rdx
	shr rcx, 63
	xor eax, eax
	sub rax, rcx
	mov rcx, rax
	movabs rax, -915121287360358027
	movabs rdx, 3845381718881955710
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4792], rax
	movabs rax, 4312762184825649879
	movabs rdx, -1393867573220766803
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4800], rax
	movabs rax, -7947110698026724270
	movabs rdx, 2096267562772491411
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4808], rax
	movabs rax, -2229901008196558112
	movabs rdx, -7187799810649504414
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4816], rax
	movabs rax, 2117924613307619492
	movabs rdx, -5116305146926518324
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4824], rax
	movabs rax, -6558142697589720567
	movabs rdx, 2752756815416662021
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4832], rax
	movabs rax, 1604780380389781070
	movabs rdx, 2994774374929911225
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4840], rax
	movabs rax, -7077973026892301150
	movabs rdx, 943399326772627433
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4848], rax
	mov r12, 4648
	mov r13, 4792
	mov r14, 1920
	call {vg_brainpoolp512r1_mul_p}
	mov rbx, QWORD PTR [rdi+1984]
	mov rbp, QWORD PTR [rdi+1992]
	mov r12, QWORD PTR [rdi+2000]
	mov r13, QWORD PTR [rdi+2008]
	mov r14, QWORD PTR [rdi+2016]
	mov r15, QWORD PTR [rdi+2024]
	ret
	.cfi_endproc
	.p2align 6
