// The functions of `src/internal/vg_inv_ifma_pass.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv_ifma_pass:
	movabs r12, 4294967296
	lea r13, QWORD PTR [r9+r12*1]
	sar r13, 33
	lea r14, QWORD PTR [r11+r12*2]
	sar r14, 34
	mov QWORD PTR [rdi+120], r9
	mov QWORD PTR [rdi+128], r11
	mov r15, r13
	mov r12, QWORD PTR [rdi+56]
	imul r15, r12
	add r15, r9
	and r15d, 2147483584
	mov r12, r14
	mov rcx, QWORD PTR [rdi+64]
	imul r12, rcx
	add r12, r11
	and r12d, -128
	mov r9, r15
	mov rcx, r12
	or rcx, QWORD PTR [rdi]
	shr r15, 6
	shr r12, 7
	mov QWORD PTR [rdi+72], r12
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	lea r12, QWORD PTR [r13+r13*1]
	neg r12
	mov QWORD PTR [rdi+104], r12
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	lea r12, QWORD PTR [r14+r14*1]
	neg r12
	mov QWORD PTR [rdi+112], r12
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	mov r12, QWORD PTR [rdi+24]
	imul r13, r12
	mov r12, QWORD PTR [rdi+120]
	and r12, -64
	shl r12, 20
	sub r12, r13
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r13, QWORD PTR [rdi+48]
	imul r12, r13
	shl r12, 32
	sar r12, 32
	add r12, r12
	neg r12
	mov QWORD PTR [rdi+88], r12
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	mov r12, QWORD PTR [rdi+24]
	imul r14, r12
	mov r12, QWORD PTR [rdi+128]
	and r12, -128
	shl r12, 19
	sub r12, r14
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov r13, QWORD PTR [rdi+48]
	imul r12, r13
	shl r12, 32
	sar r12, 32
	add r12, r12
	neg r12
	mov QWORD PTR [rdi+96], r12
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	lea r13, QWORD PTR [r15+r15*2]
	xor r13, 2
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	mov QWORD PTR [rdi+80], r13
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	mov QWORD PTR [rdi+16], r8
	movabs r12, 8589934592
	lea r13, QWORD PTR [r9+r12*1]
	sar r13, 34
	lea r14, QWORD PTR [rbx+r12*2]
	sar r14, 35
	mov r15, r13
	mov r10, QWORD PTR [rdi+72]
	imul r15, r10
	and r9, -64
	shl r9, 19
	sub r9, r15
	mov r10, QWORD PTR [rdi+80]
	imul r9, r10
	shl r9, 32
	sar r9, 32
	mov r15, r14
	mov r10, QWORD PTR [rdi+72]
	imul r15, r10
	and rbx, -128
	shl rbx, 18
	sub rbx, r15
	mov r10, QWORD PTR [rdi+80]
	imul rbx, r10
	shl rbx, 32
	sar rbx, 32
	mov r12, r9
	mov r10, QWORD PTR [rdi+88]
	imul r12, r10
	mov r11, r13
	mov r10, QWORD PTR [rdi+96]
	imul r11, r10
	add r12, r11
	mov r15, r9
	mov r10, QWORD PTR [rdi+104]
	imul r15, r10
	mov r11, r13
	mov r10, QWORD PTR [rdi+112]
	imul r11, r10
	add r15, r11
	mov rcx, rbx
	mov r10, QWORD PTR [rdi+88]
	imul rcx, r10
	mov r11, r14
	mov r10, QWORD PTR [rdi+96]
	imul r11, r10
	add rcx, r11
	mov rsi, rbx
	mov r10, QWORD PTR [rdi+104]
	imul rsi, r10
	mov r11, r14
	mov r10, QWORD PTR [rdi+112]
	imul r11, r10
	add rsi, r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], rsi
	mov QWORD PTR [rdi+176], r12
	mov QWORD PTR [rdi+184], rsi
	mov QWORD PTR [rdi+192], r15
	mov QWORD PTR [rdi+200], rcx
	mov QWORD PTR [rdi+208], r15
	mov QWORD PTR [rdi+216], rcx
	mov rax, r12
	shr rax, 63
	lea rax, QWORD PTR [rax+rax*4]
	mov rdx, rsi
	shr rdx, 63
	lea rdx, QWORD PTR [rdx+rdx*4]
	add rdx, rdx
	add rax, rdx
	kmovw k1, eax
	mov rax, r15
	shr rax, 63
	lea rax, QWORD PTR [rax+rax*4]
	mov rdx, rcx
	shr rdx, 63
	lea rdx, QWORD PTR [rdx+rdx*4]
	add rdx, rdx
	add rax, rdx
	kmovw k2, eax
	mov rax, QWORD PTR [rdi+224]
	mul r12
	mov r9, rax
	mov r13, rdx
	mov r11, r12
	sar r11, 63
	and r11, QWORD PTR [rdi+224]
	sub r13, r11
	mov rax, QWORD PTR [rdi+232]
	mul r15
	add r9, rax
	adc r13, rdx
	mov r11, r15
	sar r11, 63
	and r11, QWORD PTR [rdi+232]
	sub r13, r11
	shld r13, r9, 12
	mov r11, QWORD PTR [rdi+256]
	imul r11, r12
	add r13, r11
	mov r11, QWORD PTR [rdi+264]
	imul r11, r15
	add r13, r11
	mov r11, QWORD PTR [rdi+288]
	imul r11, r12
	mov r14, QWORD PTR [rdi+296]
	imul r14, r15
	add r11, r14
	shl r11, 52
	add r13, r11
	mov r10, r13
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	mov r9, rax
	mov r13, rdx
	mov r11, rcx
	sar r11, 63
	and r11, QWORD PTR [rdi+224]
	sub r13, r11
	mov rax, QWORD PTR [rdi+232]
	mul rsi
	add r9, rax
	adc r13, rdx
	mov r11, rsi
	sar r11, 63
	and r11, QWORD PTR [rdi+232]
	sub r13, r11
	shld r13, r9, 12
	mov r11, QWORD PTR [rdi+256]
	imul r11, rcx
	add r13, r11
	mov r11, QWORD PTR [rdi+264]
	imul r11, rsi
	add r13, r11
	mov r11, QWORD PTR [rdi+288]
	imul r11, rcx
	mov r14, QWORD PTR [rdi+296]
	imul r14, rsi
	add r11, r14
	shl r11, 52
	add r13, r11
	mov rbx, r13
	mov r9, r10
	shl r9, 38
	shr r9, 32
	mov r12, r10
	and r12d, 67108863
	shr r10, 26
	mov QWORD PTR [rdi+32], r10
	mov eax, ebx
	and eax, 67108863
	mov QWORD PTR [rdi+24], rax
	mov rax, rbx
	shr rax, 26
	mov QWORD PTR [rdi+40], rax
	shl rbx, 38
	shr rbx, 31
	or rbx, QWORD PTR [rdi]
	mov r11, QWORD PTR [rdi+16]
	xor r10d, r10d
	ret
	.p2align 6
