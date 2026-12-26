// The functions of `src/internal/vg_mldsa_masks_ahead4_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_ahead4_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	test r9, r9
	jne 20f
	mov r10, rdx
	mov rsi, r8
	add rsi, 3968
	mov r11d, 0
	mov rdx, rsi
	mov eax, 85
22:
	mov QWORD PTR [rdx], r11
	add rdx, 8
	sub rax, 1
	jne 22b
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [rsi+48], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [rdi+64]
	add rax, 2031619
	mov QWORD PTR [rsi+64], rax
	movabs rax, -9223372036854775808
	mov QWORD PTR [rsi+128], rax
	mov rdx, r10
	add rdx, 544
	mov r9, 33554432
	call {vg_mldsa_masks_core_avx2}
	mov rdx, rdi
	mov eax, 25
23:
	mov r11, QWORD PTR [rdx]
	mov QWORD PTR [r9], r11
	add r9, 8
	add rdx, 32
	sub rax, 1
	jne 23b
	sub r8, 1224
	vmovdqu ymm0, YMMWORD PTR [r8+544]
	vmovdqu YMMWORD PTR [r8+2720], ymm0
	mov rdx, r8
	mov eax, 21
24:
	vmovdqu ymm0, YMMWORD PTR [rdx+552]
	vmovdqu YMMWORD PTR [rdx+2728], ymm0
	add rdx, 32
	sub rax, 1
	jne 24b
	vmovdqu ymm0, YMMWORD PTR [r8+5032]
	vmovdqu YMMWORD PTR [r8+680], ymm0
	mov rdx, r8
	mov eax, 21
25:
	vmovdqu ymm0, YMMWORD PTR [rdx+5040]
	vmovdqu YMMWORD PTR [rdx+688], ymm0
	add rdx, 32
	sub rax, 1
	jne 25b
	vmovdqu ymm0, YMMWORD PTR [r8+3536]
	vmovdqu YMMWORD PTR [r8+1360], ymm0
	mov rdx, r8
	mov eax, 21
26:
	vmovdqu ymm0, YMMWORD PTR [rdx+3544]
	vmovdqu YMMWORD PTR [rdx+1368], ymm0
	add rdx, 32
	sub rax, 1
	jne 26b
	vzeroupper
	jmp 21f
20:
	add rdx, 544
	movabs r9, 41879081984
	call {vg_mldsa_masks_core_avx2}
	mov rdx, rdi
	mov eax, 25
27:
	mov r11, QWORD PTR [rdx]
	mov QWORD PTR [r9], r11
	add r9, 8
	add rdx, 32
	sub rax, 1
	jne 27b
	sub r8, 1496
	vmovdqu ymm0, YMMWORD PTR [r8+3536]
	vmovdqu YMMWORD PTR [r8+1360], ymm0
	mov rdx, r8
	mov eax, 8
28:
	vmovdqu ymm0, YMMWORD PTR [rdx+3552]
	vmovdqu YMMWORD PTR [rdx+1376], ymm0
	add rdx, 32
	sub rax, 1
	jne 28b
	vmovdqu ymm0, YMMWORD PTR [r8+2584]
	vmovdqu YMMWORD PTR [r8+1632], ymm0
	mov rdx, r8
	mov eax, 12
29:
	vmovdqu ymm0, YMMWORD PTR [rdx+2608]
	vmovdqu YMMWORD PTR [rdx+1656], ymm0
	add rdx, 32
	sub rax, 1
	jne 29b
	vmovdqu ymm0, YMMWORD PTR [r8+5848]
	vmovdqu YMMWORD PTR [r8+2584], ymm0
	mov rdx, r8
	mov eax, 4
210:
	vmovdqu ymm0, YMMWORD PTR [rdx+5856]
	vmovdqu YMMWORD PTR [rdx+2592], ymm0
	add rdx, 32
	sub rax, 1
	jne 210b
	vmovdqu ymm0, YMMWORD PTR [r8+5032]
	vmovdqu YMMWORD PTR [r8+680], ymm0
	mov rdx, r8
	mov eax, 21
211:
	vmovdqu ymm0, YMMWORD PTR [rdx+5040]
	vmovdqu YMMWORD PTR [rdx+688], ymm0
	add rdx, 32
	sub rax, 1
	jne 211b
	vmovdqu ymm0, YMMWORD PTR [r8+3808]
	vmovdqu YMMWORD PTR [r8+2720], ymm0
	mov rdx, r8
	mov eax, 21
212:
	vmovdqu ymm0, YMMWORD PTR [rdx+3816]
	vmovdqu YMMWORD PTR [rdx+2728], ymm0
	add rdx, 32
	sub rax, 1
	jne 212b
	vzeroupper
21:
	ret
	.cfi_endproc
	.p2align 6
