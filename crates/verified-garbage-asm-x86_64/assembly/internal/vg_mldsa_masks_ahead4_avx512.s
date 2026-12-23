// The functions of `src/internal/vg_mldsa_masks_ahead4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_ahead4_avx512:
	add rdx, 544
	movabs r9, 41879081984
	call {vg_mldsa_masks_core_avx512}
	mov rdx, rdi
	mov eax, 25
20:
	mov r11, QWORD PTR [rdx]
	mov QWORD PTR [r9], r11
	add r9, 8
	add rdx, 32
	sub rax, 1
	jne 20b
	sub r8, 1496
	vmovdqu ymm0, YMMWORD PTR [r8+3536]
	vmovdqu YMMWORD PTR [r8+1360], ymm0
	mov rdx, r8
	mov eax, 8
21:
	vmovdqu ymm0, YMMWORD PTR [rdx+3552]
	vmovdqu YMMWORD PTR [rdx+1376], ymm0
	add rdx, 32
	sub rax, 1
	jne 21b
	vmovdqu ymm0, YMMWORD PTR [r8+2584]
	vmovdqu YMMWORD PTR [r8+1632], ymm0
	mov rdx, r8
	mov eax, 12
22:
	vmovdqu ymm0, YMMWORD PTR [rdx+2608]
	vmovdqu YMMWORD PTR [rdx+1656], ymm0
	add rdx, 32
	sub rax, 1
	jne 22b
	vmovdqu ymm0, YMMWORD PTR [r8+5848]
	vmovdqu YMMWORD PTR [r8+2584], ymm0
	mov rdx, r8
	mov eax, 4
23:
	vmovdqu ymm0, YMMWORD PTR [rdx+5856]
	vmovdqu YMMWORD PTR [rdx+2592], ymm0
	add rdx, 32
	sub rax, 1
	jne 23b
	vmovdqu ymm0, YMMWORD PTR [r8+5032]
	vmovdqu YMMWORD PTR [r8+680], ymm0
	mov rdx, r8
	mov eax, 21
24:
	vmovdqu ymm0, YMMWORD PTR [rdx+5040]
	vmovdqu YMMWORD PTR [rdx+688], ymm0
	add rdx, 32
	sub rax, 1
	jne 24b
	vmovdqu ymm0, YMMWORD PTR [r8+3808]
	vmovdqu YMMWORD PTR [r8+2720], ymm0
	mov rdx, r8
	mov eax, 21
25:
	vmovdqu ymm0, YMMWORD PTR [rdx+3816]
	vmovdqu YMMWORD PTR [rdx+2728], ymm0
	add rdx, 32
	sub rax, 1
	jne 25b
	vzeroupper
	ret
	.p2align 6
