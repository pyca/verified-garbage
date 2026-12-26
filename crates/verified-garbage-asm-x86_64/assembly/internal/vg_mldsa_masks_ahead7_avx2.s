// The functions of `src/internal/vg_mldsa_masks_ahead7_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_ahead7_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	add rdx, 544
	movabs r9, 55500459801051616
	call {vg_mldsa_masks_core_avx2}
	mov rdx, rdi
	mov eax, 25
20:
	mov r11, QWORD PTR [rdx+2384]
	mov QWORD PTR [r9], r11
	add r9, 8
	add rdx, 64
	sub rax, 1
	jne 20b
	sub r8, 2040
	vmovdqu ymm0, YMMWORD PTR [r8+5032]
	vmovdqu YMMWORD PTR [r8+680], ymm0
	mov rdx, r8
	mov eax, 4
21:
	vmovdqu ymm0, YMMWORD PTR [rdx+5040]
	vmovdqu YMMWORD PTR [rdx+688], ymm0
	add rdx, 32
	sub rax, 1
	jne 21b
	vmovdqu ymm0, YMMWORD PTR [r8+2992]
	vmovdqu YMMWORD PTR [r8+816], ymm0
	mov rdx, r8
	mov eax, 17
22:
	vmovdqu ymm0, YMMWORD PTR [rdx+2992]
	vmovdqu YMMWORD PTR [rdx+816], ymm0
	add rdx, 32
	sub rax, 1
	jne 22b
	vmovdqu ymm0, YMMWORD PTR [r8+4624]
	vmovdqu YMMWORD PTR [r8+2992], ymm0
	mov rdx, r8
	mov eax, 12
23:
	vmovdqu ymm0, YMMWORD PTR [rdx+4648]
	vmovdqu YMMWORD PTR [rdx+3016], ymm0
	add rdx, 32
	sub rax, 1
	jne 23b
	vmovdqu ymm0, YMMWORD PTR [r8+1768]
	vmovdqu YMMWORD PTR [r8+4624], ymm0
	mov rdx, r8
	mov eax, 4
24:
	vmovdqu ymm0, YMMWORD PTR [rdx+1776]
	vmovdqu YMMWORD PTR [rdx+4632], ymm0
	add rdx, 32
	sub rax, 1
	jne 24b
	vmovdqu ymm0, YMMWORD PTR [r8+3536]
	vmovdqu YMMWORD PTR [r8+1360], ymm0
	mov rdx, r8
	mov eax, 17
25:
	vmovdqu ymm0, YMMWORD PTR [rdx+3536]
	vmovdqu YMMWORD PTR [rdx+1360], ymm0
	add rdx, 32
	sub rax, 1
	jne 25b
	vmovdqu ymm0, YMMWORD PTR [r8+5168]
	vmovdqu YMMWORD PTR [r8+3400], ymm0
	mov rdx, r8
	mov eax, 21
26:
	vmovdqu ymm0, YMMWORD PTR [rdx+5176]
	vmovdqu YMMWORD PTR [rdx+3408], ymm0
	add rdx, 32
	sub rax, 1
	jne 26b
	vmovdqu ymm0, YMMWORD PTR [r8+5848]
	vmovdqu YMMWORD PTR [r8+4760], ymm0
	mov rdx, r8
	mov eax, 21
27:
	vmovdqu ymm0, YMMWORD PTR [rdx+5856]
	vmovdqu YMMWORD PTR [rdx+4768], ymm0
	add rdx, 32
	sub rax, 1
	jne 27b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
