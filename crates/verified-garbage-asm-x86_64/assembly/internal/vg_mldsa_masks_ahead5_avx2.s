// The functions of `src/internal/vg_mldsa_masks_ahead5_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_ahead5_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	add rdx, 136
	movabs r9, 1139743503363
	call {vg_mldsa_masks_core_avx2}
	mov rdx, rdi
	mov eax, 25
20:
	mov r11, QWORD PTR [rdx+2368]
	mov QWORD PTR [r9], r11
	add r9, 8
	add rdx, 64
	sub rax, 1
	jne 20b
	sub r8, 1224
	vmovdqu ymm0, YMMWORD PTR [r8+3128]
	vmovdqu YMMWORD PTR [r8+1360], ymm0
	mov rdx, r8
	mov eax, 8
21:
	vmovdqu ymm0, YMMWORD PTR [rdx+3144]
	vmovdqu YMMWORD PTR [rdx+1376], ymm0
	add rdx, 32
	sub rax, 1
	jne 21b
	vmovdqu ymm0, YMMWORD PTR [r8+1632]
	vmovdqu YMMWORD PTR [r8+2720], ymm0
	mov rdx, r8
	mov eax, 12
22:
	vmovdqu ymm0, YMMWORD PTR [rdx+1656]
	vmovdqu YMMWORD PTR [rdx+2744], ymm0
	add rdx, 32
	sub rax, 1
	jne 22b
	vmovdqu ymm0, YMMWORD PTR [r8+5304]
	vmovdqu YMMWORD PTR [r8+1632], ymm0
	mov rdx, r8
	mov eax, 12
23:
	vmovdqu ymm0, YMMWORD PTR [rdx+5328]
	vmovdqu YMMWORD PTR [rdx+1656], ymm0
	add rdx, 32
	sub rax, 1
	jne 23b
	vmovdqu ymm0, YMMWORD PTR [r8+3944]
	vmovdqu YMMWORD PTR [r8+3128], ymm0
	mov rdx, r8
	mov eax, 8
24:
	vmovdqu ymm0, YMMWORD PTR [rdx+3960]
	vmovdqu YMMWORD PTR [rdx+3144], ymm0
	add rdx, 32
	sub rax, 1
	jne 24b
	vmovdqu ymm0, YMMWORD PTR [r8+1088]
	vmovdqu YMMWORD PTR [r8+3944], ymm0
	mov rdx, r8
	mov eax, 4
25:
	vmovdqu ymm0, YMMWORD PTR [rdx+1096]
	vmovdqu YMMWORD PTR [rdx+3952], ymm0
	add rdx, 32
	sub rax, 1
	jne 25b
	vmovdqu ymm0, YMMWORD PTR [r8+4624]
	vmovdqu YMMWORD PTR [r8+680], ymm0
	mov rdx, r8
	mov eax, 21
26:
	vmovdqu ymm0, YMMWORD PTR [rdx+4632]
	vmovdqu YMMWORD PTR [rdx+688], ymm0
	add rdx, 32
	sub rax, 1
	jne 26b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
