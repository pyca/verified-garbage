// The functions of `src/internal/vg_p384_jac_add_affine.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_jac_add_affine:
	movq xmm9, r12
	movq xmm10, r13
	movq xmm11, r14
	movq xmm12, r15
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	test rdx, rdx
	je 20f
	mov r9d, 1264
	mov r8d, 736
	call {vg_p384_copy}
	mov r9d, 1360
	mov r8d, 784
	call {vg_p384_copy}
	mov r9d, 976
	mov r8d, 832
	call {vg_p384_copy}
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1024
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 1408
	mov edx, 1072
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 1408
	mov edx, 1408
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1312
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 1408
	mov edx, 1408
	mov ecx, 1360
	call {vg_p384_sub}
	call {vg_p384_jac_add_tail}
	jmp 21f
20:
	mov r9d, 880
	mov r8d, 1024
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 1072
	call {vg_p384_copy}
	mov r9d, 976
	mov r8d, 1120
	call {vg_p384_copy}
21:
	mov r9d, 736
	mov r8d, 880
	call {vg_p384_copy}
	mov r9d, 784
	mov r8d, 928
	call {vg_p384_copy}
	mov r9d, 832
	mov r8d, 976
	call {vg_p384_copy}
	movq r12, xmm9
	movq r13, xmm10
	movq r14, xmm11
	movq r15, xmm12
	ret
	.p2align 6
