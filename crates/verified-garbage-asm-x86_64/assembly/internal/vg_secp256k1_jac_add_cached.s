// The functions of `src/internal/vg_secp256k1_jac_add_cached.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_jac_add_cached:
	movq xmm9, r12
	movq xmm10, r13
	movq xmm11, r14
	movq xmm12, r15
	mov rdx, QWORD PTR [rdi+576]
	or rdx, QWORD PTR [rdi+584]
	or rdx, QWORD PTR [rdi+592]
	or rdx, QWORD PTR [rdi+600]
	test rdx, rdx
	je 20f
	mov rdx, QWORD PTR [rdi+768]
	or rdx, QWORD PTR [rdi+776]
	or rdx, QWORD PTR [rdi+784]
	or rdx, QWORD PTR [rdi+792]
	test rdx, rdx
	je 22f
	mov r14d, 576
	movabs r15, -6916966077687659776
	call {vg_secp256k1_mul_at}
	mov r14d, 576
	movabs r15, 2306687434143826496
	call {vg_secp256k1_mul_at}
	mov r14d, 512
	movabs r15, 6918373452571219232
	call {vg_secp256k1_mul_at}
	mov r14d, 704
	movabs r15, -9222527611924643040
	call {vg_secp256k1_mul_at}
	mov r14d, 544
	movabs r15, -6916684602710944448
	call {vg_secp256k1_mul_at}
	mov r14d, 736
	movabs r15, -4610841593497255360
	call {vg_secp256k1_mul_at}
	mov r14d, 960
	movabs r15, -4610841593497255136
	call {vg_secp256k1_mul_at}
	mov r14d, 896
	mov r15d, 864
	mov r13d, 896
	call {vg_secp256k1_sub_at}
	mov r14d, 960
	mov r15d, 928
	mov r13d, 960
	call {vg_secp256k1_sub_at}
	call {vg_secp256k1_jac_add_tail}
	jmp 23f
22:
	mov r14d, 608
	mov r15d, 512
	call {vg_secp256k1_copy}
	mov r14d, 640
	mov r15d, 544
	call {vg_secp256k1_copy}
	mov r14d, 672
	mov r15d, 576
	call {vg_secp256k1_copy}
23:
	jmp 21f
20:
	mov r14d, 608
	mov r15d, 704
	call {vg_secp256k1_copy}
	mov r14d, 640
	mov r15d, 736
	call {vg_secp256k1_copy}
	mov r14d, 672
	mov r15d, 768
	call {vg_secp256k1_copy}
21:
	mov r14d, 512
	mov r15d, 608
	call {vg_secp256k1_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_secp256k1_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_secp256k1_copy}
	movq r12, xmm9
	movq r13, xmm10
	movq r14, xmm11
	movq r15, xmm12
	ret
	.p2align 6
