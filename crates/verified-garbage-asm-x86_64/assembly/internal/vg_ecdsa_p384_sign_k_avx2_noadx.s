// The functions of `src/internal/vg_ecdsa_p384_sign_k_avx2_noadx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_sign_k_avx2_noadx:
	call {vg_p384_setup}
	call {vg_p384_mul_base_avx2_noadx}
	mov r9d, 880
	mov r8d, 64
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 832
	call {vg_p384_copy}
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	call {vg_ecdsa_p384_sign_middle}
	mov r9d, 880
	mov r8d, 112
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 1840
	call {vg_p384_copy}
	movabs rax, 7986114184663260229
	mov QWORD PTR [rdi+4048], rax
	movabs rax, -8603390074742768039
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 8257649165167855453
	mov QWORD PTR [rdi+1512], rax
	movabs rax, -7845375356762332948
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 1742953473180835428
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 7658576042069995000
	mov QWORD PTR [rdi+1536], rax
	movabs rax, -9017383750916067680
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	call {vg_ecdsa_p384_sign_scalar}
	ret
	.p2align 6
