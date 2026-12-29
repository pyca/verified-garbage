// The functions of `src/slhdsa_sha2_128s.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen_avx512_shani:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	lea rax, {vg_slhdsa_sha2_thash4_n16_shani}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_slhdsa_sha2_wots4_n16_avx512_s136}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_sha256_compress_shani}
	mov QWORD PTR [rsp+128], rax
	call {vg_slhdsa_sha2_128s_keygen_shared}
	add rsp, 136
	call {vg_clear_all_evex_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_avx512_shani:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16_shani}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_wots4_n16_avx512_s136}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_sha2_forsleaves_128s_avx512_s136}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress_shani}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_sign_shared}
	add rsp, 64
	call {vg_clear_all_evex_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic_avx512_shani:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	lea rax, {vg_slhdsa_sha2_128s_sign_body_s48}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16_shani}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_wots4_n16_avx512_s136}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_sha2_forsleaves_128s_avx512_s136}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress_shani}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_sign_deterministic_shared}
	add rsp, 64
	call {vg_clear_all_evex_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_verify_avx512_shani:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16_shani}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_thash1_n16_shani}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_sha2_chains_n16_avx512_s112}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress_shani}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_verify_shared}
	add rsp, 64
	call {vg_clear_all_evex_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_keygen_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_slhdsa_sha2_wots4_n16_avx512_s136}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+128], rax
	call {vg_slhdsa_sha2_128s_keygen_shared}
	add rsp, 136
	call {vg_clear_all_evex_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_wots4_n16_avx512_s136}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_sha2_forsleaves_128s_avx512_s136}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_sign_shared}
	add rsp, 64
	call {vg_clear_all_evex_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	lea rax, {vg_slhdsa_sha2_128s_sign_body_s48}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_wots4_n16_avx512_s136}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_sha2_forsleaves_128s_avx512_s136}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_sign_deterministic_shared}
	add rsp, 64
	call {vg_clear_all_evex_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_verify_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_thash1_n16}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_sha2_chains_n16_avx512_s112}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_verify_shared}
	add rsp, 64
	call {vg_clear_all_evex_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_keygen_shani:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	lea rax, {vg_slhdsa_sha2_thash4_n16_shani}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_slhdsa_wots4_n16_s136}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_sha256_compress_shani}
	mov QWORD PTR [rsp+128], rax
	call {vg_slhdsa_sha2_128s_keygen_shared}
	add rsp, 136
	call {vg_clear_all_sse_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_shani:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16_shani}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_wots4_n16_s136}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_forsleaves_128s_s136}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress_shani}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_sign_shared}
	add rsp, 64
	call {vg_clear_all_sse_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic_shani:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	lea rax, {vg_slhdsa_sha2_128s_sign_body_s48}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16_shani}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_wots4_n16_s136}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_forsleaves_128s_s136}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress_shani}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_sign_deterministic_shared}
	add rsp, 64
	call {vg_clear_all_sse_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_verify_shani:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16_shani}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_thash1_n16_shani}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_chains_n16_s112}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress_shani}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_verify_shared}
	add rsp, 64
	call {vg_clear_all_sse_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_keygen_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_slhdsa_sha2_wots4_n16_avx2_s136}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+128], rax
	call {vg_slhdsa_sha2_128s_keygen_shared}
	add rsp, 136
	call {vg_clear_all_avx_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_wots4_n16_avx2_s136}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_sha2_forsleaves_128s_avx2_s136}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_sign_shared}
	add rsp, 64
	call {vg_clear_all_avx_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	lea rax, {vg_slhdsa_sha2_128s_sign_body_s48}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_wots4_n16_avx2_s136}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_sha2_forsleaves_128s_avx2_s136}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_sign_deterministic_shared}
	add rsp, 64
	call {vg_clear_all_avx_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_verify_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_thash1_n16}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_sha2_chains_n16_avx2_s112}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_verify_shared}
	add rsp, 64
	call {vg_clear_all_avx_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_keygen:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_slhdsa_wots4_n16_s136}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+128], rax
	call {vg_slhdsa_sha2_128s_keygen_shared}
	add rsp, 136
	call {vg_clear_all_sse_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_wots4_n16_s136}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_forsleaves_128s_s136}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_sign_shared}
	add rsp, 64
	call {vg_clear_all_sse_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	lea rax, {vg_slhdsa_sha2_128s_sign_body_s48}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_wots4_n16_s136}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_forsleaves_128s_s136}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_sign_deterministic_shared}
	add rsp, 64
	call {vg_clear_all_sse_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_verify:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_sha2_thash4_n16}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_slhdsa_sha2_thash1_n16}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_slhdsa_chains_n16_s112}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_sha256_compress}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+56], rax
	call {vg_slhdsa_sha2_128s_verify_shared}
	add rsp, 64
	call {vg_clear_all_sse_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_public_key:
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [rsi+24], rax
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	ret
	.p2align 6
