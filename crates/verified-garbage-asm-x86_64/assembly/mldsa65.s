// The functions of `src/mldsa65.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_keygen_vbmi2_lines:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 96
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_dot5_avx512}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_row_pack_avx2}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_bounded_streams_avx512}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_bit_pack_avx2}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_rej_bounded_poly_vbmi2}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_keccak_absorb_scratch_avx512_lines}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_keccak_pad_scratch_avx512_lines}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512_lines}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+88], rax
	call {vg_mldsa65_keygen_shared}
	add rsp, 96
	call {vg_clear_all_evex_216}
	mov eax, eax
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_keygen_vbmi2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 96
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_dot5_avx512}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_row_pack_avx2}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_bounded_streams_avx512}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_bit_pack_avx2}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_rej_bounded_poly_vbmi2}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_keccak_absorb_scratch_avx512}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_keccak_pad_scratch_avx512}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+88], rax
	call {vg_mldsa65_keygen_shared}
	add rsp, 96
	call {vg_clear_all_evex_216}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_keygen_avx512_lines:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 96
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_dot5_avx512}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_row_pack_avx2}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_bounded_streams_avx512}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_bit_pack_avx2}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_rej_bounded_poly_avx2}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_keccak_absorb_scratch_avx512_lines}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_keccak_pad_scratch_avx512_lines}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512_lines}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+88], rax
	call {vg_mldsa65_keygen_shared}
	add rsp, 96
	call {vg_clear_all_evex_216}
	mov eax, eax
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_keygen_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 96
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_dot5_avx512}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_row_pack_avx2}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_bounded_streams_avx512}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_bit_pack_avx2}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_rej_bounded_poly_avx2}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_keccak_absorb_scratch_avx512}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_keccak_pad_scratch_avx512}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+88], rax
	call {vg_mldsa65_keygen_shared}
	add rsp, 96
	call {vg_clear_all_evex_216}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_keygen_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 96
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx2}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_dot5_avx2}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_row_pack_avx2}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx2}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_bounded_streams_avx2}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx2}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_bit_pack_avx2}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_rej_bounded_poly_avx2}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_keccak_absorb_scratch_bmi2}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_keccak_pad_scratch_bmi2}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_keccak_squeeze_scratch_bmi2}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx2}
	mov QWORD PTR [rsp+88], rax
	call {vg_mldsa65_keygen_shared}
	add rsp, 96
	call {vg_clear_all_avx_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_keygen:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 96
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_dot5}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_row_pack}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_rej_ntt_poly8}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_bounded_streams}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_inv_ntt}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_bit_pack}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_rej_bounded_poly}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_keccak_absorb_scratch}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_keccak_pad_scratch}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_keccak_squeeze_scratch}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb}
	mov QWORD PTR [rsp+88], rax
	call {vg_mldsa65_keygen_shared}
	add rsp, 96
	call {vg_clear_all_sse_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_pk_tr_avx512_lines:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rdx+840], rbx
	mov QWORD PTR [rdx+848], rbp
	mov QWORD PTR [rdx+856], r12
	mov QWORD PTR [rdx+864], r13
	mov QWORD PTR [rdx+872], r14
	mov QWORD PTR [rdx+880], r15
	mov rbx, rdx
	mov r12, rdi
	mov r13, rsi
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 0
	mov r8d, 1952
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512_lines}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 48
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_avx512_lines}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 0
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_avx512_lines}
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	call {vg_clear_all_evex_216}
	xor eax, eax
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_pk_tr_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rdx+840], rbx
	mov QWORD PTR [rdx+848], rbp
	mov QWORD PTR [rdx+856], r12
	mov QWORD PTR [rdx+864], r13
	mov QWORD PTR [rdx+872], r14
	mov QWORD PTR [rdx+880], r15
	mov rbx, rdx
	mov r12, rdi
	mov r13, rsi
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 0
	mov r8d, 1952
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 48
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 0
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_avx512}
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	call {vg_clear_all_avx_216}
	xor eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_pk_tr_bmi2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rdx+840], rbx
	mov QWORD PTR [rdx+848], rbp
	mov QWORD PTR [rdx+856], r12
	mov QWORD PTR [rdx+864], r13
	mov QWORD PTR [rdx+872], r14
	mov QWORD PTR [rdx+880], r15
	mov rbx, rdx
	mov r12, rdi
	mov r13, rsi
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 0
	mov r8d, 1952
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_bmi2}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 48
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_bmi2}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 0
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_bmi2}
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	call {vg_clear_all_sse_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_pk_tr:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rdx+840], rbx
	mov QWORD PTR [rdx+848], rbp
	mov QWORD PTR [rdx+856], r12
	mov QWORD PTR [rdx+864], r13
	mov QWORD PTR [rdx+872], r14
	mov QWORD PTR [rdx+880], r15
	mov rbx, rdx
	mov r12, rdi
	mov r13, rsi
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 0
	mov r8d, 1952
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 48
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 0
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	call {vg_clear_all_sse_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_prepare_verifying_key_matrix_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_unpack_t1_avx512}
	mov QWORD PTR [rsp+16], rax
	call {vg_mldsa65_prepare_verifying_key_matrix_shared}
	add rsp, 24
	call {vg_clear_all_evex_216}
	xor eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_prepare_signing_key_matrix_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_bit_unpack_avx512}
	mov QWORD PTR [rsp+16], rax
	call {vg_mldsa65_prepare_signing_key_matrix_shared}
	add rsp, 24
	call {vg_clear_all_evex_216}
	xor eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_prepare_verifying_key_matrix_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx2}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx2}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_unpack_t1_avx2}
	mov QWORD PTR [rsp+16], rax
	call {vg_mldsa65_prepare_verifying_key_matrix_shared}
	add rsp, 24
	call {vg_clear_all_avx_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_prepare_signing_key_matrix_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx2}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx2}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_bit_unpack_avx2}
	mov QWORD PTR [rsp+16], rax
	call {vg_mldsa65_prepare_signing_key_matrix_shared}
	add rsp, 24
	call {vg_clear_all_avx_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_prepare_verifying_key_matrix:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_rej_ntt_poly8}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_unpack_t1}
	mov QWORD PTR [rsp+16], rax
	call {vg_mldsa65_prepare_verifying_key_matrix_shared}
	add rsp, 24
	call {vg_clear_all_sse_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_prepare_signing_key_matrix:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_rej_ntt_poly8}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_bit_unpack}
	mov QWORD PTR [rsp+16], rax
	call {vg_mldsa65_prepare_signing_key_matrix_shared}
	add rsp, 24
	call {vg_clear_all_sse_216}
	xor eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r9d, 0
	call {vg_mldsa65_sign_with_cache_avx512}
	call {vg_clear_all_evex_216}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_prepared_matrix_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r9, QWORD PTR [rdi+4032]
	test r9, r9
	jne 20f
	mov eax, 0
	jmp 21f
20:
	call {vg_mldsa65_sign_with_cache_avx512}
21:
	call {vg_clear_all_evex_216}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r9d, 0
	call {vg_mldsa65_sign_with_cache_avx2}
	call {vg_clear_all_avx_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_prepared_matrix_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r9, QWORD PTR [rdi+4032]
	test r9, r9
	jne 20f
	mov eax, 0
	jmp 21f
20:
	call {vg_mldsa65_sign_with_cache_avx2}
21:
	call {vg_clear_all_avx_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r9d, 0
	call {vg_mldsa65_sign_with_cache}
	call {vg_clear_all_sse_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_prepared_matrix:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r9, QWORD PTR [rdi+4032]
	test r9, r9
	jne 20f
	mov eax, 0
	jmp 21f
20:
	call {vg_mldsa65_sign_with_cache}
21:
	call {vg_clear_all_sse_216}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	call {vg_mldsa65_sign_message_core_avx512}
	add rsp, 24
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_prepared_matrix_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	call {vg_mldsa65_sign_message_prepared_matrix_core_avx512}
	add rsp, 24
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	call {vg_mldsa65_sign_message_core_avx2}
	add rsp, 24
	call {vg_clear_all_avx_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_prepared_matrix_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	call {vg_mldsa65_sign_message_prepared_matrix_core_avx2}
	add rsp, 24
	call {vg_clear_all_avx_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	call {vg_mldsa65_sign_message_core}
	add rsp, 24
	call {vg_clear_all_sse_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_prepared_matrix:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 24
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	call {vg_mldsa65_sign_message_prepared_matrix_core}
	add rsp, 24
	call {vg_clear_all_sse_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_deterministic_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 8
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	call {vg_mldsa65_sign_message_deterministic_body_avx512}
	add rsp, 8
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_prepared_deterministic_matrix_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 8
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	call {vg_mldsa65_sign_message_prepared_deterministic_matrix_body_avx512}
	add rsp, 8
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_deterministic_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 8
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	call {vg_mldsa65_sign_message_deterministic_body_avx2}
	add rsp, 8
	call {vg_clear_all_avx_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_prepared_deterministic_matrix_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 8
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	call {vg_mldsa65_sign_message_prepared_deterministic_matrix_body_avx2}
	add rsp, 8
	call {vg_clear_all_avx_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_deterministic:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 8
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	call {vg_mldsa65_sign_message_deterministic_body}
	add rsp, 8
	call {vg_clear_all_sse_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_sign_message_prepared_deterministic_matrix:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 8
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	call {vg_mldsa65_sign_message_prepared_deterministic_matrix_body}
	add rsp, 8
	call {vg_clear_all_sse_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_avx512_lines:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_mldsa_dot6_avx512}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sub_avx512}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_use_hint_pack_avx512}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_mldsa_norm_lt_avx512}
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+136], rax
	lea rax, {vg_mldsa_bit_unpack_avx512}
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_mldsa_unpack_t1_avx512}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_keccak_absorb_scratch_avx512_lines}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_keccak_pad_scratch_avx512_lines}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512_lines}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_mldsa_sample_in_ball_avx512_lines}
	mov QWORD PTR [rsp+184], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+192], rax
	call {vg_mldsa65_verify_shared}
	add rsp, 200
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_prepared_matrix_avx512_lines:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_mldsa_dot6_avx512}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sub_avx512}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_use_hint_pack_avx512}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_mldsa_norm_lt_avx512}
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+136], rax
	lea rax, {vg_mldsa_bit_unpack_avx512}
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_mldsa_unpack_t1_avx512}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_keccak_absorb_scratch_avx512_lines}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_keccak_pad_scratch_avx512_lines}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512_lines}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_mldsa_sample_in_ball_avx512_lines}
	mov QWORD PTR [rsp+184], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+192], rax
	call {vg_mldsa65_verify_prepared_matrix_shared}
	add rsp, 200
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_mldsa_dot6_avx512}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sub_avx512}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_use_hint_pack_avx512}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_mldsa_norm_lt_avx512}
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+136], rax
	lea rax, {vg_mldsa_bit_unpack_avx512}
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_mldsa_unpack_t1_avx512}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_keccak_absorb_scratch_avx512}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_keccak_pad_scratch_avx512}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_mldsa_sample_in_ball_avx512}
	mov QWORD PTR [rsp+184], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+192], rax
	call {vg_mldsa65_verify_shared}
	add rsp, 200
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_prepared_matrix_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_mldsa_dot6_avx512}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sub_avx512}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_use_hint_pack_avx512}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_mldsa_norm_lt_avx512}
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+136], rax
	lea rax, {vg_mldsa_bit_unpack_avx512}
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_mldsa_unpack_t1_avx512}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_keccak_absorb_scratch_avx512}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_keccak_pad_scratch_avx512}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_mldsa_sample_in_ball_avx512}
	mov QWORD PTR [rsp+184], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+192], rax
	call {vg_mldsa65_verify_prepared_matrix_shared}
	add rsp, 200
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx2}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx2}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_mldsa_dot6_avx2}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sub_avx2}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_use_hint_pack_avx2}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_mldsa_norm_lt_avx2}
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx2}
	mov QWORD PTR [rsp+136], rax
	lea rax, {vg_mldsa_bit_unpack_avx2}
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_mldsa_unpack_t1_avx2}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_keccak_absorb_scratch_bmi2}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_keccak_pad_scratch_bmi2}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_keccak_squeeze_scratch_bmi2}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_mldsa_sample_in_ball_bmi2}
	mov QWORD PTR [rsp+184], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx2}
	mov QWORD PTR [rsp+192], rax
	call {vg_mldsa65_verify_shared}
	add rsp, 200
	call {vg_clear_all_avx_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_prepared_matrix_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_avx2}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx2}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_mldsa_dot6_avx2}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sub_avx2}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_use_hint_pack_avx2}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_mldsa_norm_lt_avx2}
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx2}
	mov QWORD PTR [rsp+136], rax
	lea rax, {vg_mldsa_bit_unpack_avx2}
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_mldsa_unpack_t1_avx2}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_keccak_absorb_scratch_bmi2}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_keccak_pad_scratch_bmi2}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_keccak_squeeze_scratch_bmi2}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_mldsa_sample_in_ball_bmi2}
	mov QWORD PTR [rsp+184], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx2}
	mov QWORD PTR [rsp+192], rax
	call {vg_mldsa65_verify_prepared_matrix_shared}
	add rsp, 200
	call {vg_clear_all_avx_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_mldsa_inv_ntt}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_mldsa_dot6}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sub}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_use_hint_pack}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_mldsa_norm_lt}
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_mldsa_rej_ntt_poly8}
	mov QWORD PTR [rsp+136], rax
	lea rax, {vg_mldsa_bit_unpack}
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_mldsa_unpack_t1}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_keccak_absorb_scratch}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_keccak_pad_scratch}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_keccak_squeeze_scratch}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_mldsa_sample_in_ball}
	mov QWORD PTR [rsp+184], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb}
	mov QWORD PTR [rsp+192], rax
	call {vg_mldsa65_verify_shared}
	add rsp, 200
	call {vg_clear_all_sse_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_prepared_matrix:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_mldsa_inv_ntt}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_mldsa_dot6}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sub}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_use_hint_pack}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_mldsa_norm_lt}
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_mldsa_rej_ntt_poly8}
	mov QWORD PTR [rsp+136], rax
	lea rax, {vg_mldsa_bit_unpack}
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_mldsa_unpack_t1}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_keccak_absorb_scratch}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_keccak_pad_scratch}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_keccak_squeeze_scratch}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_mldsa_sample_in_ball}
	mov QWORD PTR [rsp+184], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb}
	mov QWORD PTR [rsp+192], rax
	call {vg_mldsa65_verify_prepared_matrix_shared}
	add rsp, 200
	call {vg_clear_all_sse_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_message_cached_avx512_lines:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_dot6_avx512}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_sub_avx512}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_use_hint_pack_avx512}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_norm_lt_avx512}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_mldsa_bit_unpack_avx512}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_mldsa_unpack_t1_avx512}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_keccak_absorb_scratch_avx512_lines}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_keccak_pad_scratch_avx512_lines}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512_lines}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sample_in_ball_avx512_lines}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+120], rax
	call {vg_mldsa65_verify_message_cached_shared}
	add rsp, 136
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_message_prepared_matrix_avx512_lines:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_dot6_avx512}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_sub_avx512}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_use_hint_pack_avx512}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_norm_lt_avx512}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_mldsa_bit_unpack_avx512}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_mldsa_unpack_t1_avx512}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_keccak_absorb_scratch_avx512_lines}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_keccak_pad_scratch_avx512_lines}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512_lines}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sample_in_ball_avx512_lines}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+120], rax
	call {vg_mldsa65_verify_message_prepared_matrix_shared}
	add rsp, 136
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_message_cached_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_dot6_avx512}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_sub_avx512}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_use_hint_pack_avx512}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_norm_lt_avx512}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_mldsa_bit_unpack_avx512}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_mldsa_unpack_t1_avx512}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_keccak_absorb_scratch_avx512}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_keccak_pad_scratch_avx512}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sample_in_ball_avx512}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+120], rax
	call {vg_mldsa65_verify_message_cached_shared}
	add rsp, 136
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_message_prepared_matrix_avx512:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_ntt_avx512}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_dot6_avx512}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_sub_avx512}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_use_hint_pack_avx512}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_norm_lt_avx512}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_mldsa_bit_unpack_avx512}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_mldsa_unpack_t1_avx512}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_keccak_absorb_scratch_avx512}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_keccak_pad_scratch_avx512}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sample_in_ball_avx512}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx512}
	mov QWORD PTR [rsp+120], rax
	call {vg_mldsa65_verify_message_prepared_matrix_shared}
	add rsp, 136
	call {vg_clear_all_evex_384}
	mov eax, eax
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_message_cached_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_ntt_avx2}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx2}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_dot6_avx2}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_sub_avx2}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_use_hint_pack_avx2}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_norm_lt_avx2}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx2}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_mldsa_bit_unpack_avx2}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_mldsa_unpack_t1_avx2}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_keccak_absorb_scratch_bmi2}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_keccak_pad_scratch_bmi2}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_keccak_squeeze_scratch_bmi2}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sample_in_ball_bmi2}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx2}
	mov QWORD PTR [rsp+120], rax
	call {vg_mldsa65_verify_message_cached_shared}
	add rsp, 136
	call {vg_clear_all_avx_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_message_prepared_matrix_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_ntt_avx2}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx2}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_dot6_avx2}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_sub_avx2}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_use_hint_pack_avx2}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_norm_lt_avx2}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx2}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_mldsa_bit_unpack_avx2}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_mldsa_unpack_t1_avx2}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_keccak_absorb_scratch_bmi2}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_keccak_pad_scratch_bmi2}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_keccak_squeeze_scratch_bmi2}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sample_in_ball_bmi2}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb_avx2}
	mov QWORD PTR [rsp+120], rax
	call {vg_mldsa65_verify_message_prepared_matrix_shared}
	add rsp, 136
	call {vg_clear_all_avx_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_message_cached:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_ntt}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_inv_ntt}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_dot6}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_sub}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_use_hint_pack}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_norm_lt}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_mldsa_rej_ntt_poly8}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_mldsa_bit_unpack}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_mldsa_unpack_t1}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_keccak_absorb_scratch}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_keccak_pad_scratch}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_keccak_squeeze_scratch}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sample_in_ball}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb}
	mov QWORD PTR [rsp+120], rax
	call {vg_mldsa65_verify_message_cached_shared}
	add rsp, 136
	call {vg_clear_all_sse_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_mldsa65_verify_message_prepared_matrix:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 136
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_ntt}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_inv_ntt}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_dot6}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_sub}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_use_hint_pack}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_norm_lt}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_mldsa_rej_ntt_poly8}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_mldsa_bit_unpack}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_mldsa_unpack_t1}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_keccak_absorb_scratch}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_keccak_pad_scratch}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_keccak_squeeze_scratch}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_mldsa_sample_in_ball}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_rej_ntt_poly7_absorb}
	mov QWORD PTR [rsp+120], rax
	call {vg_mldsa65_verify_message_prepared_matrix_shared}
	add rsp, 136
	call {vg_clear_all_sse_384}
	mov eax, eax
	add rsp, 8
	pop rbp
	ret
	.p2align 6
