// The functions of `src/internal/vg_mldsa44_sign_with_cache_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_sign_with_cache_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 152
	.cfi_def_cfa_offset 160
	test byte ptr [rsp], 0
	lea rax, {vg_mldsa_ntt_from_avx512}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_mldsa_montgomery_inv_ntt_avx512}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_mldsa_dot4_avx512}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_mldsa_rej_ntt_poly8_avx512}
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_mldsa_masks_ahead4_avx512}
	mov QWORD PTR [rsp+32], rax
	lea rax, {vg_mldsa_high_pack_avx2}
	mov QWORD PTR [rsp+40], rax
	lea rax, {vg_mldsa_low_bits_avx512}
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_mldsa_norm_lt_avx512}
	mov QWORD PTR [rsp+56], rax
	lea rax, {vg_mldsa_hint_t0_avx512}
	mov QWORD PTR [rsp+64], rax
	lea rax, {vg_mldsa_add_windows_avx512}
	mov QWORD PTR [rsp+72], rax
	lea rax, {vg_mldsa_bit_unpack_avx512}
	mov QWORD PTR [rsp+80], rax
	lea rax, {vg_mldsa_bit_pack_avx2}
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_keccak_absorb_scratch_avx512}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_keccak_pad_scratch_avx512}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_keccak_squeeze_scratch_avx512}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_mldsa_sample_in_ball_avx512}
	mov QWORD PTR [rsp+120], rax
	lea rax, {vg_mldsa_small_table2_avx512}
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_mldsa_windows_avx512}
	mov QWORD PTR [rsp+136], rax
	mov r10d, 1
	call {vg_mldsa44_sign_with_cache_body}
	add rsp, 152
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
