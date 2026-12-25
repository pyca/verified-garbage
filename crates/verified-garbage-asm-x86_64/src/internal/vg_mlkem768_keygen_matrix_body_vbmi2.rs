//! Prototype.
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mlkem768_keygen_matrix_body_vbmi2() {
    core::arch::naked_asm!(
        r#"	mov QWORD PTR [rcx+840], rbx
	mov QWORD PTR [rcx+848], rbp
	mov QWORD PTR [rcx+856], r12
	mov QWORD PTR [rcx+864], r13
	mov QWORD PTR [rcx+872], r14
	mov QWORD PTR [rcx+880], r15
	mov rbx, rcx
	mov r14, rdi
	mov r12, rsi
	mov r13, rdx
	mov r15d, 1
vmovdqu ymm0, YMMWORD PTR [r14]
vmovdqu YMMWORD PTR [rbx], ymm0
vpxor xmm0, xmm0, xmm0
vmovdqu YMMWORD PTR [rbx+32], ymm0
vmovdqu YMMWORD PTR [rbx+64], ymm0
vmovdqu YMMWORD PTR [rbx+96], ymm0
vmovdqu YMMWORD PTR [rbx+128], ymm0
vmovdqu YMMWORD PTR [rbx+160], ymm0
vmovq QWORD PTR [rbx+192], xmm0
mov eax, 0x0603
mov [rbx+32], rax
mov rax, 0x8000000000000000
mov [rbx+64], rax
mov rdi, rbx
lea rsi, [rbx+200]
call {f1}
vmovdqu ymm0, YMMWORD PTR [rbx]
vmovdqu YMMWORD PTR [rbx+1024], ymm0
vmovdqu ymm0, YMMWORD PTR [rbx+32]
vmovdqu YMMWORD PTR [rbx+1056], ymm0
lea rdi, [rbx+1024]
lea rsi, [rbx+1056]
lea rdx, [rbx+5120]
call {kg8}
	mov rdi, rbx
	add rdi, 9000
	mov rsi, rbx
	add rsi, 2048
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 9168
	mov rsi, rbx
	add rsi, 2560
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 9336
	mov rsi, rbx
	add rsi, 3072
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17192
	mov rsi, rbx
	add rsi, 3584
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17360
	mov rsi, rbx
	add rsi, 4096
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17528
	mov rsi, rbx
	add rsi, 4608
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 0
	mov rsi, r13
	add rsi, 2400
	mov rdx, rbx
	add rdx, 5120
	call {vg_mlkem16_sample8_fin3_vbmi2}
	and r15d, eax
	mov rdi, rbx
	add rdi, 102
	mov rsi, r13
	add rsi, 3936
	mov rdx, rbx
	add rdx, 13312
	call {vg_mlkem16_sample8_fin3_vbmi2}
	and r15d, eax
	xor eax, eax
	mov QWORD PTR [rbx+11840], rax
	mov QWORD PTR [rbx+11848], rax
	mov QWORD PTR [rbx+11856], rax
	mov QWORD PTR [rbx+11864], rax
	mov QWORD PTR [rbx+11872], rax
	mov QWORD PTR [rbx+11880], rax
	mov QWORD PTR [rbx+11888], rax
	mov QWORD PTR [rbx+11896], rax
	mov QWORD PTR [rbx+11904], rax
	mov QWORD PTR [rbx+11912], rax
	mov QWORD PTR [rbx+11920], rax
	mov QWORD PTR [rbx+11928], rax
	mov QWORD PTR [rbx+11936], rax
	mov QWORD PTR [rbx+11944], rax
	mov QWORD PTR [rbx+11952], rax
	mov QWORD PTR [rbx+11960], rax
	mov QWORD PTR [rbx+11968], rax
	mov QWORD PTR [rbx+11976], rax
	mov QWORD PTR [rbx+11984], rax
	mov QWORD PTR [rbx+11992], rax
	mov QWORD PTR [rbx+12000], rax
	mov QWORD PTR [rbx+12008], rax
	mov QWORD PTR [rbx+12016], rax
	mov QWORD PTR [rbx+12024], rax
	mov QWORD PTR [rbx+12032], rax
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 15360
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 2048
	mov r8, rbx
	add r8, 5120
	call {vg_mlkem768_kpke_keygen_ntt_avx512}
	test r15d, r15d
	jne 29f
	jmp 210f
29:
	mov rdi, r12
	add rdi, 0
	mov rsi, r13
	add rsi, 2400
	mov rdx, rbx
	add rdx, 15360
	mov rcx, rbx
	add rcx, 18432
	mov r8, rbx
	add r8, 5120
	call {vg_mlkem768_kpke_keygen_row_avx512}
210:
	test r15d, r15d
	jne 211f
	jmp 212f
211:
	mov rdi, r12
	add rdi, 384
	mov rsi, r13
	add rsi, 3936
	mov rdx, rbx
	add rdx, 15360
	mov rcx, rbx
	add rcx, 19456
	mov r8, rbx
	add r8, 5120
	call {vg_mlkem768_kpke_keygen_row_avx512}
212:
lea rdi, [rbx+1024]
lea rsi, [rbx+2048]
lea rdx, [rbx+5120]
mov rcx, r12
mov r8, 2207646810624
call {hashe}
	and r15d, eax
	mov rdi, r13
	add rdi, 5472
	mov rsi, rbx
	add rsi, 2048
	mov ecx, 48
218:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 218b
	test r15d, r15d
	jne 219f
	mov rdi, r13
	add rdi, 2400
	mov ecx, 144
	vpxor ymm0, ymm0, ymm0
221:
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	sub rcx, 1
	jne 221b
	xor eax, eax
	mov QWORD PTR [r13+7008], rax
	jmp 220f
219:
	mov rdi, r12
	add rdi, 768
	mov rsi, r13
	add rsi, 5472
	mov rdx, rbx
	add rdx, 15360
	mov rcx, rbx
	add rcx, 20480
	mov r8, rbx
	add r8, 5120
	call {vg_mlkem768_kpke_keygen_row_avx512}
	mov rdi, r12
	add rdi, 1152
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
222:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 222b
	mov rdi, r13
	add rdi, 1152
	mov rsi, r12
	add rsi, 0
	mov ecx, 37
223:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+8], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+24], rax
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 223b
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 11840
	mov ecx, 25
224:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 224b
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 408
	mov r8d, 776
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 96
	mov ecx, 6
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 2336
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_avx512}
	mov rdi, r13
	add rdi, 2368
	mov rsi, r14
	add rsi, 32
	mov ecx, 4
225:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 225b
	mov eax, 1
	mov QWORD PTR [r13+7008], rax
220:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
"#,
        vg_keccak_absorb_scratch_avx512 = sym crate::mldsa44::vg_keccak_absorb_scratch_avx512::vg_keccak_absorb_scratch_avx512,
        vg_keccak_pad_scratch_avx512 = sym crate::mldsa44::vg_keccak_pad_scratch_avx512::vg_keccak_pad_scratch_avx512,
        vg_keccak_squeeze_scratch_avx512 = sym crate::mldsa44::vg_keccak_squeeze_scratch_avx512::vg_keccak_squeeze_scratch_avx512,
        vg_mlkem16_cbd2_avx512 = sym crate::mlkem1024::vg_mlkem16_cbd2_avx512::vg_mlkem16_cbd2_avx512,
        vg_mlkem16_sample8_fin3_vbmi2 = sym crate::mlkem1024::vg_mlkem16_sample8_fin3_vbmi2::vg_mlkem16_sample8_fin3_vbmi2,
        vg_mlkem768_kpke_keygen_ntt_avx512 = sym crate::mlkem768::vg_mlkem768_kpke_keygen_ntt_avx512::vg_mlkem768_kpke_keygen_ntt_avx512,
        vg_mlkem768_kpke_keygen_row_avx512 = sym crate::mlkem768::vg_mlkem768_kpke_keygen_row_avx512::vg_mlkem768_kpke_keygen_row_avx512,
        hashe = sym crate::mldsa44::vg_mlkem16_sample_hashe_vbmi2::vg_mlkem16_sample_hashe_vbmi2,
        kg8 = sym crate::mldsa44::vg_mlkem_kg8_avx512::vg_mlkem_kg8_avx512,
        f1 = sym crate::mldsa44::vg_keccak_f1600_avx512::vg_keccak_f1600_avx512,
    )
}
