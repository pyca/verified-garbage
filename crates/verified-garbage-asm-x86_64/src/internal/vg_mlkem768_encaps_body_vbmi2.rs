//! Prototype.
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mlkem768_encaps_body_vbmi2() {
    core::arch::naked_asm!(
        r#"	mov QWORD PTR [r8+840], rbx
	mov QWORD PTR [r8+848], rbp
	mov QWORD PTR [r8+856], r12
	mov QWORD PTR [r8+864], r13
	mov QWORD PTR [r8+872], r14
	mov QWORD PTR [r8+880], r15
	mov rbx, r8
	mov r12, rdx
	mov r13, rcx
	mov r14, rdi
	mov r15d, 1
vmovdqu ymm0, YMMWORD PTR [rsi]
vmovdqu YMMWORD PTR [rbx+1248], ymm0
vpxor xmm0, xmm0, xmm0
vmovdqu YMMWORD PTR [rbx+16960], ymm0
vmovdqu YMMWORD PTR [rbx+16992], ymm0
vmovdqu YMMWORD PTR [rbx+17024], ymm0
vmovdqu YMMWORD PTR [rbx+17056], ymm0
vmovdqu YMMWORD PTR [rbx+17088], ymm0
vmovdqu YMMWORD PTR [rbx+17120], ymm0
vmovq QWORD PTR [rbx+17152], xmm0
lea rdi, [r14+1152]
lea rsi, [rbx+2048]
lea rdx, [rbx+10240]
lea rcx, [r14+0]
mov r8, 8590000128
call {hashe}
and r15d, eax
lea rdi, [r14+1152]
lea rsi, [rbx+3584]
lea rdx, [rbx+10240]
lea rcx, [r14+408]
mov r8, 1108118405376
call {hashe}
and r15d, eax
vmovdqu ymm0, YMMWORD PTR [r14+816]
vmovdqu YMMWORD PTR [rbx+17160], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+848]
vmovdqu YMMWORD PTR [rbx+17192], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+880]
vmovdqu YMMWORD PTR [rbx+17224], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+912]
vmovdqu YMMWORD PTR [rbx+17256], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+944]
vmovdqu YMMWORD PTR [rbx+17288], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+976]
vmovdqu YMMWORD PTR [rbx+17320], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+1008]
vmovdqu YMMWORD PTR [rbx+17352], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+1040]
vmovdqu YMMWORD PTR [rbx+17384], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+1072]
vmovdqu YMMWORD PTR [rbx+17416], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+1104]
vmovdqu YMMWORD PTR [rbx+17448], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+1136]
vmovdqu YMMWORD PTR [rbx+17480], ymm0
vmovdqu ymm0, YMMWORD PTR [r14+1152]
vmovdqu YMMWORD PTR [rbx+17496], ymm0
vpxor xmm0, xmm0, xmm0
vmovdqu YMMWORD PTR [rbx+17536], ymm0
mov eax, 6
mov [rbx+17528], rax
mov rax, 0x8000000000000000
mov [rbx+17560], rax
lea rdi, [r14+1152]
lea rsi, [rbx+5120]
lea rdx, [rbx+10240]
lea rcx, [rbx+17160]
mov r8, 2207646810624
call {hashe}
and r15d, eax
vmovdqu ymm0, YMMWORD PTR [rbx+1248]
vmovdqu YMMWORD PTR [rbx], ymm0
vmovdqu ymm0, YMMWORD PTR [rbx+16960]
vmovdqu YMMWORD PTR [rbx+32], ymm0
vpxor xmm0, xmm0, xmm0
vmovdqu YMMWORD PTR [rbx+64], ymm0
vmovdqu YMMWORD PTR [rbx+96], ymm0
vmovdqu YMMWORD PTR [rbx+128], ymm0
vmovdqu YMMWORD PTR [rbx+160], ymm0
vmovq QWORD PTR [rbx+192], xmm0
mov rax, 0x8000000000000006
mov [rbx+64], rax
mov rdi, rbx
lea rsi, [rbx+200]
call {f1}
vmovdqu ymm0, YMMWORD PTR [rbx]
vmovdqu YMMWORD PTR [rbx+1024], ymm0
vmovdqu ymm0, YMMWORD PTR [rbx+32]
vmovdqu YMMWORD PTR [rbx+1056], ymm0
	test r15d, r15d
	jne 218f
	jmp 219f
218:
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 1056
	mov r8, rbx
	add r8, 18432
	mov edx, 7
	mov r9d, 7936
	call {vg_mlkem_prf8_avx512}
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 6656
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 18560
	mov rsi, rbx
	add rsi, 7168
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 18688
	mov rsi, rbx
	add rsi, 7680
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 18816
	mov rsi, rbx
	add rsi, 8192
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 18944
	mov rsi, rbx
	add rsi, 8704
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 19072
	mov rsi, rbx
	add rsi, 9216
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 19200
	mov rsi, rbx
	add rsi, 9728
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, r14
	add rdx, 0
	mov rcx, rbx
	add rcx, 6656
	mov r8, rbx
	add r8, 1248
	mov r9, rbx
	add r9, 10240
	call {vg_mlkem768_kpke_encrypt_avx512}
219:
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
220:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 220b
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
"#,
        vg_mlkem_prf8_avx512 = sym crate::mlkem1024::vg_mlkem_prf8_avx512::vg_mlkem_prf8_avx512,
        vg_mlkem16_cbd2_avx512 = sym crate::mlkem1024::vg_mlkem16_cbd2_avx512::vg_mlkem16_cbd2_avx512,
        vg_mlkem768_kpke_encrypt_avx512 = sym crate::mlkem768::vg_mlkem768_kpke_encrypt_avx512::vg_mlkem768_kpke_encrypt_avx512,
        hashe = sym crate::mldsa44::vg_mlkem16_sample_hashe_vbmi2::vg_mlkem16_sample_hashe_vbmi2,
        f1 = sym crate::mldsa44::vg_keccak_f1600_avx512::vg_keccak_f1600_avx512,
    )
}
