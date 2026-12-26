// The functions of `src/internal/vg_mldsa_rej_bounded_poly_vbmi2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_bounded_poly_vbmi2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	cmp esi, 2
	je 20f
	cmp r8d, 0
	mov QWORD PTR [rcx+2024], rbx
	mov QWORD PTR [rcx+2032], r15
	mov QWORD PTR [rcx+2040], r12
	mov rbx, rcx
	mov r15, rdx
	mov rcx, rdi
	mov r8d, 66
	je 22f
	mov r12d, 136
	jmp 23f
22:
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
	mov esi, 136
	xor edx, edx
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 840
	mov r8d, 272
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov r12, rax
23:
	mov rsi, rbx
	add rsi, 840
	mov r9, rbx
	add r9, 1384
	mov ecx, 272
	xor edi, edi
	lea r11, {VG_MLDSA_BOUNDED_TBL_AVX512}
	vmovdqu32 zmm8, ZMMWORD PTR [r11]
	vpsrlq zmm9, zmm8, 2
	movabs rax, 3377734080528384
	vmovq xmm10, rax
	vpbroadcastq zmm10, xmm10
	movabs rax, 4222189076152335
	vmovq xmm11, rax
	vpbroadcastq zmm11, xmm11
	movabs rax, 2533313445691401
	vmovq xmm12, rax
	vpbroadcastq zmm12, xmm12
24:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm9, zmm0
	vpsrlvw zmm0, zmm0, zmm10
	vpandq zmm0, zmm0, zmm11
	vpcmpuw k1, zmm0, zmm12, 1
	kmovd eax, k1
	kmovd k1, eax
	vpcompressw zmm1 {k1}{z}, zmm8
	popcnt rax, rax
	vpermw zmm0, zmm1, zmm0
	vmovdqu32 ZMMWORD PTR [r9+rdi*2], zmm0
	add rdi, rax
	add rsi, 16
	sub rcx, 16
	cmp rdi, 256
	sbb rax, rax
	and rax, rcx
	jne 24b
	vzeroupper
	cmp rdi, 256
	jb 25f
	jmp 26f
25:
	mov QWORD PTR [rbx+2016], rdi
	mov rdi, rbx
	mov esi, 136
	mov rdx, r12
	mov rcx, rbx
	add rcx, 1112
	mov r8d, 272
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov rsi, rbx
	add rsi, 1112
	mov r9, rbx
	add r9, 1384
	mov ecx, 272
	mov rdi, QWORD PTR [rbx+2016]
27:
	movzx eax, BYTE PTR [rsi]
	mov edx, eax
	and edx, 15
	shr eax, 4
	mov WORD PTR [r9+rdi*2], dx
	cmp edx, 9
	adc rdi, 0
	mov WORD PTR [r9+rdi*2], ax
	cmp eax, 9
	adc rdi, 0
	add rsi, 1
	sub rcx, 1
	cmp rdi, 256
	sbb rax, rax
	and rax, rcx
	jne 27b
26:
	lea r11, {VG_MLDSA_BOUNDED_TBL_AVX512}
	vmovdqu32 zmm8, ZMMWORD PTR [r11]
	vmovdqu32 zmm11, ZMMWORD PTR [r11+128]
	vpsrlq zmm9, zmm8, 1
	movabs rax, 4503599628419072
	vmovq xmm10, rax
	vpbroadcastq zmm10, xmm10
	mov rsi, rbx
	add rsi, 1384
	mov rdx, r15
	mov ecx, 16
28:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm9, zmm0
	vporq zmm0, zmm0, zmm10
	vpermw zmm0, zmm0, zmm11
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	add rsi, 32
	add rdx, 64
	sub rcx, 1
	jne 28b
	vzeroupper
	mov rax, rdi
	shr rax, 8
	mov r15, QWORD PTR [rbx+2032]
	mov r12, QWORD PTR [rbx+2040]
	mov rbx, QWORD PTR [rbx+2024]
	jmp 21f
20:
	cmp r8d, 0
	mov QWORD PTR [rcx+2024], rbx
	mov QWORD PTR [rcx+2032], r15
	mov QWORD PTR [rcx+2040], r12
	mov rbx, rcx
	mov r15, rdx
	mov rcx, rdi
	mov r8d, 66
	je 29f
	mov r12d, 136
	jmp 210f
29:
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
	mov esi, 136
	xor edx, edx
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 840
	mov r8d, 272
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov r12, rax
210:
	mov rsi, rbx
	add rsi, 840
	mov r9, rbx
	add r9, 1384
	mov ecx, 272
	xor edi, edi
	lea r11, {VG_MLDSA_BOUNDED_TBL_AVX512}
	vmovdqu32 zmm8, ZMMWORD PTR [r11]
	vpsrlq zmm9, zmm8, 2
	movabs rax, 3377734080528384
	vmovq xmm10, rax
	vpbroadcastq zmm10, xmm10
	movabs rax, 4222189076152335
	vmovq xmm11, rax
	vpbroadcastq zmm11, xmm11
	movabs rax, 4222189076152335
	vmovq xmm12, rax
	vpbroadcastq zmm12, xmm12
211:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm9, zmm0
	vpsrlvw zmm0, zmm0, zmm10
	vpandq zmm0, zmm0, zmm11
	vpcmpuw k1, zmm0, zmm12, 1
	kmovd eax, k1
	kmovd k1, eax
	vpcompressw zmm1 {k1}{z}, zmm8
	popcnt rax, rax
	vpermw zmm0, zmm1, zmm0
	vmovdqu32 ZMMWORD PTR [r9+rdi*2], zmm0
	add rdi, rax
	add rsi, 16
	sub rcx, 16
	cmp rdi, 256
	sbb rax, rax
	and rax, rcx
	jne 211b
	vzeroupper
	cmp rdi, 256
	jb 212f
	jmp 213f
212:
	mov QWORD PTR [rbx+2016], rdi
	mov rdi, rbx
	mov esi, 136
	mov rdx, r12
	mov rcx, rbx
	add rcx, 1112
	mov r8d, 272
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov rsi, rbx
	add rsi, 1112
	mov r9, rbx
	add r9, 1384
	mov ecx, 272
	mov rdi, QWORD PTR [rbx+2016]
214:
	movzx eax, BYTE PTR [rsi]
	mov edx, eax
	and edx, 15
	shr eax, 4
	mov WORD PTR [r9+rdi*2], dx
	cmp edx, 15
	adc rdi, 0
	mov WORD PTR [r9+rdi*2], ax
	cmp eax, 15
	adc rdi, 0
	add rsi, 1
	sub rcx, 1
	cmp rdi, 256
	sbb rax, rax
	and rax, rcx
	jne 214b
213:
	lea r11, {VG_MLDSA_BOUNDED_TBL_AVX512}
	vmovdqu32 zmm8, ZMMWORD PTR [r11]
	vmovdqu32 zmm11, ZMMWORD PTR [r11+64]
	vpsrlq zmm9, zmm8, 1
	movabs rax, 4503599628419072
	vmovq xmm10, rax
	vpbroadcastq zmm10, xmm10
	mov rsi, rbx
	add rsi, 1384
	mov rdx, r15
	mov ecx, 16
215:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm9, zmm0
	vporq zmm0, zmm0, zmm10
	vpermw zmm0, zmm0, zmm11
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	add rsi, 32
	add rdx, 64
	sub rcx, 1
	jne 215b
	vzeroupper
	mov rax, rdi
	shr rax, 8
	mov r15, QWORD PTR [rbx+2032]
	mov r12, QWORD PTR [rbx+2040]
	mov rbx, QWORD PTR [rbx+2024]
21:
	ret
	.cfi_endproc
	.p2align 6
