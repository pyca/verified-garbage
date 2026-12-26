// The functions of `src/internal/vg_mldsa_bit_pack_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bit_pack_avx2:
	.cfi_startproc
	mov edx, edx
	mov r8, rcx
	cmp edx, 131072
	je 20f
	cmp edx, 524288
	je 22f
	cmp edx, 4096
	je 24f
	cmp edx, 4
	je 26f
	mov eax, 524289
	vmovq xmm2, rax
	vpbroadcastd ymm2, xmm2
	mov eax, 4194305
	vmovq xmm3, rax
	vpbroadcastd ymm3, xmm3
	movabs rax, 650776764766880000
	vmovq xmm4, rax
	movabs rax, -9187201952355906550
	vmovq xmm7, rax
	vpunpcklqdq ymm4, ymm4, ymm7
	mov eax, 2
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 8
28:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpsubd ymm0, ymm5, ymm0
	vpaddd ymm1, ymm0, ymm6
	vpminud ymm0, ymm0, ymm1
	vmovdqu ymm8, YMMWORD PTR [rdi+32]
	vpsubd ymm8, ymm5, ymm8
	vpaddd ymm1, ymm8, ymm6
	vpminud ymm8, ymm8, ymm1
	vpackssdw ymm0, ymm0, ymm8
	vpmaddwd ymm0, ymm0, ymm2
	vmovdqu ymm9, YMMWORD PTR [rdi+64]
	vpsubd ymm9, ymm5, ymm9
	vpaddd ymm1, ymm9, ymm6
	vpminud ymm9, ymm9, ymm1
	vmovdqu ymm8, YMMWORD PTR [rdi+96]
	vpsubd ymm8, ymm5, ymm8
	vpaddd ymm1, ymm8, ymm6
	vpminud ymm8, ymm8, ymm1
	vpackssdw ymm9, ymm9, ymm8
	vpmaddwd ymm9, ymm9, ymm2
	vpackssdw ymm0, ymm0, ymm9
	vpmaddwd ymm0, ymm0, ymm3
	vextracti128 xmm1, ymm0, 1
	vpslld xmm1, xmm1, 12
	vpor xmm0, xmm0, xmm1
	vpshufb ymm0, ymm0, ymm4
	movq rax, xmm0
	mov QWORD PTR [r8], rax
	vpsrldq xmm0, xmm0, 8
	movq rax, xmm0
	mov DWORD PTR [r8+8], eax
	add rdi, 128
	add r8, 12
	sub rcx, 1
	jne 28b
	jmp 27f
26:
	mov eax, 1048577
	vmovq xmm2, rax
	vpbroadcastd ymm2, xmm2
	mov eax, 16777217
	vmovq xmm3, rax
	vpbroadcastd ymm3, xmm3
	movabs rax, 650776764766880000
	vmovq xmm4, rax
	movabs rax, -9187201952355906550
	vmovq xmm7, rax
	vpunpcklqdq ymm4, ymm4, ymm7
	mov eax, 4
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 8
29:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpsubd ymm0, ymm5, ymm0
	vpaddd ymm1, ymm0, ymm6
	vpminud ymm0, ymm0, ymm1
	vmovdqu ymm8, YMMWORD PTR [rdi+32]
	vpsubd ymm8, ymm5, ymm8
	vpaddd ymm1, ymm8, ymm6
	vpminud ymm8, ymm8, ymm1
	vpackssdw ymm0, ymm0, ymm8
	vpmaddwd ymm0, ymm0, ymm2
	vmovdqu ymm9, YMMWORD PTR [rdi+64]
	vpsubd ymm9, ymm5, ymm9
	vpaddd ymm1, ymm9, ymm6
	vpminud ymm9, ymm9, ymm1
	vmovdqu ymm8, YMMWORD PTR [rdi+96]
	vpsubd ymm8, ymm5, ymm8
	vpaddd ymm1, ymm8, ymm6
	vpminud ymm8, ymm8, ymm1
	vpackssdw ymm9, ymm9, ymm8
	vpmaddwd ymm9, ymm9, ymm2
	vpackssdw ymm0, ymm0, ymm9
	vpmaddwd ymm0, ymm0, ymm3
	vextracti128 xmm1, ymm0, 1
	vpslld xmm1, xmm1, 16
	vpor xmm0, xmm0, xmm1
	vmovdqu XMMWORD PTR [r8], xmm0
	add rdi, 128
	add r8, 16
	sub rcx, 1
	jne 29b
27:
	jmp 25f
24:
	mov eax, 19
	vmovq xmm2, rax
	vpbroadcastd ymm2, xmm2
	vpsrlq ymm2, ymm2, 32
	vpxor ymm4, ymm4, ymm4
	mov eax, 4096
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 32
210:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpsubd ymm0, ymm5, ymm0
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm6
	vpaddd ymm0, ymm0, ymm1
	vpsllvd ymm0, ymm0, ymm2
	vpsrlvq ymm0, ymm0, ymm2
	vpunpckhqdq ymm1, ymm0, ymm0
	vpsllq ymm1, ymm1, 26
	vpor ymm0, ymm0, ymm1
	movq r10, xmm0
	vextracti128 xmm0, ymm0, 1
	movq rax, xmm0
	mov r11, rax
	shl r11, 52
	add r10, r11
	mov QWORD PTR [r8], r10
	shr rax, 12
	mov DWORD PTR [r8+8], eax
	shr rax, 32
	mov BYTE PTR [r8+12], al
	add rdi, 32
	add r8, 13
	sub rcx, 1
	jne 210b
25:
	jmp 23f
22:
	mov eax, 12
	vmovq xmm2, rax
	vpbroadcastd ymm2, xmm2
	vpsrlq ymm2, ymm2, 32
	vpxor ymm4, ymm4, ymm4
	mov eax, 524288
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 32
211:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpsubd ymm0, ymm5, ymm0
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm6
	vpaddd ymm0, ymm0, ymm1
	vpsllvd ymm0, ymm0, ymm2
	vpsrlvq ymm0, ymm0, ymm2
	vpblendd ymm1, ymm0, ymm4, 51
	vpsrldq ymm1, ymm1, 3
	vpblendd ymm0, ymm0, ymm4, 204
	vpor ymm0, ymm0, ymm1
	vmovdqu XMMWORD PTR [r8], xmm0
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm1, xmm1, 6
	vpsrldq xmm0, xmm0, 4
	vpor xmm0, xmm0, xmm1
	vmovdqu XMMWORD PTR [r8+4], xmm0
	add rdi, 32
	add r8, 20
	sub rcx, 1
	jne 211b
23:
	jmp 21f
20:
	mov eax, 14
	vmovq xmm2, rax
	vpbroadcastd ymm2, xmm2
	vpsrlq ymm2, ymm2, 32
	mov eax, 10
	vmovq xmm3, rax
	vpbroadcastd ymm3, xmm3
	vpsrlq ymm3, ymm3, 32
	vpblendd ymm3, ymm2, ymm3, 204
	vpxor ymm4, ymm4, ymm4
	mov eax, 131072
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 32
212:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpsubd ymm0, ymm5, ymm0
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm6
	vpaddd ymm0, ymm0, ymm1
	vpsllvd ymm0, ymm0, ymm2
	vpsrlvq ymm0, ymm0, ymm3
	vpblendd ymm1, ymm0, ymm4, 51
	vpsrldq ymm1, ymm1, 4
	vpblendd ymm0, ymm0, ymm4, 204
	vpor ymm0, ymm0, ymm1
	vmovdqu XMMWORD PTR [r8], xmm0
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm1, xmm1, 7
	vpsrldq xmm0, xmm0, 2
	vpor xmm0, xmm0, xmm1
	vmovdqu XMMWORD PTR [r8+2], xmm0
	add rdi, 32
	add r8, 18
	sub rcx, 1
	jne 212b
21:
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
