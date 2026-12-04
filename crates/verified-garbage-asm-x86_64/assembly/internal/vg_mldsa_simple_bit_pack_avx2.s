// The functions of `src/internal/vg_mldsa_simple_bit_pack_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_simple_bit_pack_avx2:
	mov esi, esi
	mov r8, rdx
	cmp esi, 15
	je 20f
	cmp esi, 43
	je 22f
	mov eax, 22
	vmovq xmm2, rax
	vpbroadcastd ymm2, xmm2
	vpsrlq ymm2, ymm2, 32
	vpxor ymm4, ymm4, ymm4
	mov ecx, 32
24:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpsllvd ymm0, ymm0, ymm2
	vpsrlvq ymm0, ymm0, ymm2
	vpunpckhqdq ymm1, ymm0, ymm0
	vpsllq ymm1, ymm1, 20
	vpor ymm0, ymm0, ymm1
	movq r10, xmm0
	vextracti128 xmm0, ymm0, 1
	movq rax, xmm0
	mov r11, rax
	shl r11, 40
	add r10, r11
	mov QWORD PTR [r8], r10
	shr rax, 24
	mov WORD PTR [r8+8], ax
	add rdi, 32
	add r8, 10
	sub rcx, 1
	jne 24b
	jmp 23f
22:
	mov eax, 26
	vmovq xmm2, rax
	vpbroadcastd ymm2, xmm2
	vpsrlq ymm2, ymm2, 32
	vpxor ymm4, ymm4, ymm4
	mov ecx, 32
25:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpsllvd ymm0, ymm0, ymm2
	vpsrlvq ymm0, ymm0, ymm2
	vpunpckhqdq ymm1, ymm0, ymm0
	vpsllq ymm1, ymm1, 12
	vpor ymm0, ymm0, ymm1
	movq r10, xmm0
	vextracti128 xmm0, ymm0, 1
	movq rax, xmm0
	shl rax, 24
	add r10, rax
	mov DWORD PTR [r8], r10d
	shr r10, 32
	mov WORD PTR [r8+4], r10w
	add rdi, 32
	add r8, 6
	sub rcx, 1
	jne 25b
23:
	jmp 21f
20:
	mov eax, 28
	vmovq xmm2, rax
	vpbroadcastd ymm2, xmm2
	vpsrlq ymm2, ymm2, 32
	vpxor ymm4, ymm4, ymm4
	mov ecx, 32
26:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpsllvd ymm0, ymm0, ymm2
	vpsrlvq ymm0, ymm0, ymm2
	vpunpckhqdq ymm1, ymm0, ymm0
	vpsllq ymm1, ymm1, 8
	vpor ymm0, ymm0, ymm1
	movq r10, xmm0
	vextracti128 xmm0, ymm0, 1
	movq rax, xmm0
	shl rax, 16
	add r10, rax
	mov DWORD PTR [r8], r10d
	add rdi, 32
	add r8, 4
	sub rcx, 1
	jne 26b
21:
	vzeroupper
	ret
	.p2align 6
