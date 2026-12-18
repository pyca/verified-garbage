// The functions of `src/internal/vg_mldsa_bit_unpack_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bit_unpack_avx2:
	.cfi_startproc
	mov ecx, ecx
	mov rsi, r8
	cmp ecx, 131072
	je 20f
	cmp ecx, 524288
	je 22f
	cmp ecx, 4096
	je 24f
	cmp ecx, 4
	je 26f
	lea rax, {VG_MLDSA_UNPACK_TBL}
	vmovdqu ymm2, YMMWORD PTR [rax]
	vmovdqu ymm3, YMMWORD PTR [rax+32]
	mov eax, 7
	vmovq xmm4, rax
	vpbroadcastd ymm4, xmm4
	mov eax, 2
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 32
28:
	movzx eax, BYTE PTR [rdi+2]
	shl rax, 16
	movzx r11d, WORD PTR [rdi]
	add rax, r11
	vmovq xmm0, rax
	movzx eax, BYTE PTR [rdi+2]
	shl rax, 16
	movzx r11d, WORD PTR [rdi]
	add rax, r11
	vmovq xmm1, rax
	vinserti128 ymm0, ymm0, xmm1, 1
	vpshufb ymm0, ymm0, ymm2
	vpsrlvd ymm0, ymm0, ymm3
	vpand ymm0, ymm0, ymm4
	vpsubd ymm0, ymm5, ymm0
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm6
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 3
	add rsi, 32
	sub rcx, 1
	jne 28b
	jmp 27f
26:
	lea rax, {VG_MLDSA_UNPACK_TBL}
	vmovdqu ymm2, YMMWORD PTR [rax+64]
	vmovdqu ymm3, YMMWORD PTR [rax+96]
	mov eax, 15
	vmovq xmm4, rax
	vpbroadcastd ymm4, xmm4
	mov eax, 4
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 32
29:
	mov eax, DWORD PTR [rdi]
	vmovq xmm0, rax
	mov eax, DWORD PTR [rdi]
	vmovq xmm1, rax
	vinserti128 ymm0, ymm0, xmm1, 1
	vpshufb ymm0, ymm0, ymm2
	vpsrlvd ymm0, ymm0, ymm3
	vpand ymm0, ymm0, ymm4
	vpsubd ymm0, ymm5, ymm0
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm6
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 4
	add rsi, 32
	sub rcx, 1
	jne 29b
27:
	jmp 25f
24:
	lea rax, {VG_MLDSA_UNPACK_TBL}
	vmovdqu ymm2, YMMWORD PTR [rax+192]
	vmovdqu ymm3, YMMWORD PTR [rax+224]
	mov eax, 8191
	vmovq xmm4, rax
	vpbroadcastd ymm4, xmm4
	mov eax, 4096
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 32
210:
	mov rax, QWORD PTR [rdi]
	vmovq xmm0, rax
	mov rax, QWORD PTR [rdi+5]
	vmovq xmm1, rax
	vinserti128 ymm0, ymm0, xmm1, 1
	vpshufb ymm0, ymm0, ymm2
	vpsrlvd ymm0, ymm0, ymm3
	vpand ymm0, ymm0, ymm4
	vpsubd ymm0, ymm5, ymm0
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm6
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 13
	add rsi, 32
	sub rcx, 1
	jne 210b
25:
	jmp 23f
22:
	lea rax, {VG_MLDSA_UNPACK_TBL}
	vmovdqu ymm2, YMMWORD PTR [rax+320]
	vmovdqu ymm3, YMMWORD PTR [rax+352]
	mov eax, 1048575
	vmovq xmm4, rax
	vpbroadcastd ymm4, xmm4
	mov eax, 524288
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 32
211:
	vmovdqu xmm0, XMMWORD PTR [rdi]
	vmovdqu xmm1, XMMWORD PTR [rdi+4]
	vinserti128 ymm0, ymm0, xmm1, 1
	vpshufb ymm0, ymm0, ymm2
	vpsrlvd ymm0, ymm0, ymm3
	vpand ymm0, ymm0, ymm4
	vpsubd ymm0, ymm5, ymm0
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm6
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 20
	add rsi, 32
	sub rcx, 1
	jne 211b
23:
	jmp 21f
20:
	lea rax, {VG_MLDSA_UNPACK_TBL}
	vmovdqu ymm2, YMMWORD PTR [rax+256]
	vmovdqu ymm3, YMMWORD PTR [rax+288]
	mov eax, 262143
	vmovq xmm4, rax
	vpbroadcastd ymm4, xmm4
	mov eax, 131072
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 32
212:
	vmovdqu xmm0, XMMWORD PTR [rdi]
	vmovdqu xmm1, XMMWORD PTR [rdi+2]
	vinserti128 ymm0, ymm0, xmm1, 1
	vpshufb ymm0, ymm0, ymm2
	vpsrlvd ymm0, ymm0, ymm3
	vpand ymm0, ymm0, ymm4
	vpsubd ymm0, ymm5, ymm0
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm6
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 18
	add rsi, 32
	sub rcx, 1
	jne 212b
21:
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
