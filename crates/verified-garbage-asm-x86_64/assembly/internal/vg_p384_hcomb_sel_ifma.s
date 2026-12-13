// The functions of `src/internal/vg_p384_hcomb_sel_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_hcomb_sel_ifma:
	mov rax, rbx
	mov ecx, 24
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+2260]
	sub rax, 1
	mov rcx, rax
	mov r9, rcx
	mov rax, rbx
	mov ecx, 24
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2256]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2252]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2248]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2244]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2240]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+2260]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	and rax, 15
	mov ecx, 3072
	mul rcx
	lea rdx, {VG_P384_HCOMB64}
	add rdx, rax
	mov rax, r8
	and rax, 15
	add rax, rax
	mov rcx, rax
	add rcx, 1
	shl rcx, 32
	or rax, rcx
	vmovq xmm10, rax
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shr rax, 4
	and rax, 1
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3144], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3152], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3176], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3184], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3208], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3216], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm10, zmm1
	vpermt2d zmm2, zmm10, zmm3
	vpternlogq zmm0, zmm2, zmm11, 216
	vmovdqu64 YMMWORD PTR [rdi+3224], ymm0
	vzeroupper
	ret
	.p2align 6
