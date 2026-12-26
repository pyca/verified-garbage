// The functions of `src/internal/vg_p384_hcomb_point_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_hcomb_point_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	xor rbx, 63
	mov rax, rbx
	mov ecx, 24
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+6292]
	sub rax, 1
	mov rcx, rax
	mov r9, rcx
	mov rax, rbx
	mov ecx, 24
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+6288]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+6284]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+6280]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+6276]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+6272]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+6292]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov r8, rax
	cmp r8, 1
	sbb r12, r12
	mov rax, rbx
	and rax, 15
	mov ecx, 3072
	mul rcx
	lea rdx, {VG_P384_HCOMB64}
	add rdx, rax
	vmovq xmm13, r8
	vpbroadcastd ymm13, xmm13
	mov ecx, 1
	vmovq xmm12, rcx
	vpbroadcastd ymm12, xmm12
	movabs rax, 4294967297
	vmovq xmm14, rax
	movabs rax, 8589934594
	vmovq xmm9, rax
	vpunpcklqdq xmm14, xmm14, xmm9
	movabs rax, 12884901891
	vmovq xmm10, rax
	movabs rax, 17179869188
	vmovq xmm9, rax
	vpunpcklqdq xmm10, xmm10, xmm9
	vinserti128 ymm14, ymm14, xmm10, 1
	vpslld ymm12, ymm12, 2
	vpcmpeqd ymm0, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpcmpeqd ymm1, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpcmpeqd ymm2, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpcmpeqd ymm3, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpcmpeqd ymm4, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpcmpeqd ymm5, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpcmpeqd ymm6, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpcmpeqd ymm7, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	mov rax, r8
	sub rax, 1
	and rax, 3
	add rax, rax
	mov rcx, rax
	add rcx, 1
	shl rcx, 32
	or rax, rcx
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpand ymm8, ymm0, YMMWORD PTR [rdx]
	vpand ymm9, ymm0, YMMWORD PTR [rdx+256]
	vpand ymm10, ymm0, YMMWORD PTR [rdx+512]
	vpand ymm11, ymm0, YMMWORD PTR [rdx+768]
	vpand ymm12, ymm1, YMMWORD PTR [rdx+32]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm1, YMMWORD PTR [rdx+288]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm1, YMMWORD PTR [rdx+544]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm1, YMMWORD PTR [rdx+800]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+64]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+320]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+576]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+832]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+96]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+352]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+608]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+864]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+128]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+384]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+640]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+896]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+160]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+416]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+672]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+928]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+192]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+448]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+704]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+960]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+224]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+480]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+736]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+992]
	vpor ymm11, ymm11, ymm12
	vpermd ymm8, ymm13, ymm8
	vpermd ymm9, ymm13, ymm9
	vpermd ymm10, ymm13, ymm10
	vpermd ymm11, ymm13, ymm11
	vpblendd ymm14, ymm8, ymm9, 12
	vpblendd ymm14, ymm14, ymm10, 48
	vpblendd ymm14, ymm14, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3648], ymm14
	vpand ymm8, ymm0, YMMWORD PTR [rdx+1024]
	vpand ymm9, ymm0, YMMWORD PTR [rdx+1280]
	vpand ymm10, ymm0, YMMWORD PTR [rdx+1536]
	vpand ymm11, ymm0, YMMWORD PTR [rdx+1792]
	vpand ymm12, ymm1, YMMWORD PTR [rdx+1056]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm1, YMMWORD PTR [rdx+1312]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm1, YMMWORD PTR [rdx+1568]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm1, YMMWORD PTR [rdx+1824]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+1088]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+1344]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+1600]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+1856]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+1120]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+1376]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+1632]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+1888]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+1152]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+1408]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+1664]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+1920]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+1184]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+1440]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+1696]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+1952]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+1216]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+1472]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+1728]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+1984]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+1248]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+1504]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+1760]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+2016]
	vpor ymm11, ymm11, ymm12
	vpermd ymm8, ymm13, ymm8
	vpermd ymm9, ymm13, ymm9
	vpermd ymm10, ymm13, ymm10
	vpermd ymm11, ymm13, ymm11
	vpblendd ymm14, ymm8, ymm9, 12
	vpblendd ymm14, ymm14, ymm10, 48
	vpblendd ymm14, ymm14, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3680], ymm14
	vpand ymm8, ymm0, YMMWORD PTR [rdx+2048]
	vpand ymm9, ymm0, YMMWORD PTR [rdx+2304]
	vpand ymm10, ymm0, YMMWORD PTR [rdx+2560]
	vpand ymm11, ymm0, YMMWORD PTR [rdx+2816]
	vpand ymm12, ymm1, YMMWORD PTR [rdx+2080]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm1, YMMWORD PTR [rdx+2336]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm1, YMMWORD PTR [rdx+2592]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm1, YMMWORD PTR [rdx+2848]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+2112]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+2368]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+2624]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm2, YMMWORD PTR [rdx+2880]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+2144]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+2400]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+2656]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm3, YMMWORD PTR [rdx+2912]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+2176]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+2432]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+2688]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm4, YMMWORD PTR [rdx+2944]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+2208]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+2464]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+2720]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm5, YMMWORD PTR [rdx+2976]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+2240]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+2496]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+2752]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm6, YMMWORD PTR [rdx+3008]
	vpor ymm11, ymm11, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+2272]
	vpor ymm8, ymm8, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+2528]
	vpor ymm9, ymm9, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+2784]
	vpor ymm10, ymm10, ymm12
	vpand ymm12, ymm7, YMMWORD PTR [rdx+3040]
	vpor ymm11, ymm11, ymm12
	vpermd ymm8, ymm13, ymm8
	vpermd ymm9, ymm13, ymm9
	vpermd ymm10, ymm13, ymm10
	vpermd ymm11, ymm13, ymm11
	vpblendd ymm14, ymm8, ymm9, 12
	vpblendd ymm14, ymm14, ymm10, 48
	vpblendd ymm14, ymm14, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3712], ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi+3648]
	vmovdqu ymm1, YMMWORD PTR [rdi+3680]
	vmovdqu ymm2, YMMWORD PTR [rdi+3712]
	vperm2i128 ymm11, ymm0, ymm1, 48
	vperm2i128 ymm12, ymm0, ymm2, 33
	vperm2i128 ymm13, ymm1, ymm2, 48
	vmovq xmm10, r9
	vpermq ymm10, ymm10, 81
	vpshufb ymm0, ymm11, YMMWORD PTR [rdi+5376]
	vpermq ymm0, ymm0, 216
	vpxor ymm0, ymm0, ymm10
	vpsubq ymm0, ymm0, ymm10
	vpshufb ymm1, ymm11, YMMWORD PTR [rdi+5472]
	vpermq ymm1, ymm1, 216
	vpxor ymm1, ymm1, ymm10
	vpsubq ymm1, ymm1, ymm10
	vpalignr ymm2, ymm12, ymm11, 12
	vpshufb ymm2, ymm2, YMMWORD PTR [rdi+5376]
	vpermq ymm2, ymm2, 216
	vpxor ymm2, ymm2, ymm10
	vpsubq ymm2, ymm2, ymm10
	vpshufb ymm3, ymm12, YMMWORD PTR [rdi+5408]
	vpermq ymm3, ymm3, 216
	vpxor ymm3, ymm3, ymm10
	vpsubq ymm3, ymm3, ymm10
	vpshufb ymm4, ymm12, YMMWORD PTR [rdi+5504]
	vpermq ymm4, ymm4, 216
	vpxor ymm4, ymm4, ymm10
	vpsubq ymm4, ymm4, ymm10
	vpalignr ymm5, ymm13, ymm12, 14
	vpshufb ymm5, ymm5, YMMWORD PTR [rdi+5376]
	vpermq ymm5, ymm5, 216
	vpxor ymm5, ymm5, ymm10
	vpsubq ymm5, ymm5, ymm10
	vpshufb ymm6, ymm13, YMMWORD PTR [rdi+5440]
	vpermq ymm6, ymm6, 216
	vpxor ymm6, ymm6, ymm10
	vpsubq ymm6, ymm6, ymm10
	vpshufb ymm7, ymm13, YMMWORD PTR [rdi+5536]
	vpermq ymm7, ymm7, 216
	vpxor ymm7, ymm7, ymm10
	vpsubq ymm7, ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm1
	vmovdqu YMMWORD PTR [rdi+2304], ymm2
	vmovdqu YMMWORD PTR [rdi+2336], ymm3
	vmovdqu YMMWORD PTR [rdi+2368], ymm4
	vmovdqu YMMWORD PTR [rdi+2400], ymm5
	vmovdqu YMMWORD PTR [rdi+2432], ymm6
	vmovdqu YMMWORD PTR [rdi+2464], ymm7
	xor rbx, 63
	ret
	.cfi_endproc
	.p2align 6
