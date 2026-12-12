// The functions of `src/internal/vg_p384_hcomb_point_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_hcomb_point_ifma:
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+6282]
	sub rax, 1
	mov rcx, rax
	mov r9, rcx
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+6280]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+6278]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+6276]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+6274]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+6272]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+6282]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	and rax, 31
	mov ecx, 3072
	mul rcx
	lea rdx, {VG_P384_HCOMB6}
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 3776
	mov ecx, 3
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+192]
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+384]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+576]
	vpternlogd zmm1, zmm2, zmm11, 216
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+768]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+960]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+1344]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1536]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2112]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2496]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2688]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 20b
	mov rdx, rdi
	add rdx, 3776
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+32]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+128]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 ZMMWORD PTR [rdi+3680], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+96]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 ZMMWORD PTR [rdi+3648], zmm0
	vzeroupper
	mov rax, rbx
	and rax, 31
	mov ecx, 3072
	mul rcx
	lea rdx, {VG_P384_HCOMB6}
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 3776
	mov ecx, 3
21:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+192]
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+384]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+576]
	vpternlogd zmm1, zmm2, zmm11, 216
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+768]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+960]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+1344]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1536]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2112]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2496]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2688]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 21b
	mov rdx, rdi
	add rdx, 3776
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+32]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+128]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 ZMMWORD PTR [rdi+3680], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+96]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 ZMMWORD PTR [rdi+3648], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 3648
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm28, YMMWORD PTR [r10+176]
	vmovdqu64 ymm27, YMMWORD PTR [r10+96]
	vpandq ymm28, ymm28, ymm27
	vpbroadcastq ymm0, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+48]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpandq ymm0, ymm0, ymm28
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpbroadcastq ymm1, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+54]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpandq ymm1, ymm1, ymm28
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpbroadcastq ymm2, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+60]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpandq ymm2, ymm2, ymm28
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpbroadcastq ymm3, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+66]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpandq ymm3, ymm3, ymm28
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpbroadcastq ymm4, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpandq ymm4, ymm4, ymm28
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpbroadcastq ymm5, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpandq ymm5, ymm5, ymm28
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpbroadcastq ymm6, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpandq ymm6, ymm6, ymm28
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpbroadcastq ymm7, QWORD PTR [rdx+40]
	vpbroadcastq ymm17, QWORD PTR [rdx+88]
	vpsrlq ymm7, ymm7, 16
	vpsrlq ymm17, ymm17, 16
	vpternlogq ymm7, ymm17, ymm29, 216
	vpandq ymm7, ymm7, ymm28
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	ret
	.p2align 6
