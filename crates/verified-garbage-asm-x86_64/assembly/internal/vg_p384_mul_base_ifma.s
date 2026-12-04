// The functions of `src/internal/vg_p384_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_base_ifma:
	mov QWORD PTR [rdi+1456], rbx
	mov QWORD PTR [rdi+1464], rbp
	mov QWORD PTR [rdi+1472], r12
	mov QWORD PTR [rdi+1480], r13
	mov QWORD PTR [rdi+1488], r14
	mov QWORD PTR [rdi+1496], r15
	xor eax, eax
	mov QWORD PTR [rdi+3584], rax
	mov QWORD PTR [rdi+3640], rax
	mov rax, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3592], rax
	mov rax, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3608], rax
	mov rax, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3616], rax
	mov rax, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3632], rax
	movabs rax, -1374695839762142861
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rdi+1032], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rdi+1040], rax
	mov rax, -1
	mov QWORD PTR [rdi+1048], rax
	mov QWORD PTR [rdi+1056], rax
	mov QWORD PTR [rdi+1064], rax
	mov r8, QWORD PTR [rdi+1024]
	sub r8, QWORD PTR [rdi+3592]
	mov QWORD PTR [rdi+1024], r8
	mov r8, QWORD PTR [rdi+1032]
	sbb r8, QWORD PTR [rdi+3600]
	mov QWORD PTR [rdi+1032], r8
	mov r8, QWORD PTR [rdi+1040]
	sbb r8, QWORD PTR [rdi+3608]
	mov QWORD PTR [rdi+1040], r8
	mov r8, QWORD PTR [rdi+1048]
	sbb r8, QWORD PTR [rdi+3616]
	mov QWORD PTR [rdi+1048], r8
	mov r8, QWORD PTR [rdi+1056]
	sbb r8, QWORD PTR [rdi+3624]
	mov QWORD PTR [rdi+1056], r8
	mov r8, QWORD PTR [rdi+1064]
	sbb r8, QWORD PTR [rdi+3632]
	mov QWORD PTR [rdi+1064], r8
	mov rcx, QWORD PTR [rdi+3592]
	and rcx, 1
	sub rcx, 1
	mov rax, QWORD PTR [rdi+3592]
	mov rdx, QWORD PTR [rdi+1024]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3592], rax
	mov rax, QWORD PTR [rdi+3600]
	mov rdx, QWORD PTR [rdi+1032]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+3608]
	mov rdx, QWORD PTR [rdi+1040]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3608], rax
	mov rax, QWORD PTR [rdi+3616]
	mov rdx, QWORD PTR [rdi+1048]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3616], rax
	mov rax, QWORD PTR [rdi+3624]
	mov rdx, QWORD PTR [rdi+1056]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+3632]
	mov rdx, QWORD PTR [rdi+1064]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3632], rax
	movabs rax, 281341832724486
	mov QWORD PTR [rdi+6016], rax
	movabs rax, 281474974154751
	mov QWORD PTR [rdi+6024], rax
	movabs rax, 281466386776043
	mov QWORD PTR [rdi+6032], rax
	movabs rax, 281474976448511
	mov QWORD PTR [rdi+6040], rax
	movabs rax, 281462091808762
	mov QWORD PTR [rdi+6048], rax
	mov eax, 196607
	mov QWORD PTR [rdi+6056], rax
	movabs rax, 85899345932
	mov QWORD PTR [rdi+6064], rax
	mov eax, 1310720
	mov QWORD PTR [rdi+6072], rax
	movabs rax, 4611756387171549184
	mov QWORD PTR [rdi+3296], rax
	mov QWORD PTR [rdi+3304], rax
	mov QWORD PTR [rdi+3312], rax
	mov QWORD PTR [rdi+3320], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+3328], rax
	mov QWORD PTR [rdi+3336], rax
	mov QWORD PTR [rdi+3344], rax
	mov QWORD PTR [rdi+3352], rax
	movabs rax, 4611615649683177472
	mov QWORD PTR [rdi+3360], rax
	mov QWORD PTR [rdi+3368], rax
	mov QWORD PTR [rdi+3376], rax
	mov QWORD PTR [rdi+3384], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3392], rax
	mov QWORD PTR [rdi+3400], rax
	mov QWORD PTR [rdi+3408], rax
	mov QWORD PTR [rdi+3416], rax
	mov rax, -1
	mov QWORD PTR [rdi+3424], rax
	mov QWORD PTR [rdi+3432], rax
	xor eax, eax
	mov QWORD PTR [rdi+3440], rax
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3456], rax
	mov rax, -1
	mov QWORD PTR [rdi+3464], rax
	mov QWORD PTR [rdi+3472], rax
	xor eax, eax
	mov QWORD PTR [rdi+3480], rax
	mov rax, -1
	mov QWORD PTR [rdi+3488], rax
	xor eax, eax
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov rax, -1
	mov QWORD PTR [rdi+3520], rax
	xor eax, eax
	mov QWORD PTR [rdi+3528], rax
	mov r10, rdi
	add r10, 3296
	xor ebx, ebx
	mov rcx, rbx
	shl rcx, 3
	sub rcx, rbx
	add rcx, 63
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3584]
	and rcx, 7
	shr rax, cl
	and rax, 255
	mov rdx, rax
	shr rdx, 7
	xor r9d, r9d
	sub r9, rdx
	xor rax, r9
	and rax, 255
	add rax, 1
	shr rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	mov ecx, 6144
	mul rcx
	lea rdx, {VG_P384_COMB}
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
	mov rax, r8
	shl rax, 58
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm15, rcx
	vpbroadcastq zmm15, xmm15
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
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3264]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+3648]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3840]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4224]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+4416]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+4608]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4800]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4992]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5184]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+5376]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5568]
	vpternlogd zmm3, zmm4, zmm11, 216
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5760]
	vmovdqu32 zmm5, ZMMWORD PTR [rdx+5952]
	vpternlogd zmm4, zmm5, zmm11, 216
	vpternlogd zmm3, zmm4, zmm12, 216
	vpternlogd zmm2, zmm3, zmm13, 216
	vpternlogd zmm1, zmm2, zmm14, 216
	vpternlogd zmm0, zmm1, zmm15, 216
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
	mov rdx, rdi
	add rdx, 3648
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+128]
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
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	xor eax, eax
	mov QWORD PTR [rdi+2296], rax
	mov QWORD PTR [rdi+2328], rax
	mov QWORD PTR [rdi+2360], rax
	mov QWORD PTR [rdi+2392], rax
	mov QWORD PTR [rdi+2424], rax
	mov QWORD PTR [rdi+2456], rax
	mov QWORD PTR [rdi+2488], rax
	mov eax, 1
	mov QWORD PTR [rdi+2264], rax
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
	vpermq ymm0, ymm0, 31
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
	vpermq ymm1, ymm1, 31
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
	vpermq ymm2, ymm2, 31
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
	vpermq ymm3, ymm3, 31
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
	vpermq ymm4, ymm4, 31
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
	vpermq ymm5, ymm5, 31
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
	vpermq ymm6, ymm6, 31
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
	vpermq ymm7, ymm7, 31
	vpbroadcastq ymm8, QWORD PTR [rdi+6016]
	vpbroadcastq ymm9, QWORD PTR [rdi+6024]
	vpbroadcastq ymm10, QWORD PTR [rdi+6032]
	vpbroadcastq ymm11, QWORD PTR [rdi+6040]
	vpbroadcastq ymm12, QWORD PTR [rdi+6048]
	vpbroadcastq ymm13, QWORD PTR [rdi+6056]
	vpbroadcastq ymm14, QWORD PTR [rdi+6064]
	vpbroadcastq ymm15, QWORD PTR [rdi+6072]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	xor r12d, r12d
	sub r12, 1
21:
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	mov QWORD PTR [r10+256], r12
	mov QWORD PTR [r10+264], r12
	add rbx, 1
	cmp rbx, 55
	je 22f
	mov rcx, rbx
	shl rcx, 3
	sub rcx, rbx
	add rcx, 63
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3584]
	and rcx, 7
	shr rax, cl
	and rax, 255
	mov rdx, rax
	shr rdx, 7
	xor r9d, r9d
	sub r9, rdx
	xor rax, r9
	and rax, 255
	add rax, 1
	shr rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	mov ecx, 6144
	mul rcx
	lea rdx, {VG_P384_COMB}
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
	mov rax, r8
	shl rax, 58
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm15, rcx
	vpbroadcastq zmm15, xmm15
	mov r11, rdi
	add r11, 3776
	mov ecx, 3
23:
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
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3264]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+3648]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3840]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4224]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+4416]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+4608]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4800]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4992]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5184]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+5376]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5568]
	vpternlogd zmm3, zmm4, zmm11, 216
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5760]
	vmovdqu32 zmm5, ZMMWORD PTR [rdx+5952]
	vpternlogd zmm4, zmm5, zmm11, 216
	vpternlogd zmm3, zmm4, zmm12, 216
	vpternlogd zmm2, zmm3, zmm13, 216
	vpternlogd zmm1, zmm2, zmm14, 216
	vpternlogd zmm0, zmm1, zmm15, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 23b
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
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+128]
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
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
22:
	vmovdqu64 ymm29, YMMWORD PTR [r10+152]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+2240]
	vpternlogq ymm0, ymm16, ymm29, 216
	vpternlogq ymm8, ymm16, ymm29, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2272]
	vpternlogq ymm1, ymm16, ymm29, 216
	vpternlogq ymm9, ymm16, ymm29, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+2304]
	vpternlogq ymm2, ymm16, ymm29, 216
	vpternlogq ymm10, ymm16, ymm29, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2336]
	vpternlogq ymm3, ymm16, ymm29, 216
	vpternlogq ymm11, ymm16, ymm29, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2368]
	vpternlogq ymm4, ymm16, ymm29, 216
	vpternlogq ymm12, ymm16, ymm29, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm13, YMMWORD PTR [rdi+2400]
	vpternlogq ymm5, ymm16, ymm29, 216
	vpternlogq ymm13, ymm16, ymm29, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2432]
	vpternlogq ymm6, ymm16, ymm29, 216
	vpternlogq ymm14, ymm16, ymm29, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm15, YMMWORD PTR [rdi+2464]
	vpternlogq ymm7, ymm16, ymm29, 216
	vpternlogq ymm15, ymm16, ymm29, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vpermq ymm8, ymm0, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm0, ymm31, 216
	vmovdqa64 ymm0, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vpermq ymm9, ymm1, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm1, ymm31, 216
	vmovdqa64 ymm1, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vpermq ymm10, ymm2, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm2, ymm31, 216
	vmovdqa64 ymm2, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vpermq ymm11, ymm3, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm3, ymm31, 216
	vmovdqa64 ymm3, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vpermq ymm12, ymm4, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm4, ymm31, 216
	vmovdqa64 ymm4, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vpermq ymm13, ymm5, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm5, ymm31, 216
	vmovdqa64 ymm5, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vpermq ymm14, ymm6, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm6, ymm31, 216
	vmovdqa64 ymm6, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	vpermq ymm15, ymm7, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm7, ymm31, 216
	vmovdqa64 ymm7, ymm16
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vpermq ymm8, ymm0, 255
	vpaddq ymm16, ymm0, ymm0
	vpaddq ymm16, ymm16, ymm8
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2240]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm0, ymm16
	vpternlogq ymm8, ymm18, ymm30, 216
	vpternlogq ymm0, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm0, ymm16
	vpermq ymm9, ymm1, 255
	vpaddq ymm16, ymm1, ymm1
	vpaddq ymm16, ymm16, ymm9
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2272]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm1, ymm16
	vpternlogq ymm9, ymm18, ymm30, 216
	vpternlogq ymm1, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm1, ymm16
	vpermq ymm10, ymm2, 255
	vpaddq ymm16, ymm2, ymm2
	vpaddq ymm16, ymm16, ymm10
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2304]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm2, ymm16
	vpternlogq ymm10, ymm18, ymm30, 216
	vpternlogq ymm2, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm2, ymm16
	vpermq ymm11, ymm3, 255
	vpaddq ymm16, ymm3, ymm3
	vpaddq ymm16, ymm16, ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2336]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm3, ymm16
	vpternlogq ymm11, ymm18, ymm30, 216
	vpternlogq ymm3, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm3, ymm16
	vpermq ymm12, ymm4, 255
	vpaddq ymm16, ymm4, ymm4
	vpaddq ymm16, ymm16, ymm12
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2368]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm4, ymm16
	vpternlogq ymm12, ymm18, ymm30, 216
	vpternlogq ymm4, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm4, ymm16
	vpermq ymm13, ymm5, 255
	vpaddq ymm16, ymm5, ymm5
	vpaddq ymm16, ymm16, ymm13
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2400]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm5, ymm16
	vpternlogq ymm13, ymm18, ymm30, 216
	vpternlogq ymm5, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm5, ymm16
	vpermq ymm14, ymm6, 255
	vpaddq ymm16, ymm6, ymm6
	vpaddq ymm16, ymm16, ymm14
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2432]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm6, ymm16
	vpternlogq ymm14, ymm18, ymm30, 216
	vpternlogq ymm6, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm6, ymm16
	vpermq ymm15, ymm7, 255
	vpaddq ymm16, ymm7, ymm7
	vpaddq ymm16, ymm16, ymm15
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2464]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm7, ymm16
	vpternlogq ymm15, ymm18, ymm30, 216
	vpternlogq ymm7, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm7, ymm16
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm27, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+208]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+240]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm0, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm0, 255
	vpsubq ymm18, ymm0, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2496]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm17
	vpternlogq ymm16, ymm0, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2240]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm1, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm1, 255
	vpsubq ymm18, ymm1, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2528]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
	vpternlogq ymm16, ymm1, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2272]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm2, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm2, 255
	vpsubq ymm18, ymm2, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm17
	vpternlogq ymm16, ymm2, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2304]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm3, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm3, 255
	vpsubq ymm18, ymm3, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2592]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm17
	vpternlogq ymm16, ymm3, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2336]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm4, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm4, 255
	vpsubq ymm18, ymm4, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2624]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm17
	vpternlogq ymm16, ymm4, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2368]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm5, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm5, 255
	vpsubq ymm18, ymm5, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2656]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm17
	vpternlogq ymm16, ymm5, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2400]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm6, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm6, 255
	vpsubq ymm18, ymm6, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2688]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm17
	vpternlogq ymm16, ymm6, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2432]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm7, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm7, 255
	vpsubq ymm18, ymm7, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2720]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm17
	vpternlogq ymm16, ymm7, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2464]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm16
	cmp rbx, 55
	jne 21b
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
	vpermq ymm8, ymm0, 81
	vpermq ymm0, ymm0, 11
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
	vpermq ymm9, ymm1, 81
	vpermq ymm1, ymm1, 11
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
	vpermq ymm10, ymm2, 81
	vpermq ymm2, ymm2, 11
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
	vpermq ymm11, ymm3, 81
	vpermq ymm3, ymm3, 11
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
	vpermq ymm12, ymm4, 81
	vpermq ymm4, ymm4, 11
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
	vpermq ymm13, ymm5, 81
	vpermq ymm5, ymm5, 11
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
	vpermq ymm14, ymm6, 81
	vpermq ymm6, ymm6, 11
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
	vpermq ymm15, ymm7, 81
	vpermq ymm7, ymm7, 11
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+32]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+32]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+32]
	vpaddq ymm24, ymm7, ymm24
	vpsrlq ymm23, ymm24, 48
	vpsllq ymm22, ymm23, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm24, ymm21
	vpsubq ymm31, ymm31, ymm22
	vpaddq ymm31, ymm31, ymm23
	vpaddq ymm29, ymm29, ymm22
	vpaddq ymm29, ymm29, ymm23
	vmovdqu64 ymm0, YMMWORD PTR [r10+96]
	vpandq ymm0, ymm31, ymm0
	vmovdqu64 ymm24, YMMWORD PTR [r10+96]
	vpandq ymm24, ymm30, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+96]
	vpandq ymm23, ymm29, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+96]
	vpandq ymm22, ymm28, ymm22
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm27, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+96]
	vpandq ymm19, ymm26, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm25, ymm18
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 48
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 48
	vpsrlq ymm27, ymm27, 48
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 48
	vpaddq ymm1, ymm24, ymm31
	vpaddq ymm2, ymm23, ymm30
	vpaddq ymm3, ymm22, ymm29
	vpaddq ymm4, ymm20, ymm28
	vpaddq ymm5, ymm19, ymm27
	vpaddq ymm6, ymm18, ymm26
	vpaddq ymm7, ymm21, ymm25
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vzeroupper
	mov rax, QWORD PTR [rdi+3040]
	mov rcx, QWORD PTR [rdi+3104]
	mov rdx, QWORD PTR [rdi+3168]
	mov r14, QWORD PTR [rdi+3232]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], rdx
	mov QWORD PTR [rdi+776], r11
	mov r8, QWORD PTR [rdi+3008]
	mov r9, QWORD PTR [rdi+3072]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3136]
	mov r12, QWORD PTR [rdi+3200]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+736]
	adc r9, QWORD PTR [rdi+744]
	adc r10, QWORD PTR [rdi+752]
	adc r11, QWORD PTR [rdi+760]
	adc r12, QWORD PTR [rdi+768]
	adc r13, QWORD PTR [rdi+776]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov rax, QWORD PTR [rdi+3048]
	mov rcx, QWORD PTR [rdi+3112]
	mov rdx, QWORD PTR [rdi+3176]
	mov r14, QWORD PTR [rdi+3240]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], rax
	mov QWORD PTR [rdi+800], r9
	mov QWORD PTR [rdi+808], r10
	mov QWORD PTR [rdi+816], rdx
	mov QWORD PTR [rdi+824], r11
	mov r8, QWORD PTR [rdi+3016]
	mov r9, QWORD PTR [rdi+3080]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3144]
	mov r12, QWORD PTR [rdi+3208]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	mov rax, QWORD PTR [rdi+3056]
	mov rcx, QWORD PTR [rdi+3120]
	mov rdx, QWORD PTR [rdi+3184]
	mov r14, QWORD PTR [rdi+3248]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov QWORD PTR [rdi+864], rdx
	mov QWORD PTR [rdi+872], r11
	mov r8, QWORD PTR [rdi+3024]
	mov r9, QWORD PTR [rdi+3088]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3152]
	mov r12, QWORD PTR [rdi+3216]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+832]
	adc r9, QWORD PTR [rdi+840]
	adc r10, QWORD PTR [rdi+848]
	adc r11, QWORD PTR [rdi+856]
	adc r12, QWORD PTR [rdi+864]
	adc r13, QWORD PTR [rdi+872]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	movabs rax, -8589934591
	mov QWORD PTR [rdi+880], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+888], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+896], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+904], rax
	mov eax, 1
	mov QWORD PTR [rdi+912], rax
	xor eax, eax
	mov QWORD PTR [rdi+920], rax
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+784]
	sbb r9, QWORD PTR [rdi+792]
	sbb r10, QWORD PTR [rdi+800]
	sbb r11, QWORD PTR [rdi+808]
	sbb r12, QWORD PTR [rdi+816]
	sbb r13, QWORD PTR [rdi+824]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1024], r8
	mov QWORD PTR [rdi+1032], r9
	mov QWORD PTR [rdi+1040], r10
	mov QWORD PTR [rdi+1048], r11
	mov QWORD PTR [rdi+1056], r12
	mov QWORD PTR [rdi+1064], r13
	mov rcx, QWORD PTR [rdi+1552]
	and rcx, 1
	sub rcx, 1
	mov rax, QWORD PTR [rdi+784]
	mov rdx, QWORD PTR [rdi+1024]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+792]
	mov rdx, QWORD PTR [rdi+1032]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+800]
	mov rdx, QWORD PTR [rdi+1040]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+808]
	mov rdx, QWORD PTR [rdi+1048]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+816]
	mov rdx, QWORD PTR [rdi+1056]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+824]
	mov rdx, QWORD PTR [rdi+1064]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rbx, QWORD PTR [rdi+1456]
	mov rbp, QWORD PTR [rdi+1464]
	mov r12, QWORD PTR [rdi+1472]
	mov r13, QWORD PTR [rdi+1480]
	mov r14, QWORD PTR [rdi+1488]
	mov r15, QWORD PTR [rdi+1496]
	ret
	.p2align 6
