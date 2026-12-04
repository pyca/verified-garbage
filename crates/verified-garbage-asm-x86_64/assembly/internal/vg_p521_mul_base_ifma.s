// The functions of `src/internal/vg_p521_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_base_ifma:
	mov QWORD PTR [rdi+2152], rbx
	mov QWORD PTR [rdi+2160], rbp
	mov QWORD PTR [rdi+2168], r12
	mov QWORD PTR [rdi+2176], r13
	mov QWORD PTR [rdi+2184], r14
	mov QWORD PTR [rdi+2192], r15
	xor eax, eax
	mov QWORD PTR [rdi+5824], rax
	mov rax, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+5832], rax
	mov rax, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+5840], rax
	mov rax, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+5848], rax
	mov rax, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+5856], rax
	mov rax, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+5864], rax
	mov rax, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+5872], rax
	mov rax, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+5880], rax
	mov rax, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+5888], rax
	mov rax, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+5896], rax
	movabs rax, -4940528924288850935
	mov QWORD PTR [rdi+1704], rax
	movabs rax, 4302566813442262958
	mov QWORD PTR [rdi+1712], rax
	movabs rax, 9208736750959699408
	mov QWORD PTR [rdi+1720], rax
	movabs rax, 5874531763869423211
	mov QWORD PTR [rdi+1728], rax
	mov rax, -6
	mov QWORD PTR [rdi+1736], rax
	mov rax, -1
	mov QWORD PTR [rdi+1744], rax
	mov QWORD PTR [rdi+1752], rax
	mov QWORD PTR [rdi+1760], rax
	mov eax, 511
	mov QWORD PTR [rdi+1768], rax
	mov r8, QWORD PTR [rdi+1704]
	sub r8, QWORD PTR [rdi+5832]
	mov QWORD PTR [rdi+1704], r8
	mov r8, QWORD PTR [rdi+1712]
	sbb r8, QWORD PTR [rdi+5840]
	mov QWORD PTR [rdi+1712], r8
	mov r8, QWORD PTR [rdi+1720]
	sbb r8, QWORD PTR [rdi+5848]
	mov QWORD PTR [rdi+1720], r8
	mov r8, QWORD PTR [rdi+1728]
	sbb r8, QWORD PTR [rdi+5856]
	mov QWORD PTR [rdi+1728], r8
	mov r8, QWORD PTR [rdi+1736]
	sbb r8, QWORD PTR [rdi+5864]
	mov QWORD PTR [rdi+1736], r8
	mov r8, QWORD PTR [rdi+1744]
	sbb r8, QWORD PTR [rdi+5872]
	mov QWORD PTR [rdi+1744], r8
	mov r8, QWORD PTR [rdi+1752]
	sbb r8, QWORD PTR [rdi+5880]
	mov QWORD PTR [rdi+1752], r8
	mov r8, QWORD PTR [rdi+1760]
	sbb r8, QWORD PTR [rdi+5888]
	mov QWORD PTR [rdi+1760], r8
	mov r8, QWORD PTR [rdi+1768]
	sbb r8, QWORD PTR [rdi+5896]
	mov QWORD PTR [rdi+1768], r8
	mov rcx, QWORD PTR [rdi+5832]
	and rcx, 1
	sub rcx, 1
	mov rax, QWORD PTR [rdi+5832]
	mov rdx, QWORD PTR [rdi+1704]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+5832], rax
	mov rax, QWORD PTR [rdi+5840]
	mov rdx, QWORD PTR [rdi+1712]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+5840], rax
	mov rax, QWORD PTR [rdi+5848]
	mov rdx, QWORD PTR [rdi+1720]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+5848], rax
	mov rax, QWORD PTR [rdi+5856]
	mov rdx, QWORD PTR [rdi+1728]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+5856], rax
	mov rax, QWORD PTR [rdi+5864]
	mov rdx, QWORD PTR [rdi+1736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+5864], rax
	mov rax, QWORD PTR [rdi+5872]
	mov rdx, QWORD PTR [rdi+1744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+5872], rax
	mov rax, QWORD PTR [rdi+5880]
	mov rdx, QWORD PTR [rdi+1752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+5880], rax
	mov rax, QWORD PTR [rdi+5888]
	mov rdx, QWORD PTR [rdi+1760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+5888], rax
	mov rax, QWORD PTR [rdi+5896]
	mov rdx, QWORD PTR [rdi+1768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+5896], rax
	movabs rax, 4611686018427355136
	mov QWORD PTR [rdi+5312], rax
	mov QWORD PTR [rdi+5320], rax
	mov QWORD PTR [rdi+5328], rax
	mov QWORD PTR [rdi+5336], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+5344], rax
	mov QWORD PTR [rdi+5352], rax
	mov QWORD PTR [rdi+5360], rax
	mov QWORD PTR [rdi+5368], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+5376], rax
	mov QWORD PTR [rdi+5384], rax
	mov QWORD PTR [rdi+5392], rax
	mov QWORD PTR [rdi+5400], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+5408], rax
	mov QWORD PTR [rdi+5416], rax
	mov QWORD PTR [rdi+5424], rax
	mov QWORD PTR [rdi+5432], rax
	mov rax, -1
	mov QWORD PTR [rdi+5440], rax
	mov QWORD PTR [rdi+5448], rax
	xor eax, eax
	mov QWORD PTR [rdi+5456], rax
	mov QWORD PTR [rdi+5464], rax
	mov QWORD PTR [rdi+5472], rax
	mov rax, -1
	mov QWORD PTR [rdi+5480], rax
	mov QWORD PTR [rdi+5488], rax
	xor eax, eax
	mov QWORD PTR [rdi+5496], rax
	mov rax, -1
	mov QWORD PTR [rdi+5504], rax
	xor eax, eax
	mov QWORD PTR [rdi+5512], rax
	mov QWORD PTR [rdi+5520], rax
	mov QWORD PTR [rdi+5528], rax
	mov rax, -1
	mov QWORD PTR [rdi+5536], rax
	xor eax, eax
	mov QWORD PTR [rdi+5544], rax
	mov QWORD PTR [rdi+5552], rax
	mov QWORD PTR [rdi+5560], rax
	mov QWORD PTR [rdi+5568], rax
	mov QWORD PTR [rdi+5576], rax
	mov r10, rdi
	add r10, 5312
	xor ebx, ebx
	mov rcx, rbx
	shl rcx, 3
	sub rcx, rbx
	add rcx, 63
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+5824]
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
	mov ecx, 9216
	mul rcx
	lea rdx, {VG_P521_COMB}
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
	add r11, 5952
	mov ecx, 9
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+4608]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+5184]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+5760]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+6336]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+6912]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+7488]
	vpternlogd zmm2, zmm3, zmm12, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+8064]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+8640]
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
	add rdx, 5952
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5632], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5696], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5712], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 5632
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm26, YMMWORD PTR [r10+128]
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpandq ymm27, ymm27, ymm26
	vpandq ymm28, ymm28, ymm26
	vpbroadcastq ymm0, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpsrlq ymm0, ymm0, 7
	vpandq ymm0, ymm0, ymm28
	vpbroadcastq ymm1, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpsrlq ymm1, ymm1, 7
	vpandq ymm1, ymm1, ymm27
	vpbroadcastq ymm2, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+90]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpsrlq ymm2, ymm2, 6
	vpandq ymm2, ymm2, ymm28
	vpbroadcastq ymm3, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+96]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpsrlq ymm3, ymm3, 6
	vpandq ymm3, ymm3, ymm27
	vpbroadcastq ymm4, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+102]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpsrlq ymm4, ymm4, 5
	vpandq ymm4, ymm4, ymm27
	vpbroadcastq ymm5, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+108]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpsrlq ymm5, ymm5, 4
	vpandq ymm5, ymm5, ymm28
	vpbroadcastq ymm6, QWORD PTR [rdx+42]
	vpbroadcastq ymm17, QWORD PTR [rdx+114]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpsrlq ymm6, ymm6, 4
	vpandq ymm6, ymm6, ymm27
	vpbroadcastq ymm7, QWORD PTR [rdx+48]
	vpbroadcastq ymm17, QWORD PTR [rdx+120]
	vpternlogq ymm7, ymm17, ymm29, 216
	vpsrlq ymm7, ymm7, 3
	vpandq ymm7, ymm7, ymm27
	vpbroadcastq ymm8, QWORD PTR [rdx+54]
	vpbroadcastq ymm17, QWORD PTR [rdx+126]
	vpternlogq ymm8, ymm17, ymm29, 216
	vpsrlq ymm8, ymm8, 2
	vpandq ymm8, ymm8, ymm28
	vpbroadcastq ymm9, QWORD PTR [rdx+60]
	vpbroadcastq ymm17, QWORD PTR [rdx+132]
	vpternlogq ymm9, ymm17, ymm29, 216
	vpsrlq ymm9, ymm9, 2
	vpbroadcastq ymm18, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm18, ymm17, ymm29, 216
	vpsllq ymm18, ymm18, 39
	vpaddq ymm9, ymm9, ymm18
	vpandq ymm9, ymm9, ymm27
	vpbroadcastq ymm10, QWORD PTR [rdx+1]
	vpbroadcastq ymm17, QWORD PTR [rdx+73]
	vpternlogq ymm10, ymm17, ymm29, 216
	vpsrlq ymm10, ymm10, 0
	vpandq ymm10, ymm10, ymm27
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vpxorq ymm8, ymm8, ymm30
	vpsubq ymm8, ymm8, ymm30
	vpxorq ymm9, ymm9, ymm30
	vpsubq ymm9, ymm9, ymm30
	vpxorq ymm10, ymm10, ymm30
	vpsubq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
	xor eax, eax
	mov QWORD PTR [rdi+3384], rax
	mov QWORD PTR [rdi+3416], rax
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3480], rax
	mov QWORD PTR [rdi+3512], rax
	mov QWORD PTR [rdi+3544], rax
	mov QWORD PTR [rdi+3576], rax
	mov QWORD PTR [rdi+3608], rax
	mov QWORD PTR [rdi+3640], rax
	mov QWORD PTR [rdi+3672], rax
	mov eax, 1
	mov QWORD PTR [rdi+3352], rax
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 31
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 31
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 31
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 31
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 31
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 31
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 31
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 31
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 31
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vpermq ymm9, ymm9, 31
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 31
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	xor r12d, r12d
	sub r12, 1
21:
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	mov QWORD PTR [r10+256], r12
	mov QWORD PTR [r10+264], r12
	add rbx, 1
	cmp rbx, 75
	je 22f
	mov rcx, rbx
	shl rcx, 3
	sub rcx, rbx
	add rcx, 63
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+5824]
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
	mov ecx, 9216
	mul rcx
	lea rdx, {VG_P521_COMB}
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
	add r11, 5952
	mov ecx, 9
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+4608]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+5184]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+5760]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+6336]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+6912]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+7488]
	vpternlogd zmm2, zmm3, zmm12, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+8064]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+8640]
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
	add rdx, 5952
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5632], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5696], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5712], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 5632
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm26, YMMWORD PTR [r10+128]
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpandq ymm27, ymm27, ymm26
	vpandq ymm28, ymm28, ymm26
	vpbroadcastq ymm0, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpsrlq ymm0, ymm0, 7
	vpandq ymm0, ymm0, ymm28
	vpbroadcastq ymm1, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpsrlq ymm1, ymm1, 7
	vpandq ymm1, ymm1, ymm27
	vpbroadcastq ymm2, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+90]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpsrlq ymm2, ymm2, 6
	vpandq ymm2, ymm2, ymm28
	vpbroadcastq ymm3, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+96]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpsrlq ymm3, ymm3, 6
	vpandq ymm3, ymm3, ymm27
	vpbroadcastq ymm4, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+102]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpsrlq ymm4, ymm4, 5
	vpandq ymm4, ymm4, ymm27
	vpbroadcastq ymm5, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+108]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpsrlq ymm5, ymm5, 4
	vpandq ymm5, ymm5, ymm28
	vpbroadcastq ymm6, QWORD PTR [rdx+42]
	vpbroadcastq ymm17, QWORD PTR [rdx+114]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpsrlq ymm6, ymm6, 4
	vpandq ymm6, ymm6, ymm27
	vpbroadcastq ymm7, QWORD PTR [rdx+48]
	vpbroadcastq ymm17, QWORD PTR [rdx+120]
	vpternlogq ymm7, ymm17, ymm29, 216
	vpsrlq ymm7, ymm7, 3
	vpandq ymm7, ymm7, ymm27
	vpbroadcastq ymm8, QWORD PTR [rdx+54]
	vpbroadcastq ymm17, QWORD PTR [rdx+126]
	vpternlogq ymm8, ymm17, ymm29, 216
	vpsrlq ymm8, ymm8, 2
	vpandq ymm8, ymm8, ymm28
	vpbroadcastq ymm9, QWORD PTR [rdx+60]
	vpbroadcastq ymm17, QWORD PTR [rdx+132]
	vpternlogq ymm9, ymm17, ymm29, 216
	vpsrlq ymm9, ymm9, 2
	vpbroadcastq ymm18, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm18, ymm17, ymm29, 216
	vpsllq ymm18, ymm18, 39
	vpaddq ymm9, ymm9, ymm18
	vpandq ymm9, ymm9, ymm27
	vpbroadcastq ymm10, QWORD PTR [rdx+1]
	vpbroadcastq ymm17, QWORD PTR [rdx+73]
	vpternlogq ymm10, ymm17, ymm29, 216
	vpsrlq ymm10, ymm10, 0
	vpandq ymm10, ymm10, ymm27
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vpxorq ymm8, ymm8, ymm30
	vpsubq ymm8, ymm8, ymm30
	vpxorq ymm9, ymm9, ymm30
	vpsubq ymm9, ymm9, ymm30
	vpxorq ymm10, ymm10, ymm30
	vpsubq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
22:
	vmovdqu64 ymm29, YMMWORD PTR [r10+152]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3328]
	vpternlogq ymm0, ymm22, ymm29, 216
	vpternlogq ymm11, ymm22, ymm29, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3360]
	vpternlogq ymm1, ymm22, ymm29, 216
	vpternlogq ymm12, ymm22, ymm29, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3392]
	vpternlogq ymm2, ymm22, ymm29, 216
	vpternlogq ymm13, ymm22, ymm29, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3424]
	vpternlogq ymm3, ymm22, ymm29, 216
	vpternlogq ymm14, ymm22, ymm29, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3456]
	vpternlogq ymm4, ymm22, ymm29, 216
	vpternlogq ymm15, ymm22, ymm29, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3488]
	vpternlogq ymm5, ymm22, ymm29, 216
	vpternlogq ymm16, ymm22, ymm29, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3520]
	vpternlogq ymm6, ymm22, ymm29, 216
	vpternlogq ymm17, ymm22, ymm29, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
	vpternlogq ymm7, ymm22, ymm29, 216
	vpternlogq ymm18, ymm22, ymm29, 216
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3584]
	vpternlogq ymm8, ymm22, ymm29, 216
	vpternlogq ymm19, ymm22, ymm29, 216
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
	vpternlogq ymm9, ymm22, ymm29, 216
	vpternlogq ymm20, ymm22, ymm29, 216
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3648]
	vpternlogq ymm10, ymm22, ymm29, 216
	vpternlogq ymm21, ymm22, ymm29, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vpermq ymm11, ymm0, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm0, ymm31, 216
	vmovdqa64 ymm0, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vpermq ymm12, ymm1, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm1, ymm31, 216
	vmovdqa64 ymm1, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vpermq ymm13, ymm2, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm2, ymm31, 216
	vmovdqa64 ymm2, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vpermq ymm14, ymm3, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm3, ymm31, 216
	vmovdqa64 ymm3, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vpermq ymm15, ymm4, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm4, ymm31, 216
	vmovdqa64 ymm4, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vpermq ymm16, ymm5, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm5, ymm31, 216
	vmovdqa64 ymm5, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vpermq ymm17, ymm6, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm6, ymm31, 216
	vmovdqa64 ymm6, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vpermq ymm18, ymm7, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm7, ymm31, 216
	vmovdqa64 ymm7, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vpermq ymm19, ymm8, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm8, ymm31, 216
	vmovdqa64 ymm8, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vpermq ymm20, ymm9, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm9, ymm31, 216
	vmovdqa64 ymm9, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
	vpermq ymm21, ymm10, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm10, ymm31, 216
	vmovdqa64 ymm10, ymm22
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vpermq ymm11, ymm0, 255
	vpaddq ymm22, ymm0, ymm0
	vpaddq ymm22, ymm22, ymm11
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3328]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm0, ymm22
	vpternlogq ymm11, ymm24, ymm30, 216
	vpternlogq ymm0, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4032]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm0, ymm22
	vpermq ymm12, ymm1, 255
	vpaddq ymm22, ymm1, ymm1
	vpaddq ymm22, ymm22, ymm12
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3360]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm1, ymm22
	vpternlogq ymm12, ymm24, ymm30, 216
	vpternlogq ymm1, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4064]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm1, ymm22
	vpermq ymm13, ymm2, 255
	vpaddq ymm22, ymm2, ymm2
	vpaddq ymm22, ymm22, ymm13
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3392]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm2, ymm22
	vpternlogq ymm13, ymm24, ymm30, 216
	vpternlogq ymm2, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4096]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm2, ymm22
	vpermq ymm14, ymm3, 255
	vpaddq ymm22, ymm3, ymm3
	vpaddq ymm22, ymm22, ymm14
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3424]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm3, ymm22
	vpternlogq ymm14, ymm24, ymm30, 216
	vpternlogq ymm3, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4128]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm3, ymm22
	vpermq ymm15, ymm4, 255
	vpaddq ymm22, ymm4, ymm4
	vpaddq ymm22, ymm22, ymm15
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3456]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm4, ymm22
	vpternlogq ymm15, ymm24, ymm30, 216
	vpternlogq ymm4, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4160]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm4, ymm22
	vpermq ymm16, ymm5, 255
	vpaddq ymm22, ymm5, ymm5
	vpaddq ymm22, ymm22, ymm16
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3488]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm5, ymm22
	vpternlogq ymm16, ymm24, ymm30, 216
	vpternlogq ymm5, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4192]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm5, ymm22
	vpermq ymm17, ymm6, 255
	vpaddq ymm22, ymm6, ymm6
	vpaddq ymm22, ymm22, ymm17
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3520]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm6, ymm22
	vpternlogq ymm17, ymm24, ymm30, 216
	vpternlogq ymm6, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4224]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm6, ymm22
	vpermq ymm18, ymm7, 255
	vpaddq ymm22, ymm7, ymm7
	vpaddq ymm22, ymm22, ymm18
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3552]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm7, ymm22
	vpternlogq ymm18, ymm24, ymm30, 216
	vpternlogq ymm7, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4256]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm7, ymm22
	vpermq ymm19, ymm8, 255
	vpaddq ymm22, ymm8, ymm8
	vpaddq ymm22, ymm22, ymm19
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3584]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm8, ymm22
	vpternlogq ymm19, ymm24, ymm30, 216
	vpternlogq ymm8, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4288]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm8, ymm22
	vpermq ymm20, ymm9, 255
	vpaddq ymm22, ymm9, ymm9
	vpaddq ymm22, ymm22, ymm20
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3616]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm9, ymm22
	vpternlogq ymm20, ymm24, ymm30, 216
	vpternlogq ymm9, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4320]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm9, ymm22
	vpermq ymm21, ymm10, 255
	vpaddq ymm22, ymm10, ymm10
	vpaddq ymm22, ymm22, ymm21
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3648]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm10, ymm22
	vpternlogq ymm21, ymm24, ymm30, 216
	vpternlogq ymm10, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4352]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm10, ymm22
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm27, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+208]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+240]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm0, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm0, 255
	vpsubq ymm24, ymm0, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3680]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm23
	vpternlogq ymm22, ymm0, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3328]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm1, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm1, 255
	vpsubq ymm24, ymm1, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3712]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm23
	vpternlogq ymm22, ymm1, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3360]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm2, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm2, 255
	vpsubq ymm24, ymm2, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3744]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm23
	vpternlogq ymm22, ymm2, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3392]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm3, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm3, 255
	vpsubq ymm24, ymm3, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3776]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm23
	vpternlogq ymm22, ymm3, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3424]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm4, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm4, 255
	vpsubq ymm24, ymm4, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3808]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm23
	vpternlogq ymm22, ymm4, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3456]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm5, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm5, 255
	vpsubq ymm24, ymm5, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3840]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm23
	vpternlogq ymm22, ymm5, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3488]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm6, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm6, 255
	vpsubq ymm24, ymm6, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3872]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm23
	vpternlogq ymm22, ymm6, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3520]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm7, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm7, 255
	vpsubq ymm24, ymm7, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3904]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm23
	vpternlogq ymm22, ymm7, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3552]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm8, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm8, 255
	vpsubq ymm24, ymm8, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3936]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm23
	vpternlogq ymm22, ymm8, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3584]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm9, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm9, 255
	vpsubq ymm24, ymm9, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3968]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm23
	vpternlogq ymm22, ymm9, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3616]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm10, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm10, 255
	vpsubq ymm24, ymm10, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4000]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm23
	vpternlogq ymm22, ymm10, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3648]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm22
	cmp rbx, 75
	jne 21b
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vpermq ymm11, ymm0, 81
	vpermq ymm0, ymm0, 11
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vpermq ymm12, ymm1, 81
	vpermq ymm1, ymm1, 11
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vpermq ymm13, ymm2, 81
	vpermq ymm2, ymm2, 11
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vpermq ymm14, ymm3, 81
	vpermq ymm3, ymm3, 11
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vpermq ymm15, ymm4, 81
	vpermq ymm4, ymm4, 11
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vpermq ymm16, ymm5, 81
	vpermq ymm5, ymm5, 11
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vpermq ymm17, ymm6, 81
	vpermq ymm6, ymm6, 11
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vpermq ymm18, ymm7, 81
	vpermq ymm7, ymm7, 11
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vpermq ymm19, ymm8, 81
	vpermq ymm8, ymm8, 11
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vpermq ymm20, ymm9, 81
	vpermq ymm9, ymm9, 11
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vpermq ymm21, ymm10, 81
	vpermq ymm10, ymm10, 11
	call {vg_p521_mul4_ifma}
	call {vg_p521_words_ifma}
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	add rdi, 1144
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1144
	add rdi, 1216
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	mov r12, rsi
	mov esi, 1072
	mov edx, 1072
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 280
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 864
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 560
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1704
	mov rcx, QWORD PTR [rdi+2296]
	and rcx, 1
	sub rcx, 1
	mov rax, QWORD PTR [rdi+1144]
	mov rdx, QWORD PTR [rdi+1704]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1152]
	mov rdx, QWORD PTR [rdi+1712]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1160]
	mov rdx, QWORD PTR [rdi+1720]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1168]
	mov rdx, QWORD PTR [rdi+1728]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+1176]
	mov rdx, QWORD PTR [rdi+1736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+1184]
	mov rdx, QWORD PTR [rdi+1744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1192]
	mov rdx, QWORD PTR [rdi+1752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1200]
	mov rdx, QWORD PTR [rdi+1760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1208]
	mov rdx, QWORD PTR [rdi+1768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1208], rax
	mov rbx, QWORD PTR [rdi+2152]
	mov rbp, QWORD PTR [rdi+2160]
	mov r12, QWORD PTR [rdi+2168]
	mov r13, QWORD PTR [rdi+2176]
	mov r14, QWORD PTR [rdi+2184]
	mov r15, QWORD PTR [rdi+2192]
	ret
	.p2align 6
