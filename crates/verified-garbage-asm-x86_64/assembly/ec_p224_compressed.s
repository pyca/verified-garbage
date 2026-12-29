// The functions of `src/ec_p224_compressed.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p224_compress_public_key:
	push rbp
	mov rbp, rsp
	push rbx
	mov r8, rdx
	mov r9, rsi
	mov rcx, rsi
	add rcx, 1
	mov rsi, rcx
	mov rdx, rcx
	call {vg_p224_setup}
	call {vg_p224_peer}
	call {vg_p224_check_point}
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+1472]
	mov rdx, QWORD PTR [rdi+1216]
	and rdx, 1
	add rdx, 2
	and rdx, rcx
	mov BYTE PTR [rsi], dl
	mov rax, QWORD PTR [rdi+1120]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+21], rax
	mov rax, QWORD PTR [rdi+1128]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+13], rax
	mov rax, QWORD PTR [rdi+1136]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+5], rax
	mov rax, QWORD PTR [rdi+1144]
	and rax, rcx
	mov rdx, rax
	shr rdx, 24
	mov BYTE PTR [rsi+1], dl
	mov rdx, rax
	shr rdx, 16
	mov BYTE PTR [rsi+2], dl
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsi+3], dl
	mov rdx, rax
	mov BYTE PTR [rsi+4], dl
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	add rsp, 8
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	ret
	.p2align 6

vg_ec_p224_decompress_public_key:
	push rbp
	mov rbp, rsp
	push rbx
	mov r8, rdx
	mov r9, rsi
	mov rcx, rsi
	add rcx, 1
	mov rsi, rcx
	mov rdx, rcx
	call {vg_p224_setup}
	movabs rax, -4294967295
	mov QWORD PTR [rdi+1312], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+1320], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+1328], rax
	mov eax, -1
	mov QWORD PTR [rdi+1336], rax
	movabs rax, -1771939995251090995
	mov QWORD PTR [rdi+1344], rax
	movabs rax, 1187475804136674064
	mov QWORD PTR [rdi+1352], rax
	movabs rax, 4453702246874644817
	mov QWORD PTR [rdi+1360], rax
	mov eax, 2143301523
	mov QWORD PTR [rdi+1368], rax
	movzx edx, BYTE PTR [r9]
	mov QWORD PTR [rdi+1088], rdx
	and rdx, -2
	xor rdx, 2
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rdx, QWORD PTR [rdi+1120]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1128]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1136]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1144]
	sbb rdx, QWORD PTR [rdi+88]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov r14, 1120
	mov r15, 1312
	call {vg_p224_mul_p}
	mov QWORD PTR [rdi+1152], r12
	mov QWORD PTR [rdi+1160], r13
	mov QWORD PTR [rdi+1168], r8
	mov QWORD PTR [rdi+1176], r9
	mov r14, 1152
	mov r15, 1152
	call {vg_p224_mul_p}
	mov QWORD PTR [rdi+1376], r12
	mov QWORD PTR [rdi+1384], r13
	mov QWORD PTR [rdi+1392], r8
	mov QWORD PTR [rdi+1400], r9
	mov r14, 1376
	mov r15, 1152
	call {vg_p224_mul_p}
	mov QWORD PTR [rdi+1408], r12
	mov QWORD PTR [rdi+1416], r13
	mov QWORD PTR [rdi+1424], r8
	mov QWORD PTR [rdi+1432], r9
	mov r14, 256
	mov r15, 1152
	call {vg_p224_mul_p}
	mov QWORD PTR [rdi+1376], r12
	mov QWORD PTR [rdi+1384], r13
	mov QWORD PTR [rdi+1392], r8
	mov QWORD PTR [rdi+1400], r9
	mov r14d, 1408
	mov r15d, 1376
	mov r13d, 1280
	call {vg_p224_add_at}
	mov r14d, 1280
	mov r15d, 1344
	mov r13d, 1408
	call {vg_p224_add_at}
	mov rax, -1
	mov QWORD PTR [rdi+448], rax
	movabs rax, 9223372036854775807
	mov QWORD PTR [rdi+456], rax
	xor eax, eax
	mov QWORD PTR [rdi+464], rax
	mov QWORD PTR [rdi+472], rax
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+448]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1768], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1769], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1770], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1771], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1772], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1773], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1774], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1775], dl
	add rbx, 1
	cmp rbx, 32
	jne 20b
	mov r14d, 992
	mov r15d, 224
	call {vg_p224_copy}
	mov ebx, 256
21:
	sub rbx, 1
	mov r14d, 992
	movabs r15, -2304998584283560992
	call {vg_p224_mul_at}
	mov r14d, 992
	movabs r15, 1125899906844032
	call {vg_p224_mul_at}
	movzx eax, BYTE PTR [rdi+rbx*1+1768]
	xor ecx, ecx
	sub rcx, rax
	mov r13d, 992
	mov r14d, 992
	mov r15d, 1024
	call {vg_p224_select}
	test rbx, rbx
	jne 21b
	mov r14, 992
	mov r15, 1408
	call {vg_p224_mul_p}
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov QWORD PTR [rdi+976], r8
	mov QWORD PTR [rdi+984], r9
	mov r14, 992
	mov r15, 960
	call {vg_p224_mul_p}
	mov QWORD PTR [rdi+992], r12
	mov QWORD PTR [rdi+1000], r13
	mov QWORD PTR [rdi+1008], r8
	mov QWORD PTR [rdi+1016], r9
	mov r14d, 800
	mov r15d, 992
	call {vg_p224_copy}
	mov r14d, 992
	mov r15d, 960
	call {vg_p224_copy}
	movabs rax, 1675675204294179948
	mov QWORD PTR [rdi+832], rax
	movabs rax, 8676675466002440763
	mov QWORD PTR [rdi+840], rax
	movabs rax, 7871776412688014923
	mov QWORD PTR [rdi+848], rax
	mov eax, -1558504028
	mov QWORD PTR [rdi+856], rax
	mov eax, 95
	mov QWORD PTR [rdi+864], rax
22:
	mov r14d, 896
	mov r15d, 800
	call {vg_p224_copy}
	mov rbx, QWORD PTR [rdi+864]
	sub rbx, 1
	test rbx, rbx
	je 23f
24:
	mov r14d, 896
	movabs r15, -9222527611924642944
	call {vg_p224_mul_at}
	sub rbx, 1
	test rbx, rbx
	jne 24b
23:
	mov r14d, 896
	mov r15d, 224
	mov r13d, 1248
	call {vg_p224_sub_at}
	mov rdx, QWORD PTR [rdi+1248]
	or rdx, QWORD PTR [rdi+1256]
	or rdx, QWORD PTR [rdi+1264]
	or rdx, QWORD PTR [rdi+1272]
	cmp rdx, 1
	sbb rdx, rdx
	mov rcx, rdx
	mov r13d, 928
	mov r14d, 832
	mov r15d, 224
	call {vg_p224_select}
	mov r14d, 992
	movabs r15, -2304998584283561056
	call {vg_p224_mul_at}
	mov r14d, 928
	movabs r15, -6916684602710948960
	call {vg_p224_mul_at}
	mov r14d, 800
	movabs r15, 2306687434143826848
	call {vg_p224_mul_at}
	mov r14d, 832
	movabs r15, 4612530443357520704
	call {vg_p224_mul_at}
	mov rbx, QWORD PTR [rdi+864]
	sub rbx, 1
	mov QWORD PTR [rdi+864], rbx
	test rbx, rbx
	jne 22b
	mov r14, 992
	mov r15, 192
	call {vg_p224_mul_p}
	mov QWORD PTR [rdi+1216], r12
	mov QWORD PTR [rdi+1224], r13
	mov QWORD PTR [rdi+1232], r8
	mov QWORD PTR [rdi+1240], r9
	mov r14d, 160
	mov r15d, 1216
	mov r13d, 1248
	call {vg_p224_sub_at}
	mov rdx, QWORD PTR [rdi+1216]
	xor rdx, QWORD PTR [rdi+1088]
	and rdx, 1
	xor ecx, ecx
	sub rcx, rdx
	mov r13d, 1216
	mov r14d, 1216
	mov r15d, 1248
	call {vg_p224_select}
	mov r14, 1216
	mov r15, 1312
	call {vg_p224_mul_p}
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r8
	mov QWORD PTR [rdi+1208], r9
	mov r14, 1184
	mov r15, 1184
	call {vg_p224_mul_p}
	mov QWORD PTR [rdi+1376], r12
	mov QWORD PTR [rdi+1384], r13
	mov QWORD PTR [rdi+1392], r8
	mov QWORD PTR [rdi+1400], r9
	mov r14d, 1376
	mov r15d, 1408
	mov r13d, 1280
	call {vg_p224_sub_at}
	mov rdx, QWORD PTR [rdi+1280]
	or rdx, QWORD PTR [rdi+1288]
	or rdx, QWORD PTR [rdi+1296]
	or rdx, QWORD PTR [rdi+1304]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rdx, QWORD PTR [rdi+1216]
	xor rdx, QWORD PTR [rdi+1088]
	and rdx, 1
	xor ecx, ecx
	sub rcx, rdx
	mov rdx, rcx
	xor rdx, -1
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+1472]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+1120]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+21], rax
	mov rax, QWORD PTR [rdi+1128]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+13], rax
	mov rax, QWORD PTR [rdi+1136]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+5], rax
	mov rax, QWORD PTR [rdi+1144]
	and rax, rcx
	mov rdx, rax
	shr rdx, 24
	mov BYTE PTR [rsi+1], dl
	mov rdx, rax
	shr rdx, 16
	mov BYTE PTR [rsi+2], dl
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsi+3], dl
	mov rdx, rax
	mov BYTE PTR [rsi+4], dl
	mov rax, QWORD PTR [rdi+1216]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
	mov rax, QWORD PTR [rdi+1224]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1232]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1240]
	and rax, rcx
	mov rdx, rax
	shr rdx, 24
	mov BYTE PTR [rsi+29], dl
	mov rdx, rax
	shr rdx, 16
	mov BYTE PTR [rsi+30], dl
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsi+31], dl
	mov rdx, rax
	mov BYTE PTR [rsi+32], dl
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	add rsp, 8
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	ret
	.p2align 6
