// The functions of `src/internal/vg_p384_mul_base.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_base:
	mov QWORD PTR [rdi+1456], rbx
	mov QWORD PTR [rdi+1464], rbp
	mov QWORD PTR [rdi+1472], r12
	mov QWORD PTR [rdi+1480], r13
	mov QWORD PTR [rdi+1488], r14
	mov QWORD PTR [rdi+1496], r15
	movabs rax, -8536024116973704378
	mov QWORD PTR [rdi+880], rax
	movabs rax, 6049171194801269826
	mov QWORD PTR [rdi+888], rax
	movabs rax, 2039665808462080272
	mov QWORD PTR [rdi+896], rax
	xor eax, eax
	mov QWORD PTR [rdi+904], rax
	mov QWORD PTR [rdi+912], rax
	mov QWORD PTR [rdi+920], rax
	mov QWORD PTR [rdi+928], rax
	mov r8, QWORD PTR [rdi+880]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+880], r8
	mov r8, QWORD PTR [rdi+888]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+888], r8
	mov r8, QWORD PTR [rdi+896]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+896], r8
	mov r8, QWORD PTR [rdi+904]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+904], r8
	mov r8, QWORD PTR [rdi+912]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+912], r8
	mov r8, QWORD PTR [rdi+920]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+920], r8
	mov r8, QWORD PTR [rdi+928]
	adc r8, 0
	mov QWORD PTR [rdi+928], r8
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+880]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+2224], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+2320], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+2416], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+2512], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+2225], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+2321], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+2417], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+2513], dl
	add rbx, 1
	cmp rbx, 48
	jne 20b
	mov QWORD PTR [rdi+2608], rsi
	mov ebx, 63
	mov rax, rbx
	mov ecx, 6
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2228]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2227]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2226]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2225]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2224]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+2229]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	sub rax, 16
	cmovb rax, rbx
	mov rcx, rax
	sub rax, 16
	cmovb rax, rcx
	mov rcx, rax
	sub rax, 16
	cmovb rax, rcx
	mov ecx, 3072
	mul rcx
	lea rdx, {VG_P384_HCOMB64}
	add rdx, rax
	mov QWORD PTR [rdi+2000], rdx
	mov eax, 1
	movq xmm12, rax
	mov eax, 2
	movq xmm13, rax
	pshufd xmm14, xmm13, 0
	punpckldq xmm12, xmm13
	pshufd xmm12, xmm12, 80
	movdqu XMMWORD PTR [rdi+2008], xmm12
	movq xmm15, r8
	pshufd xmm15, xmm15, 0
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
	call {vg_p384_comb_sel}
	call {vg_p384_comb_fold}
	call {vg_p384_comb_negy}
	movabs rax, -8589934591
	mov QWORD PTR [rdi+832], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+840], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+848], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+856], rax
	mov eax, 1
	mov QWORD PTR [rdi+864], rax
	xor eax, eax
	mov QWORD PTR [rdi+872], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+1448], rax
	lea rdx, {VG_P384_HCOMB64}
	xor r8d, r8d
	mov QWORD PTR [rdi+2000], rdx
	mov eax, 1
	movq xmm12, rax
	mov eax, 2
	movq xmm13, rax
	pshufd xmm14, xmm13, 0
	punpckldq xmm12, xmm13
	pshufd xmm12, xmm12, 80
	movdqu XMMWORD PTR [rdi+2008], xmm12
	movq xmm15, r8
	pshufd xmm15, xmm15, 0
	mov esi, 1024
	mov ebp, 832
	mov ebx, 736
	mov r14d, 1072
	mov r15d, 832
	mov r13d, 784
	call {vg_p384_mul2}
	mov ebx, 63
	call {vg_p384_comb_next}
	call {vg_p384_comb_sel}
21:
	call {vg_p384_comb_fold}
	sub rbx, 1
	call {vg_p384_comb_negy}
	call {vg_p384_comb_next}
	mov esi, 1024
	mov ebp, 832
	mov ebx, 1120
	mov r14d, 1072
	mov r15d, 1408
	mov r13d, 1168
	call {vg_p384_mul2}
	mov r8, QWORD PTR [rdi+1120]
	mov r9, QWORD PTR [rdi+1128]
	mov r10, QWORD PTR [rdi+1136]
	mov r11, QWORD PTR [rdi+1144]
	mov r12, QWORD PTR [rdi+1152]
	mov r13, QWORD PTR [rdi+1160]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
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
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov QWORD PTR [rdi+1144], r11
	mov QWORD PTR [rdi+1152], r12
	mov QWORD PTR [rdi+1160], r13
	mov r8, QWORD PTR [rdi+1168]
	mov r9, QWORD PTR [rdi+1176]
	mov r10, QWORD PTR [rdi+1184]
	mov r11, QWORD PTR [rdi+1192]
	mov r12, QWORD PTR [rdi+1200]
	mov r13, QWORD PTR [rdi+1208]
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
	mov QWORD PTR [rdi+1168], r8
	mov QWORD PTR [rdi+1176], r9
	mov QWORD PTR [rdi+1184], r10
	mov QWORD PTR [rdi+1192], r11
	mov QWORD PTR [rdi+1200], r12
	mov QWORD PTR [rdi+1208], r13
	mov esi, 1120
	mov ebp, 0
	mov ebx, 1216
	mov r14d, 1168
	mov r13d, 1264
	call {vg_p384_mul2}
	mov esi, 1120
	mov ebp, 1216
	mov ebx, 1312
	mov r14d, 736
	mov r15d, 1216
	mov r13d, 1360
	call {vg_p384_mul2}
	mov esi, 1408
	mov ebp, 1312
	mov ebx, 1408
	mov r14d, 784
	mov r15d, 1312
	mov r13d, 1504
	call {vg_p384_mul2}
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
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
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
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
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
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
	mov r8, QWORD PTR [rdi+1360]
	mov r9, QWORD PTR [rdi+1368]
	mov r10, QWORD PTR [rdi+1376]
	mov r11, QWORD PTR [rdi+1384]
	mov r12, QWORD PTR [rdi+1392]
	mov r13, QWORD PTR [rdi+1400]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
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
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov esi, 832
	mov ebp, 1216
	mov ebx, 832
	mov r14d, 1168
	mov r15d, 1264
	mov r13d, 1360
	call {vg_p384_mul2}
	mov r8, QWORD PTR [rdi+1360]
	mov r9, QWORD PTR [rdi+1368]
	mov r10, QWORD PTR [rdi+1376]
	mov r11, QWORD PTR [rdi+1384]
	mov r12, QWORD PTR [rdi+1392]
	mov r13, QWORD PTR [rdi+1400]
	sub r8, QWORD PTR [rdi+1504]
	sbb r9, QWORD PTR [rdi+1512]
	sbb r10, QWORD PTR [rdi+1520]
	sbb r11, QWORD PTR [rdi+1528]
	sbb r12, QWORD PTR [rdi+1536]
	sbb r13, QWORD PTR [rdi+1544]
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
	mov rbx, QWORD PTR [rdi+2024]
	mov rax, rbx
	sub rax, 16
	cmovb rax, rbx
	mov rcx, rax
	sub rax, 16
	cmovb rax, rcx
	mov rcx, rax
	sub rax, 16
	cmovb rax, rcx
	test rax, rax
	jne 22f
	test rbx, rbx
	je 24f
	call {vg_p384_comb_one}
	mov r8, QWORD PTR [rdi+784]
	mov r9, QWORD PTR [rdi+792]
	mov r10, QWORD PTR [rdi+800]
	mov r11, QWORD PTR [rdi+808]
	mov r12, QWORD PTR [rdi+816]
	mov r13, QWORD PTR [rdi+824]
	xor r14d, r14d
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
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov QWORD PTR [rdi+1144], r11
	mov QWORD PTR [rdi+1152], r12
	mov QWORD PTR [rdi+1160], r13
	mov esi, 832
	mov ebp, 1072
	mov ebx, 1216
	mov r14d, 1120
	mov r15d, 1120
	mov r13d, 1168
	call {vg_p384_mul2}
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1216]
	sbb r9, QWORD PTR [rdi+1224]
	sbb r10, QWORD PTR [rdi+1232]
	sbb r11, QWORD PTR [rdi+1240]
	sbb r12, QWORD PTR [rdi+1248]
	sbb r13, QWORD PTR [rdi+1256]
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
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1216]
	adc r9, QWORD PTR [rdi+1224]
	adc r10, QWORD PTR [rdi+1232]
	adc r11, QWORD PTR [rdi+1240]
	adc r12, QWORD PTR [rdi+1248]
	adc r13, QWORD PTR [rdi+1256]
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
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov esi, 1120
	mov ebp, 1168
	mov ebx, 1360
	mov r14d, 736
	mov r15d, 1168
	mov r13d, 1504
	call {vg_p384_mul2}
	mov esi, 1264
	mov ebp, 1312
	mov ebx, 1024
	mov r14d, 1168
	mov r15d, 832
	mov r13d, 832
	call {vg_p384_mul2}
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1024]
	adc r9, QWORD PTR [rdi+1032]
	adc r10, QWORD PTR [rdi+1040]
	adc r11, QWORD PTR [rdi+1048]
	adc r12, QWORD PTR [rdi+1056]
	adc r13, QWORD PTR [rdi+1064]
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
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1024]
	adc r9, QWORD PTR [rdi+1032]
	adc r10, QWORD PTR [rdi+1040]
	adc r11, QWORD PTR [rdi+1048]
	adc r12, QWORD PTR [rdi+1056]
	adc r13, QWORD PTR [rdi+1064]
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
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov esi, 1360
	mov ebp, 1408
	mov ebx, 1408
	mov r14d, 1360
	mov r15d, 784
	mov r13d, 1312
	call {vg_p384_mul2}
	mov esi, 1264
	mov ebp, 0
	mov ebx, 1024
	mov r14d, 208
	mov r13d, 1120
	call {vg_p384_mul2}
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
	sub r8, QWORD PTR [rdi+1504]
	sbb r9, QWORD PTR [rdi+1512]
	sbb r10, QWORD PTR [rdi+1520]
	sbb r11, QWORD PTR [rdi+1528]
	sbb r12, QWORD PTR [rdi+1536]
	sbb r13, QWORD PTR [rdi+1544]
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
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1504]
	sbb r9, QWORD PTR [rdi+1512]
	sbb r10, QWORD PTR [rdi+1520]
	sbb r11, QWORD PTR [rdi+1528]
	sbb r12, QWORD PTR [rdi+1536]
	sbb r13, QWORD PTR [rdi+1544]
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
	mov r8, QWORD PTR [rdi+1504]
	mov r9, QWORD PTR [rdi+1512]
	mov r10, QWORD PTR [rdi+1520]
	mov r11, QWORD PTR [rdi+1528]
	mov r12, QWORD PTR [rdi+1536]
	mov r13, QWORD PTR [rdi+1544]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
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
	mov QWORD PTR [rdi+1504], r8
	mov QWORD PTR [rdi+1512], r9
	mov QWORD PTR [rdi+1520], r10
	mov QWORD PTR [rdi+1528], r11
	mov QWORD PTR [rdi+1536], r12
	mov QWORD PTR [rdi+1544], r13
	mov esi, 1264
	mov ebp, 1504
	mov ebx, 1024
	mov r14d, 208
	mov r15d, 208
	mov r13d, 1120
	call {vg_p384_mul2}
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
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
	mov rbx, QWORD PTR [rdi+2024]
	test rbx, rbx
24:
	jmp 23f
22:
	test rbx, rbx
23:
	jne 21b
	call {vg_p384_comb_one}
	mov esi, 832
	mov ebp, 1072
	mov ebx, 832
	mov r14d, 1408
	mov r15d, 1072
	mov r13d, 1408
	call {vg_p384_mul2}
	mov esi, 736
	mov ebp, 1408
	mov ebx, 736
	mov r14d, 784
	mov r15d, 832
	mov r13d, 784
	call {vg_p384_mul2}
	mov esi, 832
	mov ebp, 1408
	mov ebx, 832
	mov r14d, 208
	mov r15d, 208
	mov r13d, 1120
	call {vg_p384_mul2}
	mov rax, QWORD PTR [rdi+832]
	or rax, QWORD PTR [rdi+840]
	or rax, QWORD PTR [rdi+848]
	or rax, QWORD PTR [rdi+856]
	or rax, QWORD PTR [rdi+864]
	or rax, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+216]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+232]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+248]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	xor rcx, -1
	movabs rax, -4294967295
	and rax, rcx
	or rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+784], rax
	mov eax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+792], rax
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+800], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+808], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+816], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+824], rax
	mov rsi, QWORD PTR [rdi+2608]
	mov rbx, QWORD PTR [rdi+1456]
	mov rbp, QWORD PTR [rdi+1464]
	mov r12, QWORD PTR [rdi+1472]
	mov r13, QWORD PTR [rdi+1480]
	mov r14, QWORD PTR [rdi+1488]
	mov r15, QWORD PTR [rdi+1496]
	ret
	.p2align 6
