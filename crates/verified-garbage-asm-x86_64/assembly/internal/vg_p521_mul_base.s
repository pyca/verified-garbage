// The functions of `src/internal/vg_p521_mul_base.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_base:
	mov QWORD PTR [rdi+2152], rbx
	mov QWORD PTR [rdi+2168], r12
	mov QWORD PTR [rdi+2176], r13
	mov QWORD PTR [rdi+2184], r14
	mov QWORD PTR [rdi+2192], r15
	movabs rax, -6753107574710350341
	mov QWORD PTR [rdi+1288], rax
	movabs rax, -2151283406721131480
	mov QWORD PTR [rdi+1296], rax
	movabs rax, 4619003661374926103
	mov QWORD PTR [rdi+1304], rax
	movabs rax, -2937265881934711606
	mov QWORD PTR [rdi+1312], rax
	mov eax, 2
	mov QWORD PTR [rdi+1320], rax
	xor eax, eax
	mov QWORD PTR [rdi+1328], rax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov eax, 32512
	mov QWORD PTR [rdi+1352], rax
	xor eax, eax
	mov QWORD PTR [rdi+1360], rax
	mov r8, QWORD PTR [rdi+1288]
	add r8, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+1288], r8
	mov r8, QWORD PTR [rdi+1296]
	adc r8, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+1296], r8
	mov r8, QWORD PTR [rdi+1304]
	adc r8, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+1304], r8
	mov r8, QWORD PTR [rdi+1312]
	adc r8, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+1312], r8
	mov r8, QWORD PTR [rdi+1320]
	adc r8, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+1320], r8
	mov r8, QWORD PTR [rdi+1328]
	adc r8, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+1328], r8
	mov r8, QWORD PTR [rdi+1336]
	adc r8, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+1336], r8
	mov r8, QWORD PTR [rdi+1344]
	adc r8, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+1344], r8
	mov r8, QWORD PTR [rdi+1352]
	adc r8, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+1352], r8
	mov r8, QWORD PTR [rdi+1360]
	adc r8, 0
	mov QWORD PTR [rdi+1360], r8
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+1288]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+3304], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+3436], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+3568], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+3700], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+3305], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+3437], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+3569], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*2+3701], dl
	add rbx, 1
	cmp rbx, 66
	jne 20b
	movabs rax, -9217631144418712697
	mov QWORD PTR [rdi+2944], rax
	movabs rax, 8716614342792292383
	mov QWORD PTR [rdi+2952], rax
	movabs rax, -8963647668888889830
	mov QWORD PTR [rdi+2960], rax
	movabs rax, -4788688284897388321
	mov QWORD PTR [rdi+2968], rax
	movabs rax, -1104775416600182967
	mov QWORD PTR [rdi+2976], rax
	movabs rax, -442379411916359548
	mov QWORD PTR [rdi+2984], rax
	movabs rax, 8597773255975950730
	mov QWORD PTR [rdi+2992], rax
	movabs rax, 1137525115498218144
	mov QWORD PTR [rdi+3000], rax
	mov eax, 77
	mov QWORD PTR [rdi+3008], rax
	mov ebx, 87
	mov rax, rbx
	mov ecx, 6
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3308]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3307]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3306]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3305]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3304]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+3309]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	sub rax, 22
	cmovb rax, rbx
	mov rcx, rax
	sub rax, 22
	cmovb rax, rcx
	mov rcx, rax
	sub rax, 22
	cmovb rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, {VG_P521_HCOMB64}
	add rdx, rax
	movq xmm13, r8
	pshufd xmm13, xmm13, 0
	mov ecx, 1
	movq xmm12, rcx
	pshufd xmm12, xmm12, 0
	movdqa xmm11, xmm12
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	mov ecx, 32
21:
	movdqa xmm15, xmm11
	pcmpeqd xmm15, xmm13
	paddd xmm11, xmm12
	movdqu xmm14, XMMWORD PTR [rdx]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+16]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+32]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+48]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+64]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+80]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+96]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+112]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+128]
	pand xmm14, xmm15
	por xmm8, xmm14
	add rdx, 144
	sub rcx, 1
	jne 21b
	movdqu XMMWORD PTR [rdi+1504], xmm0
	movdqu XMMWORD PTR [rdi+1520], xmm1
	movdqu XMMWORD PTR [rdi+1536], xmm2
	movdqu XMMWORD PTR [rdi+1552], xmm3
	movdqu XMMWORD PTR [rdi+1568], xmm4
	movdqu XMMWORD PTR [rdi+1584], xmm5
	movdqu XMMWORD PTR [rdi+1600], xmm6
	movdqu XMMWORD PTR [rdi+1616], xmm7
	movdqu XMMWORD PTR [rdi+1632], xmm8
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, 36028797018963968
	and rax, rcx
	or rax, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+1576], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+1584], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+1592], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1600]
	mov QWORD PTR [rdi+1600], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1608]
	mov QWORD PTR [rdi+1608], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1616]
	mov QWORD PTR [rdi+1616], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1624]
	mov QWORD PTR [rdi+1624], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1632]
	mov QWORD PTR [rdi+1632], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1640]
	mov QWORD PTR [rdi+1640], rax
	xor rcx, -1
	movabs rax, 36028797018963968
	and rax, rcx
	mov QWORD PTR [rdi+1648], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1656], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1664], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1672], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1680], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1688], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1696], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1704], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1712], rax
	mov eax, 280
	mov ecx, 1576
	mov edx, 2224
	call {vg_p521_sub_mod_p}
	mov rax, rbx
	mov ecx, 6
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+3309]
	sub rax, 1
	mov rcx, rax
	mov r9d, 1576
	mov esi, 1576
	mov r8d, 2224
	call {vg_p521_select}
	mov esi, 1072
	mov edx, 1504
	call {vg_p521_copy}
	mov esi, 1144
	mov edx, 1576
	call {vg_p521_copy}
	mov esi, 1216
	mov edx, 1648
	call {vg_p521_copy}
	mov esi, 2080
	mov edx, 1648
	call {vg_p521_copy}
22:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 6
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3308]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3307]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3306]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3305]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3304]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+3309]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	sub rax, 22
	cmovb rax, rbx
	mov rcx, rax
	sub rax, 22
	cmovb rax, rcx
	mov rcx, rax
	sub rax, 22
	cmovb rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, {VG_P521_HCOMB64}
	add rdx, rax
	movq xmm13, r8
	pshufd xmm13, xmm13, 0
	mov ecx, 1
	movq xmm12, rcx
	pshufd xmm12, xmm12, 0
	movdqa xmm11, xmm12
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	mov ecx, 32
23:
	movdqa xmm15, xmm11
	pcmpeqd xmm15, xmm13
	paddd xmm11, xmm12
	movdqu xmm14, XMMWORD PTR [rdx]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+16]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+32]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+48]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+64]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+80]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+96]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+112]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+128]
	pand xmm14, xmm15
	por xmm8, xmm14
	add rdx, 144
	sub rcx, 1
	jne 23b
	movdqu XMMWORD PTR [rdi+1504], xmm0
	movdqu XMMWORD PTR [rdi+1520], xmm1
	movdqu XMMWORD PTR [rdi+1536], xmm2
	movdqu XMMWORD PTR [rdi+1552], xmm3
	movdqu XMMWORD PTR [rdi+1568], xmm4
	movdqu XMMWORD PTR [rdi+1584], xmm5
	movdqu XMMWORD PTR [rdi+1600], xmm6
	movdqu XMMWORD PTR [rdi+1616], xmm7
	movdqu XMMWORD PTR [rdi+1632], xmm8
	mov eax, 280
	mov ecx, 1576
	mov edx, 2224
	call {vg_p521_sub_mod_p}
	mov rax, rbx
	mov ecx, 6
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+3309]
	sub rax, 1
	mov rcx, rax
	mov r9d, 1576
	mov esi, 1576
	mov r8d, 2224
	call {vg_p521_select}
	mov esi, 1720
	mov edx, 1504
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov esi, 1792
	mov edx, 1576
	mov ecx, 2080
	call {vg_p521_mul_mod_p}
	mov eax, 1720
	mov ecx, 1072
	mov edx, 1720
	call {vg_p521_sub_mod_p}
	mov eax, 1792
	mov ecx, 1144
	mov edx, 1792
	call {vg_p521_sub_mod_p}
	mov esi, 1864
	mov edx, 1720
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov esi, 1936
	mov edx, 1720
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	mov esi, 2008
	mov edx, 1072
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	mov esi, 2080
	mov edx, 2080
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov esi, 1072
	mov edx, 1792
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov eax, 1072
	mov ecx, 1936
	mov edx, 1072
	call {vg_p521_sub_mod_p}
	mov eax, 1072
	mov ecx, 2008
	mov edx, 1072
	call {vg_p521_sub_mod_p}
	mov eax, 1072
	mov ecx, 2008
	mov edx, 1072
	call {vg_p521_sub_mod_p}
	mov eax, 2008
	mov ecx, 1072
	mov edx, 2008
	call {vg_p521_sub_mod_p}
	mov esi, 2008
	mov edx, 1792
	mov ecx, 2008
	call {vg_p521_mul_mod_p}
	mov esi, 1936
	mov edx, 1144
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov eax, 2008
	mov ecx, 1936
	mov edx, 1144
	call {vg_p521_sub_mod_p}
	mov rax, rbx
	sub rax, 22
	cmovb rax, rbx
	mov rcx, rax
	sub rax, 22
	cmovb rax, rcx
	mov rcx, rax
	sub rax, 22
	cmovb rax, rcx
	test rax, rax
	jne 24f
	test rbx, rbx
	je 26f
	mov eax, 1144
	mov ecx, 1720
	call {vg_p521_double_mod_p}
	mov esi, 1792
	mov edx, 1720
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov esi, 1864
	mov edx, 1720
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov esi, 1936
	mov edx, 1072
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov eax, 1072
	mov ecx, 1216
	mov edx, 2008
	call {vg_p521_sub_mod_p}
	mov eax, 1072
	mov ecx, 1216
	mov edx, 1072
	call {vg_p521_add_mod_p}
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1072
	call {vg_p521_mul_mod_p}
	mov eax, 2008
	mov ecx, 1072
	call {vg_p521_double_mod_p}
	mov eax, 1072
	mov ecx, 2008
	mov edx, 2008
	call {vg_p521_add_mod_p}
	mov esi, 1216
	mov edx, 1792
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov esi, 2080
	mov edx, 1864
	mov ecx, 2080
	call {vg_p521_mul_mod_p}
	mov esi, 1072
	mov edx, 2008
	mov ecx, 2008
	call {vg_p521_mul_mod_p}
	mov eax, 1072
	mov ecx, 1936
	mov edx, 1072
	call {vg_p521_sub_mod_p}
	mov eax, 1072
	mov ecx, 1936
	mov edx, 1072
	call {vg_p521_sub_mod_p}
	mov eax, 1936
	mov ecx, 1072
	mov edx, 1936
	call {vg_p521_sub_mod_p}
	mov esi, 1936
	mov edx, 2008
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov esi, 1864
	mov edx, 1864
	mov ecx, 1144
	call {vg_p521_mul_mod_p}
	mov eax, 1936
	mov ecx, 1864
	mov edx, 1144
	call {vg_p521_sub_mod_p}
	test rbx, rbx
26:
	jmp 25f
24:
	test rbx, rbx
25:
	jne 22b
	mov esi, 1072
	mov edx, 1072
	mov ecx, 2080
	call {vg_p521_mul_mod_p}
	mov esi, 1144
	mov edx, 1144
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2080
	call {vg_p521_mul_mod_p}
	mov rax, QWORD PTR [rdi+1216]
	or rax, QWORD PTR [rdi+1224]
	or rax, QWORD PTR [rdi+1232]
	or rax, QWORD PTR [rdi+1240]
	or rax, QWORD PTR [rdi+1248]
	or rax, QWORD PTR [rdi+1256]
	or rax, QWORD PTR [rdi+1264]
	or rax, QWORD PTR [rdi+1272]
	or rax, QWORD PTR [rdi+1280]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov r9d, 1144
	mov esi, 280
	mov r8d, 1144
	call {vg_p521_select}
	xor rcx, -1
	movabs rax, 36028797018963968
	and rax, rcx
	or rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+1144], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+1152], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+1160], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1168]
	mov QWORD PTR [rdi+1168], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1176]
	mov QWORD PTR [rdi+1176], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1184]
	mov QWORD PTR [rdi+1184], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1192]
	mov QWORD PTR [rdi+1192], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1200]
	mov QWORD PTR [rdi+1200], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1208]
	mov QWORD PTR [rdi+1208], rax
	mov rax, -986863
	mov QWORD PTR [rdi+1288], rax
	mov rax, -1
	mov QWORD PTR [rdi+1296], rax
	mov QWORD PTR [rdi+1304], rax
	mov QWORD PTR [rdi+1312], rax
	mov QWORD PTR [rdi+1320], rax
	mov QWORD PTR [rdi+1328], rax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov QWORD PTR [rdi+1352], rax
	xor eax, eax
	mov QWORD PTR [rdi+1360], rax
	mov r8, QWORD PTR [rdi+1288]
	add r8, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+1288], r8
	mov r8, QWORD PTR [rdi+1296]
	adc r8, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+1296], r8
	mov r8, QWORD PTR [rdi+1304]
	adc r8, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+1304], r8
	mov r8, QWORD PTR [rdi+1312]
	adc r8, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+1312], r8
	mov r8, QWORD PTR [rdi+1320]
	adc r8, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+1320], r8
	mov r8, QWORD PTR [rdi+1328]
	adc r8, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+1328], r8
	mov r8, QWORD PTR [rdi+1336]
	adc r8, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+1336], r8
	mov r8, QWORD PTR [rdi+1344]
	adc r8, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+1344], r8
	mov r8, QWORD PTR [rdi+1352]
	adc r8, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+1352], r8
	mov r8, QWORD PTR [rdi+1360]
	adc r8, 0
	mov QWORD PTR [rdi+1360], r8
	mov rax, QWORD PTR [rdi+1288]
	or rax, QWORD PTR [rdi+1296]
	or rax, QWORD PTR [rdi+1304]
	or rax, QWORD PTR [rdi+1312]
	or rax, QWORD PTR [rdi+1320]
	or rax, QWORD PTR [rdi+1328]
	or rax, QWORD PTR [rdi+1336]
	or rax, QWORD PTR [rdi+1344]
	or rax, QWORD PTR [rdi+1352]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	movabs rax, 3256197892263563895
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 2983398213366518478
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 5856449697344708357
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 7116257013430155700
	mov QWORD PTR [rdi+1528], rax
	movabs rax, -9080181898094093278
	mov QWORD PTR [rdi+1536], rax
	movabs rax, 4251253942671192657
	mov QWORD PTR [rdi+1544], rax
	movabs rax, -1239193428849330182
	mov QWORD PTR [rdi+1552], rax
	movabs rax, -3118133979290761796
	mov QWORD PTR [rdi+1560], rax
	mov eax, 90
	mov QWORD PTR [rdi+1568], rax
	movabs rax, 8142155591136963352
	mov QWORD PTR [rdi+1576], rax
	movabs rax, -6949347976745729438
	mov QWORD PTR [rdi+1584], rax
	movabs rax, -7425586942586579428
	mov QWORD PTR [rdi+1592], rax
	movabs rax, 2237142853824885735
	mov QWORD PTR [rdi+1600], rax
	movabs rax, 1132842821235667456
	mov QWORD PTR [rdi+1608], rax
	movabs rax, 7784441318163199670
	mov QWORD PTR [rdi+1616], rax
	movabs rax, -8430366335716974029
	mov QWORD PTR [rdi+1624], rax
	movabs rax, 3060480804341132445
	mov QWORD PTR [rdi+1632], rax
	mov eax, 330
	mov QWORD PTR [rdi+1640], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+1648], rax
	xor eax, eax
	mov QWORD PTR [rdi+1656], rax
	mov QWORD PTR [rdi+1664], rax
	mov QWORD PTR [rdi+1672], rax
	mov QWORD PTR [rdi+1680], rax
	mov QWORD PTR [rdi+1688], rax
	mov QWORD PTR [rdi+1696], rax
	mov QWORD PTR [rdi+1704], rax
	mov QWORD PTR [rdi+1712], rax
	mov r9d, 1072
	mov esi, 1504
	mov r8d, 1072
	call {vg_p521_select}
	mov r9d, 1144
	mov esi, 1576
	mov r8d, 1144
	call {vg_p521_select}
	mov r9d, 1216
	mov esi, 1648
	mov r8d, 1216
	call {vg_p521_select}
	movabs rax, 4940528924289837798
	mov QWORD PTR [rdi+1288], rax
	movabs rax, -4302566813442262959
	mov QWORD PTR [rdi+1296], rax
	movabs rax, -9208736750959699409
	mov QWORD PTR [rdi+1304], rax
	movabs rax, -5874531763869423212
	mov QWORD PTR [rdi+1312], rax
	mov eax, 5
	mov QWORD PTR [rdi+1320], rax
	xor eax, eax
	mov QWORD PTR [rdi+1328], rax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov rax, -512
	mov QWORD PTR [rdi+1352], rax
	xor eax, eax
	mov QWORD PTR [rdi+1360], rax
	mov r8, QWORD PTR [rdi+1288]
	add r8, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+1288], r8
	mov r8, QWORD PTR [rdi+1296]
	adc r8, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+1296], r8
	mov r8, QWORD PTR [rdi+1304]
	adc r8, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+1304], r8
	mov r8, QWORD PTR [rdi+1312]
	adc r8, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+1312], r8
	mov r8, QWORD PTR [rdi+1320]
	adc r8, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+1320], r8
	mov r8, QWORD PTR [rdi+1328]
	adc r8, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+1328], r8
	mov r8, QWORD PTR [rdi+1336]
	adc r8, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+1336], r8
	mov r8, QWORD PTR [rdi+1344]
	adc r8, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+1344], r8
	mov r8, QWORD PTR [rdi+1352]
	adc r8, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+1352], r8
	mov r8, QWORD PTR [rdi+1360]
	adc r8, 0
	mov QWORD PTR [rdi+1360], r8
	mov rax, QWORD PTR [rdi+1288]
	or rax, QWORD PTR [rdi+1296]
	or rax, QWORD PTR [rdi+1304]
	or rax, QWORD PTR [rdi+1312]
	or rax, QWORD PTR [rdi+1320]
	or rax, QWORD PTR [rdi+1328]
	or rax, QWORD PTR [rdi+1336]
	or rax, QWORD PTR [rdi+1344]
	or rax, QWORD PTR [rdi+1352]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	movabs rax, 3256197892263563895
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 2983398213366518478
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 5856449697344708357
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 7116257013430155700
	mov QWORD PTR [rdi+1528], rax
	movabs rax, -9080181898094093278
	mov QWORD PTR [rdi+1536], rax
	movabs rax, 4251253942671192657
	mov QWORD PTR [rdi+1544], rax
	movabs rax, -1239193428849330182
	mov QWORD PTR [rdi+1552], rax
	movabs rax, -3118133979290761796
	mov QWORD PTR [rdi+1560], rax
	mov eax, 90
	mov QWORD PTR [rdi+1568], rax
	movabs rax, -8142155591136963353
	mov QWORD PTR [rdi+1576], rax
	movabs rax, 6949347976745729437
	mov QWORD PTR [rdi+1584], rax
	movabs rax, 7425586942586579427
	mov QWORD PTR [rdi+1592], rax
	movabs rax, -2237142853824885736
	mov QWORD PTR [rdi+1600], rax
	movabs rax, -1132842821235667457
	mov QWORD PTR [rdi+1608], rax
	movabs rax, -7784441318163199671
	mov QWORD PTR [rdi+1616], rax
	movabs rax, 8430366335716974028
	mov QWORD PTR [rdi+1624], rax
	movabs rax, -3060480804341132446
	mov QWORD PTR [rdi+1632], rax
	mov eax, 181
	mov QWORD PTR [rdi+1640], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+1648], rax
	xor eax, eax
	mov QWORD PTR [rdi+1656], rax
	mov QWORD PTR [rdi+1664], rax
	mov QWORD PTR [rdi+1672], rax
	mov QWORD PTR [rdi+1680], rax
	mov QWORD PTR [rdi+1688], rax
	mov QWORD PTR [rdi+1696], rax
	mov QWORD PTR [rdi+1704], rax
	mov QWORD PTR [rdi+1712], rax
	mov r9d, 1072
	mov esi, 1504
	mov r8d, 1072
	call {vg_p521_select}
	mov r9d, 1144
	mov esi, 1576
	mov r8d, 1144
	call {vg_p521_select}
	mov r9d, 1216
	mov esi, 1648
	mov r8d, 1216
	call {vg_p521_select}
	mov rbx, QWORD PTR [rdi+2152]
	mov r12, QWORD PTR [rdi+2168]
	mov r13, QWORD PTR [rdi+2176]
	mov r14, QWORD PTR [rdi+2184]
	mov r15, QWORD PTR [rdi+2192]
	ret
	.p2align 6
