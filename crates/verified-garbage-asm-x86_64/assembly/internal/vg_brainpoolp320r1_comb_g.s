// The functions of `src/internal/vg_brainpoolp320r1_comb_g.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_comb_g:
	mov ebx, 0
	mov rax, rbx
	mov ecx, 8
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2181]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2179]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2177]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+2183]
	sub rdx, 1
	and rdx, 7
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 640
	mul rcx
	lea rdx, {VG_BRAINPOOLP320R1_COMB_TOP}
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
	mov ecx, 8
20:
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
	add rdx, 80
	sub rcx, 1
	jne 20b
	movdqu XMMWORD PTR [rdi+864], xmm0
	movdqu XMMWORD PTR [rdi+880], xmm1
	movdqu XMMWORD PTR [rdi+896], xmm2
	movdqu XMMWORD PTR [rdi+912], xmm3
	movdqu XMMWORD PTR [rdi+928], xmm4
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, 228537125615489497
	and rax, rcx
	or rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+904], rax
	movabs rax, -5733849700882443305
	and rax, rcx
	or rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+912], rax
	movabs rax, 463923920581161488
	and rax, rcx
	or rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+920], rax
	movabs rax, 2216764567927529370
	and rax, rcx
	or rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+928], rax
	movabs rax, 3216054880213119048
	and rax, rcx
	or rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+936], rax
	xor rcx, -1
	movabs rax, 228537125615489497
	and rax, rcx
	mov QWORD PTR [rdi+944], rax
	movabs rax, -5733849700882443305
	and rax, rcx
	mov QWORD PTR [rdi+952], rax
	movabs rax, 463923920581161488
	and rax, rcx
	mov QWORD PTR [rdi+960], rax
	movabs rax, 2216764567927529370
	and rax, rcx
	mov QWORD PTR [rdi+968], rax
	movabs rax, 3216054880213119048
	and rax, rcx
	mov QWORD PTR [rdi+976], rax
	mov r8, QWORD PTR [rdi+184]
	mov r9, QWORD PTR [rdi+192]
	mov r10, QWORD PTR [rdi+200]
	mov r11, QWORD PTR [rdi+208]
	mov r12, QWORD PTR [rdi+216]
	sub r8, QWORD PTR [rdi+904]
	sbb r9, QWORD PTR [rdi+912]
	sbb r10, QWORD PTR [rdi+920]
	sbb r11, QWORD PTR [rdi+928]
	sbb r12, QWORD PTR [rdi+936]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov rax, rbx
	mov ecx, 8
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+2183]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+904]
	mov rdx, QWORD PTR [rdi+1264]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+912]
	mov rdx, QWORD PTR [rdi+1272]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+920]
	mov rdx, QWORD PTR [rdi+1280]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+928]
	mov rdx, QWORD PTR [rdi+1288]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+936]
	mov rdx, QWORD PTR [rdi+1296]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+688], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+696], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [rdi+1216], rax
	mov ebx, 26
21:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1873]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1871]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1869]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1867]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1865]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+1875]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 2560
	mul rcx
	lea rdx, {VG_BRAINPOOLP320R1_COMB}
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
	mov ecx, 32
22:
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
	add rdx, 80
	sub rcx, 1
	jne 22b
	movdqu XMMWORD PTR [rdi+864], xmm0
	movdqu XMMWORD PTR [rdi+880], xmm1
	movdqu XMMWORD PTR [rdi+896], xmm2
	movdqu XMMWORD PTR [rdi+912], xmm3
	movdqu XMMWORD PTR [rdi+928], xmm4
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, 228537125615489497
	and rax, rcx
	or rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+904], rax
	movabs rax, -5733849700882443305
	and rax, rcx
	or rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+912], rax
	movabs rax, 463923920581161488
	and rax, rcx
	or rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+920], rax
	movabs rax, 2216764567927529370
	and rax, rcx
	or rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+928], rax
	movabs rax, 3216054880213119048
	and rax, rcx
	or rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+936], rax
	xor rcx, -1
	movabs rax, 228537125615489497
	and rax, rcx
	mov QWORD PTR [rdi+944], rax
	movabs rax, -5733849700882443305
	and rax, rcx
	mov QWORD PTR [rdi+952], rax
	movabs rax, 463923920581161488
	and rax, rcx
	mov QWORD PTR [rdi+960], rax
	movabs rax, 2216764567927529370
	and rax, rcx
	mov QWORD PTR [rdi+968], rax
	movabs rax, 3216054880213119048
	and rax, rcx
	mov QWORD PTR [rdi+976], rax
	mov r8, QWORD PTR [rdi+184]
	mov r9, QWORD PTR [rdi+192]
	mov r10, QWORD PTR [rdi+200]
	mov r11, QWORD PTR [rdi+208]
	mov r12, QWORD PTR [rdi+216]
	sub r8, QWORD PTR [rdi+904]
	sbb r9, QWORD PTR [rdi+912]
	sbb r10, QWORD PTR [rdi+920]
	sbb r11, QWORD PTR [rdi+928]
	sbb r12, QWORD PTR [rdi+936]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1875]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+904]
	mov rdx, QWORD PTR [rdi+1264]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+912]
	mov rdx, QWORD PTR [rdi+1272]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+920]
	mov rdx, QWORD PTR [rdi+1280]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+928]
	mov rdx, QWORD PTR [rdi+1288]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+936]
	mov rdx, QWORD PTR [rdi+1296]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+936], rax
	mov r8, 864
	mov r9, 704
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+984], r13
	mov QWORD PTR [rdi+992], r14
	mov QWORD PTR [rdi+1000], r8
	mov QWORD PTR [rdi+1008], r9
	mov QWORD PTR [rdi+1016], r10
	mov r8, 904
	mov r9, 1184
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1024], r13
	mov QWORD PTR [rdi+1032], r14
	mov QWORD PTR [rdi+1040], r8
	mov QWORD PTR [rdi+1048], r9
	mov QWORD PTR [rdi+1056], r10
	mov r8, QWORD PTR [rdi+984]
	mov r9, QWORD PTR [rdi+992]
	mov r10, QWORD PTR [rdi+1000]
	mov r11, QWORD PTR [rdi+1008]
	mov r12, QWORD PTR [rdi+1016]
	sub r8, QWORD PTR [rdi+624]
	sbb r9, QWORD PTR [rdi+632]
	sbb r10, QWORD PTR [rdi+640]
	sbb r11, QWORD PTR [rdi+648]
	sbb r12, QWORD PTR [rdi+656]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+984], r8
	mov QWORD PTR [rdi+992], r9
	mov QWORD PTR [rdi+1000], r10
	mov QWORD PTR [rdi+1008], r11
	mov QWORD PTR [rdi+1016], r12
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	sub r8, QWORD PTR [rdi+664]
	sbb r9, QWORD PTR [rdi+672]
	sbb r10, QWORD PTR [rdi+680]
	sbb r11, QWORD PTR [rdi+688]
	sbb r12, QWORD PTR [rdi+696]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1024], r8
	mov QWORD PTR [rdi+1032], r9
	mov QWORD PTR [rdi+1040], r10
	mov QWORD PTR [rdi+1048], r11
	mov QWORD PTR [rdi+1056], r12
	mov r8, 984
	mov r9, 984
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1064], r13
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r8
	mov QWORD PTR [rdi+1088], r9
	mov QWORD PTR [rdi+1096], r10
	mov r8, 984
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1104], r13
	mov QWORD PTR [rdi+1112], r14
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov r8, 624
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1144], r13
	mov QWORD PTR [rdi+1152], r14
	mov QWORD PTR [rdi+1160], r8
	mov QWORD PTR [rdi+1168], r9
	mov QWORD PTR [rdi+1176], r10
	mov r8, 704
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+824], r13
	mov QWORD PTR [rdi+832], r14
	mov QWORD PTR [rdi+840], r8
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov r8, 1184
	mov r9, 1104
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1264], r13
	mov QWORD PTR [rdi+1272], r14
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov r8, 1024
	mov r9, 1024
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov QWORD PTR [rdi+760], r8
	mov QWORD PTR [rdi+768], r9
	mov QWORD PTR [rdi+776], r10
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1104]
	sbb r9, QWORD PTR [rdi+1112]
	sbb r10, QWORD PTR [rdi+1120]
	sbb r11, QWORD PTR [rdi+1128]
	sbb r12, QWORD PTR [rdi+1136]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1144]
	sbb r9, QWORD PTR [rdi+1152]
	sbb r10, QWORD PTR [rdi+1160]
	sbb r11, QWORD PTR [rdi+1168]
	sbb r12, QWORD PTR [rdi+1176]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1144]
	sbb r9, QWORD PTR [rdi+1152]
	sbb r10, QWORD PTR [rdi+1160]
	sbb r11, QWORD PTR [rdi+1168]
	sbb r12, QWORD PTR [rdi+1176]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+1144]
	mov r9, QWORD PTR [rdi+1152]
	mov r10, QWORD PTR [rdi+1160]
	mov r11, QWORD PTR [rdi+1168]
	mov r12, QWORD PTR [rdi+1176]
	sub r8, QWORD PTR [rdi+744]
	sbb r9, QWORD PTR [rdi+752]
	sbb r10, QWORD PTR [rdi+760]
	sbb r11, QWORD PTR [rdi+768]
	sbb r12, QWORD PTR [rdi+776]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1144], r8
	mov QWORD PTR [rdi+1152], r9
	mov QWORD PTR [rdi+1160], r10
	mov QWORD PTR [rdi+1168], r11
	mov QWORD PTR [rdi+1176], r12
	mov r8, 1024
	mov r9, 1144
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1144], r13
	mov QWORD PTR [rdi+1152], r14
	mov QWORD PTR [rdi+1160], r8
	mov QWORD PTR [rdi+1168], r9
	mov QWORD PTR [rdi+1176], r10
	mov r8, 664
	mov r9, 1104
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1104], r13
	mov QWORD PTR [rdi+1112], r14
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov r8, QWORD PTR [rdi+1144]
	mov r9, QWORD PTR [rdi+1152]
	mov r10, QWORD PTR [rdi+1160]
	mov r11, QWORD PTR [rdi+1168]
	mov r12, QWORD PTR [rdi+1176]
	sub r8, QWORD PTR [rdi+1104]
	sbb r9, QWORD PTR [rdi+1112]
	sbb r10, QWORD PTR [rdi+1120]
	sbb r11, QWORD PTR [rdi+1128]
	sbb r12, QWORD PTR [rdi+1136]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+688], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+696], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1216], rax
	test rbx, rbx
	jne 21b
	mov r8, QWORD PTR [rdi+664]
	mov r9, QWORD PTR [rdi+672]
	mov r10, QWORD PTR [rdi+680]
	mov r11, QWORD PTR [rdi+688]
	mov r12, QWORD PTR [rdi+696]
	xor r13d, r13d
	add r8, QWORD PTR [rdi+664]
	adc r9, QWORD PTR [rdi+672]
	adc r10, QWORD PTR [rdi+680]
	adc r11, QWORD PTR [rdi+688]
	adc r12, QWORD PTR [rdi+696]
	adc r13, 0
	mov QWORD PTR [rdi+144], r8
	mov QWORD PTR [rdi+152], r9
	mov QWORD PTR [rdi+160], r10
	mov QWORD PTR [rdi+168], r11
	mov QWORD PTR [rdi+176], r12
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, 0
	cmovb r8, QWORD PTR [rdi+144]
	cmovb r9, QWORD PTR [rdi+152]
	cmovb r10, QWORD PTR [rdi+160]
	cmovb r11, QWORD PTR [rdi+168]
	cmovb r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+984], r8
	mov QWORD PTR [rdi+992], r9
	mov QWORD PTR [rdi+1000], r10
	mov QWORD PTR [rdi+1008], r11
	mov QWORD PTR [rdi+1016], r12
	mov r8, 984
	mov r9, 984
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1024], r13
	mov QWORD PTR [rdi+1032], r14
	mov QWORD PTR [rdi+1040], r8
	mov QWORD PTR [rdi+1048], r9
	mov QWORD PTR [rdi+1056], r10
	mov r8, 984
	mov r9, 1024
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1064], r13
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r8
	mov QWORD PTR [rdi+1088], r9
	mov QWORD PTR [rdi+1096], r10
	mov r8, 624
	mov r9, 1024
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1104], r13
	mov QWORD PTR [rdi+1112], r14
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov r8, 624
	mov r9, 624
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1144], r13
	mov QWORD PTR [rdi+1152], r14
	mov QWORD PTR [rdi+1160], r8
	mov QWORD PTR [rdi+1168], r9
	mov QWORD PTR [rdi+1176], r10
	mov r8, QWORD PTR [rdi+1144]
	mov r9, QWORD PTR [rdi+1152]
	mov r10, QWORD PTR [rdi+1160]
	mov r11, QWORD PTR [rdi+1168]
	mov r12, QWORD PTR [rdi+1176]
	xor r13d, r13d
	add r8, QWORD PTR [rdi+1144]
	adc r9, QWORD PTR [rdi+1152]
	adc r10, QWORD PTR [rdi+1160]
	adc r11, QWORD PTR [rdi+1168]
	adc r12, QWORD PTR [rdi+1176]
	adc r13, 0
	mov QWORD PTR [rdi+144], r8
	mov QWORD PTR [rdi+152], r9
	mov QWORD PTR [rdi+160], r10
	mov QWORD PTR [rdi+168], r11
	mov QWORD PTR [rdi+176], r12
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, 0
	cmovb r8, QWORD PTR [rdi+144]
	cmovb r9, QWORD PTR [rdi+152]
	cmovb r10, QWORD PTR [rdi+160]
	cmovb r11, QWORD PTR [rdi+168]
	cmovb r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	xor r13d, r13d
	add r8, QWORD PTR [rdi+1144]
	adc r9, QWORD PTR [rdi+1152]
	adc r10, QWORD PTR [rdi+1160]
	adc r11, QWORD PTR [rdi+1168]
	adc r12, QWORD PTR [rdi+1176]
	adc r13, 0
	mov QWORD PTR [rdi+144], r8
	mov QWORD PTR [rdi+152], r9
	mov QWORD PTR [rdi+160], r10
	mov QWORD PTR [rdi+168], r11
	mov QWORD PTR [rdi+176], r12
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, 0
	cmovb r8, QWORD PTR [rdi+144]
	cmovb r9, QWORD PTR [rdi+152]
	cmovb r10, QWORD PTR [rdi+160]
	cmovb r11, QWORD PTR [rdi+168]
	cmovb r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1144], r8
	mov QWORD PTR [rdi+1152], r9
	mov QWORD PTR [rdi+1160], r10
	mov QWORD PTR [rdi+1168], r11
	mov QWORD PTR [rdi+1176], r12
	mov r8, 704
	mov r9, 704
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+784], r13
	mov QWORD PTR [rdi+792], r14
	mov QWORD PTR [rdi+800], r8
	mov QWORD PTR [rdi+808], r9
	mov QWORD PTR [rdi+816], r10
	mov r8, 304
	mov r9, 784
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+784], r13
	mov QWORD PTR [rdi+792], r14
	mov QWORD PTR [rdi+800], r8
	mov QWORD PTR [rdi+808], r9
	mov QWORD PTR [rdi+816], r10
	mov r8, QWORD PTR [rdi+1144]
	mov r9, QWORD PTR [rdi+1152]
	mov r10, QWORD PTR [rdi+1160]
	mov r11, QWORD PTR [rdi+1168]
	mov r12, QWORD PTR [rdi+1176]
	xor r13d, r13d
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, 0
	mov QWORD PTR [rdi+144], r8
	mov QWORD PTR [rdi+152], r9
	mov QWORD PTR [rdi+160], r10
	mov QWORD PTR [rdi+168], r11
	mov QWORD PTR [rdi+176], r12
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, 0
	cmovb r8, QWORD PTR [rdi+144]
	cmovb r9, QWORD PTR [rdi+152]
	cmovb r10, QWORD PTR [rdi+160]
	cmovb r11, QWORD PTR [rdi+168]
	cmovb r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1144], r8
	mov QWORD PTR [rdi+1152], r9
	mov QWORD PTR [rdi+1160], r10
	mov QWORD PTR [rdi+1168], r11
	mov QWORD PTR [rdi+1176], r12
	mov r8, 1024
	mov r9, 704
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+824], r13
	mov QWORD PTR [rdi+832], r14
	mov QWORD PTR [rdi+840], r8
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov r8, 1064
	mov r9, 1184
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1264], r13
	mov QWORD PTR [rdi+1272], r14
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov r8, 1144
	mov r9, 1144
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov QWORD PTR [rdi+760], r8
	mov QWORD PTR [rdi+768], r9
	mov QWORD PTR [rdi+776], r10
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1104]
	sbb r9, QWORD PTR [rdi+1112]
	sbb r10, QWORD PTR [rdi+1120]
	sbb r11, QWORD PTR [rdi+1128]
	sbb r12, QWORD PTR [rdi+1136]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1104]
	sbb r9, QWORD PTR [rdi+1112]
	sbb r10, QWORD PTR [rdi+1120]
	sbb r11, QWORD PTR [rdi+1128]
	sbb r12, QWORD PTR [rdi+1136]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+1104]
	mov r9, QWORD PTR [rdi+1112]
	mov r10, QWORD PTR [rdi+1120]
	mov r11, QWORD PTR [rdi+1128]
	mov r12, QWORD PTR [rdi+1136]
	sub r8, QWORD PTR [rdi+744]
	sbb r9, QWORD PTR [rdi+752]
	sbb r10, QWORD PTR [rdi+760]
	sbb r11, QWORD PTR [rdi+768]
	sbb r12, QWORD PTR [rdi+776]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1104], r8
	mov QWORD PTR [rdi+1112], r9
	mov QWORD PTR [rdi+1120], r10
	mov QWORD PTR [rdi+1128], r11
	mov QWORD PTR [rdi+1136], r12
	mov r8, 1144
	mov r9, 1104
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1104], r13
	mov QWORD PTR [rdi+1112], r14
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov r8, 1064
	mov r9, 664
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1064], r13
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r8
	mov QWORD PTR [rdi+1088], r9
	mov QWORD PTR [rdi+1096], r10
	mov r8, QWORD PTR [rdi+1104]
	mov r9, QWORD PTR [rdi+1112]
	mov r10, QWORD PTR [rdi+1120]
	mov r11, QWORD PTR [rdi+1128]
	mov r12, QWORD PTR [rdi+1136]
	sub r8, QWORD PTR [rdi+1064]
	sbb r9, QWORD PTR [rdi+1072]
	sbb r10, QWORD PTR [rdi+1080]
	sbb r11, QWORD PTR [rdi+1088]
	sbb r12, QWORD PTR [rdi+1096]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+688], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+696], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1216], rax
	mov ebx, 0
	mov rax, rbx
	mov ecx, 8
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2180]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2178]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2176]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+2182]
	sub rdx, 1
	and rdx, 7
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 640
	mul rcx
	lea rdx, {VG_BRAINPOOLP320R1_COMB_TOP}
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
	mov ecx, 8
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
	add rdx, 80
	sub rcx, 1
	jne 23b
	movdqu XMMWORD PTR [rdi+864], xmm0
	movdqu XMMWORD PTR [rdi+880], xmm1
	movdqu XMMWORD PTR [rdi+896], xmm2
	movdqu XMMWORD PTR [rdi+912], xmm3
	movdqu XMMWORD PTR [rdi+928], xmm4
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, 228537125615489497
	and rax, rcx
	or rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+904], rax
	movabs rax, -5733849700882443305
	and rax, rcx
	or rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+912], rax
	movabs rax, 463923920581161488
	and rax, rcx
	or rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+920], rax
	movabs rax, 2216764567927529370
	and rax, rcx
	or rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+928], rax
	movabs rax, 3216054880213119048
	and rax, rcx
	or rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+936], rax
	xor rcx, -1
	movabs rax, 228537125615489497
	and rax, rcx
	mov QWORD PTR [rdi+944], rax
	movabs rax, -5733849700882443305
	and rax, rcx
	mov QWORD PTR [rdi+952], rax
	movabs rax, 463923920581161488
	and rax, rcx
	mov QWORD PTR [rdi+960], rax
	movabs rax, 2216764567927529370
	and rax, rcx
	mov QWORD PTR [rdi+968], rax
	movabs rax, 3216054880213119048
	and rax, rcx
	mov QWORD PTR [rdi+976], rax
	mov r8, QWORD PTR [rdi+184]
	mov r9, QWORD PTR [rdi+192]
	mov r10, QWORD PTR [rdi+200]
	mov r11, QWORD PTR [rdi+208]
	mov r12, QWORD PTR [rdi+216]
	sub r8, QWORD PTR [rdi+904]
	sbb r9, QWORD PTR [rdi+912]
	sbb r10, QWORD PTR [rdi+920]
	sbb r11, QWORD PTR [rdi+928]
	sbb r12, QWORD PTR [rdi+936]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov rax, rbx
	mov ecx, 8
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+2182]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+904]
	mov rdx, QWORD PTR [rdi+1264]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+912]
	mov rdx, QWORD PTR [rdi+1272]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+920]
	mov rdx, QWORD PTR [rdi+1280]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+928]
	mov rdx, QWORD PTR [rdi+1288]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+936]
	mov rdx, QWORD PTR [rdi+1296]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+936], rax
	mov r8, 864
	mov r9, 704
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+984], r13
	mov QWORD PTR [rdi+992], r14
	mov QWORD PTR [rdi+1000], r8
	mov QWORD PTR [rdi+1008], r9
	mov QWORD PTR [rdi+1016], r10
	mov r8, 904
	mov r9, 1184
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1024], r13
	mov QWORD PTR [rdi+1032], r14
	mov QWORD PTR [rdi+1040], r8
	mov QWORD PTR [rdi+1048], r9
	mov QWORD PTR [rdi+1056], r10
	mov r8, QWORD PTR [rdi+984]
	mov r9, QWORD PTR [rdi+992]
	mov r10, QWORD PTR [rdi+1000]
	mov r11, QWORD PTR [rdi+1008]
	mov r12, QWORD PTR [rdi+1016]
	sub r8, QWORD PTR [rdi+624]
	sbb r9, QWORD PTR [rdi+632]
	sbb r10, QWORD PTR [rdi+640]
	sbb r11, QWORD PTR [rdi+648]
	sbb r12, QWORD PTR [rdi+656]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+984], r8
	mov QWORD PTR [rdi+992], r9
	mov QWORD PTR [rdi+1000], r10
	mov QWORD PTR [rdi+1008], r11
	mov QWORD PTR [rdi+1016], r12
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	sub r8, QWORD PTR [rdi+664]
	sbb r9, QWORD PTR [rdi+672]
	sbb r10, QWORD PTR [rdi+680]
	sbb r11, QWORD PTR [rdi+688]
	sbb r12, QWORD PTR [rdi+696]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1024], r8
	mov QWORD PTR [rdi+1032], r9
	mov QWORD PTR [rdi+1040], r10
	mov QWORD PTR [rdi+1048], r11
	mov QWORD PTR [rdi+1056], r12
	mov r8, 984
	mov r9, 984
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1064], r13
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r8
	mov QWORD PTR [rdi+1088], r9
	mov QWORD PTR [rdi+1096], r10
	mov r8, 984
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1104], r13
	mov QWORD PTR [rdi+1112], r14
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov r8, 624
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1144], r13
	mov QWORD PTR [rdi+1152], r14
	mov QWORD PTR [rdi+1160], r8
	mov QWORD PTR [rdi+1168], r9
	mov QWORD PTR [rdi+1176], r10
	mov r8, 704
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+824], r13
	mov QWORD PTR [rdi+832], r14
	mov QWORD PTR [rdi+840], r8
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov r8, 1184
	mov r9, 1104
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1264], r13
	mov QWORD PTR [rdi+1272], r14
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov r8, 1024
	mov r9, 1024
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov QWORD PTR [rdi+760], r8
	mov QWORD PTR [rdi+768], r9
	mov QWORD PTR [rdi+776], r10
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1104]
	sbb r9, QWORD PTR [rdi+1112]
	sbb r10, QWORD PTR [rdi+1120]
	sbb r11, QWORD PTR [rdi+1128]
	sbb r12, QWORD PTR [rdi+1136]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1144]
	sbb r9, QWORD PTR [rdi+1152]
	sbb r10, QWORD PTR [rdi+1160]
	sbb r11, QWORD PTR [rdi+1168]
	sbb r12, QWORD PTR [rdi+1176]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1144]
	sbb r9, QWORD PTR [rdi+1152]
	sbb r10, QWORD PTR [rdi+1160]
	sbb r11, QWORD PTR [rdi+1168]
	sbb r12, QWORD PTR [rdi+1176]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+1144]
	mov r9, QWORD PTR [rdi+1152]
	mov r10, QWORD PTR [rdi+1160]
	mov r11, QWORD PTR [rdi+1168]
	mov r12, QWORD PTR [rdi+1176]
	sub r8, QWORD PTR [rdi+744]
	sbb r9, QWORD PTR [rdi+752]
	sbb r10, QWORD PTR [rdi+760]
	sbb r11, QWORD PTR [rdi+768]
	sbb r12, QWORD PTR [rdi+776]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1144], r8
	mov QWORD PTR [rdi+1152], r9
	mov QWORD PTR [rdi+1160], r10
	mov QWORD PTR [rdi+1168], r11
	mov QWORD PTR [rdi+1176], r12
	mov r8, 1024
	mov r9, 1144
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1144], r13
	mov QWORD PTR [rdi+1152], r14
	mov QWORD PTR [rdi+1160], r8
	mov QWORD PTR [rdi+1168], r9
	mov QWORD PTR [rdi+1176], r10
	mov r8, 664
	mov r9, 1104
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1104], r13
	mov QWORD PTR [rdi+1112], r14
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov r8, QWORD PTR [rdi+1144]
	mov r9, QWORD PTR [rdi+1152]
	mov r10, QWORD PTR [rdi+1160]
	mov r11, QWORD PTR [rdi+1168]
	mov r12, QWORD PTR [rdi+1176]
	sub r8, QWORD PTR [rdi+1104]
	sbb r9, QWORD PTR [rdi+1112]
	sbb r10, QWORD PTR [rdi+1120]
	sbb r11, QWORD PTR [rdi+1128]
	sbb r12, QWORD PTR [rdi+1136]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+688], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+696], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1216], rax
	mov ebx, 26
24:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1872]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1870]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1868]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1866]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1864]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+1874]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 2560
	mul rcx
	lea rdx, {VG_BRAINPOOLP320R1_COMB}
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
	mov ecx, 32
25:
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
	add rdx, 80
	sub rcx, 1
	jne 25b
	movdqu XMMWORD PTR [rdi+864], xmm0
	movdqu XMMWORD PTR [rdi+880], xmm1
	movdqu XMMWORD PTR [rdi+896], xmm2
	movdqu XMMWORD PTR [rdi+912], xmm3
	movdqu XMMWORD PTR [rdi+928], xmm4
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, 228537125615489497
	and rax, rcx
	or rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+904], rax
	movabs rax, -5733849700882443305
	and rax, rcx
	or rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+912], rax
	movabs rax, 463923920581161488
	and rax, rcx
	or rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+920], rax
	movabs rax, 2216764567927529370
	and rax, rcx
	or rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+928], rax
	movabs rax, 3216054880213119048
	and rax, rcx
	or rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+936], rax
	xor rcx, -1
	movabs rax, 228537125615489497
	and rax, rcx
	mov QWORD PTR [rdi+944], rax
	movabs rax, -5733849700882443305
	and rax, rcx
	mov QWORD PTR [rdi+952], rax
	movabs rax, 463923920581161488
	and rax, rcx
	mov QWORD PTR [rdi+960], rax
	movabs rax, 2216764567927529370
	and rax, rcx
	mov QWORD PTR [rdi+968], rax
	movabs rax, 3216054880213119048
	and rax, rcx
	mov QWORD PTR [rdi+976], rax
	mov r8, QWORD PTR [rdi+184]
	mov r9, QWORD PTR [rdi+192]
	mov r10, QWORD PTR [rdi+200]
	mov r11, QWORD PTR [rdi+208]
	mov r12, QWORD PTR [rdi+216]
	sub r8, QWORD PTR [rdi+904]
	sbb r9, QWORD PTR [rdi+912]
	sbb r10, QWORD PTR [rdi+920]
	sbb r11, QWORD PTR [rdi+928]
	sbb r12, QWORD PTR [rdi+936]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1874]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+904]
	mov rdx, QWORD PTR [rdi+1264]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+912]
	mov rdx, QWORD PTR [rdi+1272]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+920]
	mov rdx, QWORD PTR [rdi+1280]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+928]
	mov rdx, QWORD PTR [rdi+1288]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+936]
	mov rdx, QWORD PTR [rdi+1296]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+936], rax
	mov r8, 864
	mov r9, 704
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+984], r13
	mov QWORD PTR [rdi+992], r14
	mov QWORD PTR [rdi+1000], r8
	mov QWORD PTR [rdi+1008], r9
	mov QWORD PTR [rdi+1016], r10
	mov r8, 904
	mov r9, 1184
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1024], r13
	mov QWORD PTR [rdi+1032], r14
	mov QWORD PTR [rdi+1040], r8
	mov QWORD PTR [rdi+1048], r9
	mov QWORD PTR [rdi+1056], r10
	mov r8, QWORD PTR [rdi+984]
	mov r9, QWORD PTR [rdi+992]
	mov r10, QWORD PTR [rdi+1000]
	mov r11, QWORD PTR [rdi+1008]
	mov r12, QWORD PTR [rdi+1016]
	sub r8, QWORD PTR [rdi+624]
	sbb r9, QWORD PTR [rdi+632]
	sbb r10, QWORD PTR [rdi+640]
	sbb r11, QWORD PTR [rdi+648]
	sbb r12, QWORD PTR [rdi+656]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+984], r8
	mov QWORD PTR [rdi+992], r9
	mov QWORD PTR [rdi+1000], r10
	mov QWORD PTR [rdi+1008], r11
	mov QWORD PTR [rdi+1016], r12
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	sub r8, QWORD PTR [rdi+664]
	sbb r9, QWORD PTR [rdi+672]
	sbb r10, QWORD PTR [rdi+680]
	sbb r11, QWORD PTR [rdi+688]
	sbb r12, QWORD PTR [rdi+696]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1024], r8
	mov QWORD PTR [rdi+1032], r9
	mov QWORD PTR [rdi+1040], r10
	mov QWORD PTR [rdi+1048], r11
	mov QWORD PTR [rdi+1056], r12
	mov r8, 984
	mov r9, 984
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1064], r13
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r8
	mov QWORD PTR [rdi+1088], r9
	mov QWORD PTR [rdi+1096], r10
	mov r8, 984
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1104], r13
	mov QWORD PTR [rdi+1112], r14
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov r8, 624
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1144], r13
	mov QWORD PTR [rdi+1152], r14
	mov QWORD PTR [rdi+1160], r8
	mov QWORD PTR [rdi+1168], r9
	mov QWORD PTR [rdi+1176], r10
	mov r8, 704
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+824], r13
	mov QWORD PTR [rdi+832], r14
	mov QWORD PTR [rdi+840], r8
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov r8, 1184
	mov r9, 1104
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1264], r13
	mov QWORD PTR [rdi+1272], r14
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov r8, 1024
	mov r9, 1024
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov QWORD PTR [rdi+760], r8
	mov QWORD PTR [rdi+768], r9
	mov QWORD PTR [rdi+776], r10
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1104]
	sbb r9, QWORD PTR [rdi+1112]
	sbb r10, QWORD PTR [rdi+1120]
	sbb r11, QWORD PTR [rdi+1128]
	sbb r12, QWORD PTR [rdi+1136]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1144]
	sbb r9, QWORD PTR [rdi+1152]
	sbb r10, QWORD PTR [rdi+1160]
	sbb r11, QWORD PTR [rdi+1168]
	sbb r12, QWORD PTR [rdi+1176]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+744]
	mov r9, QWORD PTR [rdi+752]
	mov r10, QWORD PTR [rdi+760]
	mov r11, QWORD PTR [rdi+768]
	mov r12, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1144]
	sbb r9, QWORD PTR [rdi+1152]
	sbb r10, QWORD PTR [rdi+1160]
	sbb r11, QWORD PTR [rdi+1168]
	sbb r12, QWORD PTR [rdi+1176]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+744], r8
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], r11
	mov QWORD PTR [rdi+776], r12
	mov r8, QWORD PTR [rdi+1144]
	mov r9, QWORD PTR [rdi+1152]
	mov r10, QWORD PTR [rdi+1160]
	mov r11, QWORD PTR [rdi+1168]
	mov r12, QWORD PTR [rdi+1176]
	sub r8, QWORD PTR [rdi+744]
	sbb r9, QWORD PTR [rdi+752]
	sbb r10, QWORD PTR [rdi+760]
	sbb r11, QWORD PTR [rdi+768]
	sbb r12, QWORD PTR [rdi+776]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1144], r8
	mov QWORD PTR [rdi+1152], r9
	mov QWORD PTR [rdi+1160], r10
	mov QWORD PTR [rdi+1168], r11
	mov QWORD PTR [rdi+1176], r12
	mov r8, 1024
	mov r9, 1144
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1144], r13
	mov QWORD PTR [rdi+1152], r14
	mov QWORD PTR [rdi+1160], r8
	mov QWORD PTR [rdi+1168], r9
	mov QWORD PTR [rdi+1176], r10
	mov r8, 664
	mov r9, 1104
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1104], r13
	mov QWORD PTR [rdi+1112], r14
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov r8, QWORD PTR [rdi+1144]
	mov r9, QWORD PTR [rdi+1152]
	mov r10, QWORD PTR [rdi+1160]
	mov r11, QWORD PTR [rdi+1168]
	mov r12, QWORD PTR [rdi+1176]
	sub r8, QWORD PTR [rdi+1104]
	sbb r9, QWORD PTR [rdi+1112]
	sbb r10, QWORD PTR [rdi+1120]
	sbb r11, QWORD PTR [rdi+1128]
	sbb r12, QWORD PTR [rdi+1136]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+688], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+696], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1216], rax
	test rbx, rbx
	jne 24b
	mov r8, 624
	mov r9, 1184
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+624], r13
	mov QWORD PTR [rdi+632], r14
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov r8, 664
	mov r9, 704
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+664], r13
	mov QWORD PTR [rdi+672], r14
	mov QWORD PTR [rdi+680], r8
	mov QWORD PTR [rdi+688], r9
	mov QWORD PTR [rdi+696], r10
	mov r8, 704
	mov r9, 1184
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+704], r13
	mov QWORD PTR [rdi+712], r14
	mov QWORD PTR [rdi+720], r8
	mov QWORD PTR [rdi+728], r9
	mov QWORD PTR [rdi+736], r10
	mov rax, QWORD PTR [rdi+704]
	or rax, QWORD PTR [rdi+712]
	or rax, QWORD PTR [rdi+720]
	or rax, QWORD PTR [rdi+728]
	or rax, QWORD PTR [rdi+736]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+184]
	mov rdx, QWORD PTR [rdi+664]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi+192]
	mov rdx, QWORD PTR [rdi+672]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi+200]
	mov rdx, QWORD PTR [rdi+680]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+688]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+688], rax
	mov rax, QWORD PTR [rdi+216]
	mov rdx, QWORD PTR [rdi+696]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+696], rax
	xor rcx, -1
	movabs rax, 228537125615489497
	and rax, rcx
	or rax, QWORD PTR [rdi+664]
	mov QWORD PTR [rdi+664], rax
	movabs rax, -5733849700882443305
	and rax, rcx
	or rax, QWORD PTR [rdi+672]
	mov QWORD PTR [rdi+672], rax
	movabs rax, 463923920581161488
	and rax, rcx
	or rax, QWORD PTR [rdi+680]
	mov QWORD PTR [rdi+680], rax
	movabs rax, 2216764567927529370
	and rax, rcx
	or rax, QWORD PTR [rdi+688]
	mov QWORD PTR [rdi+688], rax
	movabs rax, 3216054880213119048
	and rax, rcx
	or rax, QWORD PTR [rdi+696]
	mov QWORD PTR [rdi+696], rax
	ret
	.p2align 6
