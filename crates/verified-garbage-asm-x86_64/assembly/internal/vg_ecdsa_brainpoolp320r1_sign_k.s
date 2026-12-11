// The functions of `src/internal/vg_ecdsa_brainpoolp320r1_sign_k.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp320r1_sign_k:
	call {vg_brainpoolp320r1_setup}
	movabs rax, 4375059375259989623
	mov QWORD PTR [rdi+2904], rax
	movabs rax, 7591917353722237835
	mov QWORD PTR [rdi+2912], rax
	movabs rax, 231961962978244270
	mov QWORD PTR [rdi+2920], rax
	movabs rax, 1108382283963764685
	mov QWORD PTR [rdi+2928], rax
	movabs rax, -7615344596748216284
	mov QWORD PTR [rdi+2936], rax
	mov eax, 1
	mov QWORD PTR [rdi+2944], rax
	mov r8, QWORD PTR [rdi+2904]
	add r8, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+2904], r8
	mov r8, QWORD PTR [rdi+2912]
	adc r8, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+2912], r8
	mov r8, QWORD PTR [rdi+2920]
	adc r8, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+2920], r8
	mov r8, QWORD PTR [rdi+2928]
	adc r8, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+2928], r8
	mov r8, QWORD PTR [rdi+2936]
	adc r8, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+2936], r8
	mov r8, QWORD PTR [rdi+2944]
	adc r8, 0
	mov QWORD PTR [rdi+2944], r8
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+2904]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1864], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1865], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1866], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1867], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1868], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1869], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1870], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1871], dl
	add rbx, 1
	cmp rbx, 48
	jne 20b
	movabs rax, -3950121997761914086
	mov QWORD PTR [rdi+1664], rax
	movabs rax, 1493712789129427717
	mov QWORD PTR [rdi+1672], rax
	movabs rax, 1753837433849220857
	mov QWORD PTR [rdi+1680], rax
	movabs rax, -7963880977030381299
	mov QWORD PTR [rdi+1688], rax
	movabs rax, -7838884818576714904
	mov QWORD PTR [rdi+1696], rax
	mov ebx, 22
	mov rax, rbx
	mov ecx, 14
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1875]
	add rax, rdx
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
	movzx edx, BYTE PTR [rdi+rcx*1+1877]
	sub rdx, 1
	and rdx, 63
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 5120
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
	mov ecx, 64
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
	add rdx, 80
	sub rcx, 1
	jne 21b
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
	mov ecx, 14
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1877]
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
22:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 14
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1875]
	add rax, rdx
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
	movzx edx, BYTE PTR [rdi+rcx*1+1877]
	sub rdx, 1
	and rdx, 63
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 5120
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
	mov ecx, 64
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
	mov ecx, 14
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1877]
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
	movabs rax, 7053452331654788352
	mov QWORD PTR [rdi+1264], rax
	movabs rax, -6986561034376603457
	mov QWORD PTR [rdi+1272], rax
	movabs rax, 6189360142709985548
	mov QWORD PTR [rdi+1280], rax
	movabs rax, -1011369721526533541
	mov QWORD PTR [rdi+1288], rax
	movabs rax, 1362199378405645001
	mov QWORD PTR [rdi+1296], rax
	call {vg_brainpoolp320r1_add_complete}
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
	test rbx, rbx
	jne 22b
	mov rax, QWORD PTR [rdi+624]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+632]
	mov QWORD PTR [rdi+872], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+672]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+680]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+688]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+696]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+704]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+712]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+720]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+728]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+976], rax
	movabs rax, 7053452331654788352
	mov QWORD PTR [rdi+1264], rax
	movabs rax, -6986561034376603457
	mov QWORD PTR [rdi+1272], rax
	movabs rax, 6189360142709985548
	mov QWORD PTR [rdi+1280], rax
	movabs rax, -1011369721526533541
	mov QWORD PTR [rdi+1288], rax
	movabs rax, 1362199378405645001
	mov QWORD PTR [rdi+1296], rax
	call {vg_brainpoolp320r1_add_complete}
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
	mov ebx, 23
24:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 14
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1874]
	add rax, rdx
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
	movzx edx, BYTE PTR [rdi+rcx*1+1876]
	sub rdx, 1
	and rdx, 63
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 5120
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
	mov ecx, 64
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
	mov ecx, 14
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1876]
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
	movabs rax, 7053452331654788352
	mov QWORD PTR [rdi+1264], rax
	movabs rax, -6986561034376603457
	mov QWORD PTR [rdi+1272], rax
	movabs rax, 6189360142709985548
	mov QWORD PTR [rdi+1280], rax
	movabs rax, -1011369721526533541
	mov QWORD PTR [rdi+1288], rax
	movabs rax, 1362199378405645001
	mov QWORD PTR [rdi+1296], rax
	call {vg_brainpoolp320r1_add_complete}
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
	test rbx, rbx
	jne 24b
	call {vg_brainpoolp320r1_inv_mod_p}
	call {vg_brainpoolp320r1_affine_x}
	mov r8, QWORD PTR [rdi+1464]
	mov r9, QWORD PTR [rdi+1472]
	mov r10, QWORD PTR [rdi+1480]
	mov r11, QWORD PTR [rdi+1488]
	mov r12, QWORD PTR [rdi+1496]
	xor r13d, r13d
	add r8, QWORD PTR [rdi+184]
	adc r9, QWORD PTR [rdi+192]
	adc r10, QWORD PTR [rdi+200]
	adc r11, QWORD PTR [rdi+208]
	adc r12, QWORD PTR [rdi+216]
	adc r13, 0
	mov QWORD PTR [rdi+144], r8
	mov QWORD PTR [rdi+152], r9
	mov QWORD PTR [rdi+160], r10
	mov QWORD PTR [rdi+168], r11
	mov QWORD PTR [rdi+176], r12
	sub r8, QWORD PTR [rdi+104]
	sbb r9, QWORD PTR [rdi+112]
	sbb r10, QWORD PTR [rdi+120]
	sbb r11, QWORD PTR [rdi+128]
	sbb r12, QWORD PTR [rdi+136]
	sbb r13, 0
	cmovb r8, QWORD PTR [rdi+144]
	cmovb r9, QWORD PTR [rdi+152]
	cmovb r10, QWORD PTR [rdi+160]
	cmovb r11, QWORD PTR [rdi+168]
	cmovb r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1504], r8
	mov QWORD PTR [rdi+1512], r9
	mov QWORD PTR [rdi+1520], r10
	mov QWORD PTR [rdi+1528], r11
	mov QWORD PTR [rdi+1536], r12
	mov r8, 1304
	mov r9, 464
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1544], r13
	mov QWORD PTR [rdi+1552], r14
	mov QWORD PTR [rdi+1560], r8
	mov QWORD PTR [rdi+1568], r9
	mov QWORD PTR [rdi+1576], r10
	mov rdx, QWORD PTR [rdi+1344]
	sub rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1352]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1360]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1368]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1376]
	sbb rdx, QWORD PTR [rdi+136]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1344]
	or rdx, QWORD PTR [rdi+1352]
	or rdx, QWORD PTR [rdi+1360]
	or rdx, QWORD PTR [rdi+1368]
	or rdx, QWORD PTR [rdi+1376]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rdx, QWORD PTR [rdi+1304]
	sub rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1312]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1320]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1328]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1336]
	sbb rdx, QWORD PTR [rdi+136]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1304]
	or rdx, QWORD PTR [rdi+1312]
	or rdx, QWORD PTR [rdi+1320]
	or rdx, QWORD PTR [rdi+1328]
	or rdx, QWORD PTR [rdi+1336]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rdx, QWORD PTR [rdi+1504]
	or rdx, QWORD PTR [rdi+1512]
	or rdx, QWORD PTR [rdi+1520]
	or rdx, QWORD PTR [rdi+1528]
	or rdx, QWORD PTR [rdi+1536]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	call {vg_brainpoolp320r1_inv_mod_n}
	mov r8, 1504
	mov r9, 464
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1584], r13
	mov QWORD PTR [rdi+1592], r14
	mov QWORD PTR [rdi+1600], r8
	mov QWORD PTR [rdi+1608], r9
	mov QWORD PTR [rdi+1616], r10
	mov r8, 1344
	mov r9, 464
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1624], r13
	mov QWORD PTR [rdi+1632], r14
	mov QWORD PTR [rdi+1640], r8
	mov QWORD PTR [rdi+1648], r9
	mov QWORD PTR [rdi+1656], r10
	mov r8, 1384
	mov r9, 464
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1664], r13
	mov QWORD PTR [rdi+1672], r14
	mov QWORD PTR [rdi+1680], r8
	mov QWORD PTR [rdi+1688], r9
	mov QWORD PTR [rdi+1696], r10
	mov r8, 1584
	mov r9, 1624
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r8
	mov QWORD PTR [rdi+1728], r9
	mov QWORD PTR [rdi+1736], r10
	mov r8, QWORD PTR [rdi+1704]
	mov r9, QWORD PTR [rdi+1712]
	mov r10, QWORD PTR [rdi+1720]
	mov r11, QWORD PTR [rdi+1728]
	mov r12, QWORD PTR [rdi+1736]
	xor r13d, r13d
	add r8, QWORD PTR [rdi+1664]
	adc r9, QWORD PTR [rdi+1672]
	adc r10, QWORD PTR [rdi+1680]
	adc r11, QWORD PTR [rdi+1688]
	adc r12, QWORD PTR [rdi+1696]
	adc r13, 0
	mov QWORD PTR [rdi+144], r8
	mov QWORD PTR [rdi+152], r9
	mov QWORD PTR [rdi+160], r10
	mov QWORD PTR [rdi+168], r11
	mov QWORD PTR [rdi+176], r12
	sub r8, QWORD PTR [rdi+104]
	sbb r9, QWORD PTR [rdi+112]
	sbb r10, QWORD PTR [rdi+120]
	sbb r11, QWORD PTR [rdi+128]
	sbb r12, QWORD PTR [rdi+136]
	sbb r13, 0
	cmovb r8, QWORD PTR [rdi+144]
	cmovb r9, QWORD PTR [rdi+152]
	cmovb r10, QWORD PTR [rdi+160]
	cmovb r11, QWORD PTR [rdi+168]
	cmovb r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1704], r8
	mov QWORD PTR [rdi+1712], r9
	mov QWORD PTR [rdi+1720], r10
	mov QWORD PTR [rdi+1728], r11
	mov QWORD PTR [rdi+1736], r12
	mov r8, 1224
	mov r9, 1704
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1744], r13
	mov QWORD PTR [rdi+1752], r14
	mov QWORD PTR [rdi+1760], r8
	mov QWORD PTR [rdi+1768], r9
	mov QWORD PTR [rdi+1776], r10
	mov r8, 1744
	mov r9, 224
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1784], r13
	mov QWORD PTR [rdi+1792], r14
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov rdx, QWORD PTR [rdi+1784]
	or rdx, QWORD PTR [rdi+1792]
	or rdx, QWORD PTR [rdi+1800]
	or rdx, QWORD PTR [rdi+1808]
	or rdx, QWORD PTR [rdi+1816]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rcx, QWORD PTR [rdi+1824]
	mov rax, QWORD PTR [rdi+1504]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1512]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1520]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1528]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1536]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+72], rax
	mov rax, QWORD PTR [rdi+1792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+64], rax
	mov rax, QWORD PTR [rdi+1800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [rdi+1808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+48], rax
	mov rax, QWORD PTR [rdi+1816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.p2align 6
