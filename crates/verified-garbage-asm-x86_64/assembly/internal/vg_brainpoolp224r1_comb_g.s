// The functions of `src/internal/vg_brainpoolp224r1_comb_g.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_comb_g:
	mov eax, 1
	movq xmm8, rax
20:
	movq rax, xmm8
	cmp rax, 1
	je 21f
	mov r14d, 544
	mov r15d, 544
	mov r13d, 800
	call {vg_brainpoolp224r1_add_at}
	mov r14, 800
	mov r15, 800
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	mov r14, 800
	mov r15, 832
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov r14, 512
	mov r15, 832
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	mov r14, 512
	mov r15, 512
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov r14d, 928
	mov r15d, 928
	mov r13d, 608
	call {vg_brainpoolp224r1_add_at}
	mov r14d, 608
	mov r15d, 928
	mov r13d, 928
	call {vg_brainpoolp224r1_add_at}
	mov r14, 576
	mov r15, 576
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+640], r12
	mov QWORD PTR [rdi+648], r13
	mov QWORD PTR [rdi+656], r8
	mov QWORD PTR [rdi+664], r9
	mov r14, 256
	mov r15, 640
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+640], r12
	mov QWORD PTR [rdi+648], r13
	mov QWORD PTR [rdi+656], r8
	mov QWORD PTR [rdi+664], r9
	mov r14d, 928
	mov r15d, 640
	mov r13d, 928
	call {vg_brainpoolp224r1_add_at}
	mov r14, 832
	mov r15, 576
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r8
	mov QWORD PTR [rdi+696], r9
	mov r14, 864
	mov r15, 960
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+1024], r12
	mov QWORD PTR [rdi+1032], r13
	mov QWORD PTR [rdi+1040], r8
	mov QWORD PTR [rdi+1048], r9
	mov r14, 928
	mov r15, 928
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r8
	mov QWORD PTR [rdi+632], r9
	mov r14d, 608
	mov r15d, 896
	mov r13d, 608
	call {vg_brainpoolp224r1_sub_at}
	mov r14d, 608
	mov r15d, 896
	mov r13d, 608
	call {vg_brainpoolp224r1_sub_at}
	mov r14d, 896
	mov r15d, 608
	mov r13d, 896
	call {vg_brainpoolp224r1_sub_at}
	mov r14, 928
	mov r15, 896
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	mov r14, 864
	mov r15, 544
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov r14d, 896
	mov r15d, 864
	mov r13d, 640
	call {vg_brainpoolp224r1_sub_at}
	mov rax, QWORD PTR [rdi+608]
	mov QWORD PTR [rdi+512], rax
	mov rax, QWORD PTR [rdi+616]
	mov QWORD PTR [rdi+520], rax
	mov rax, QWORD PTR [rdi+624]
	mov QWORD PTR [rdi+528], rax
	mov rax, QWORD PTR [rdi+632]
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [rdi+552], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [rdi+560], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [rdi+568], rax
	mov rax, QWORD PTR [rdi+672]
	mov QWORD PTR [rdi+576], rax
	mov rax, QWORD PTR [rdi+680]
	mov QWORD PTR [rdi+584], rax
	mov rax, QWORD PTR [rdi+688]
	mov QWORD PTR [rdi+592], rax
	mov rax, QWORD PTR [rdi+696]
	mov QWORD PTR [rdi+600], rax
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+984], rax
21:
	mov ebx, 0
	mov rax, rbx
	mov ecx, 8
	mul rcx
	mov rcx, rax
	movq rdx, xmm8
	add rcx, rdx
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1724]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1722]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1720]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+1726]
	sub rdx, 1
	and rdx, 7
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 512
	mul rcx
	lea rdx, {VG_BRAINPOOLP224R1_COMB_TOP}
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
	mov ecx, 8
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
	add rdx, 64
	sub rcx, 1
	jne 22b
	movdqu XMMWORD PTR [rdi+704], xmm0
	movdqu XMMWORD PTR [rdi+720], xmm1
	movdqu XMMWORD PTR [rdi+736], xmm2
	movdqu XMMWORD PTR [rdi+752], xmm3
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, -2989694856949570825
	and rax, rcx
	or rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+736], rax
	movabs rax, -6275692897237007479
	and rax, rcx
	or rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+744], rax
	movabs rax, 2035541563791600885
	and rax, rcx
	or rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+752], rax
	mov eax, 2033583633
	and rax, rcx
	or rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+760], rax
	xor rcx, -1
	movabs rax, -2989694856949570825
	and rax, rcx
	mov QWORD PTR [rdi+768], rax
	movabs rax, -6275692897237007479
	and rax, rcx
	mov QWORD PTR [rdi+776], rax
	movabs rax, 2035541563791600885
	and rax, rcx
	mov QWORD PTR [rdi+784], rax
	mov eax, 2033583633
	and rax, rcx
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_brainpoolp224r1_sub_at}
	mov rax, rbx
	mov ecx, 8
	mul rcx
	mov rcx, rax
	movq rdx, xmm8
	add rcx, rdx
	movzx eax, BYTE PTR [rdi+rcx*1+1726]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+736]
	mov rdx, QWORD PTR [rdi+1024]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+744]
	mov rdx, QWORD PTR [rdi+1032]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+752]
	mov rdx, QWORD PTR [rdi+1040]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+760]
	mov rdx, QWORD PTR [rdi+1048]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+760], rax
	movq rax, xmm8
	cmp rax, 1
	je 23f
	mov r14, 704
	mov r15, 576
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r8
	mov QWORD PTR [rdi+824], r9
	mov r14, 736
	mov r15, 960
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	mov r14d, 800
	mov r15d, 512
	mov r13d, 800
	call {vg_brainpoolp224r1_sub_at}
	mov r14d, 832
	mov r15d, 544
	mov r13d, 832
	call {vg_brainpoolp224r1_sub_at}
	mov r14, 800
	mov r15, 800
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov r14, 800
	mov r15, 864
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	mov r14, 512
	mov r15, 864
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov r14, 576
	mov r15, 864
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r8
	mov QWORD PTR [rdi+696], r9
	mov r14, 960
	mov r15, 896
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+1024], r12
	mov QWORD PTR [rdi+1032], r13
	mov QWORD PTR [rdi+1040], r8
	mov QWORD PTR [rdi+1048], r9
	mov r14, 832
	mov r15, 832
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r8
	mov QWORD PTR [rdi+632], r9
	mov r14d, 608
	mov r15d, 896
	mov r13d, 608
	call {vg_brainpoolp224r1_sub_at}
	mov r14d, 608
	mov r15d, 928
	mov r13d, 608
	call {vg_brainpoolp224r1_sub_at}
	mov r14d, 608
	mov r15d, 928
	mov r13d, 608
	call {vg_brainpoolp224r1_sub_at}
	mov r14d, 928
	mov r15d, 608
	mov r13d, 928
	call {vg_brainpoolp224r1_sub_at}
	mov r14, 832
	mov r15, 928
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov r14, 544
	mov r15, 896
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	mov r14d, 928
	mov r15d, 896
	mov r13d, 640
	call {vg_brainpoolp224r1_sub_at}
	mov rax, QWORD PTR [rdi+608]
	mov QWORD PTR [rdi+512], rax
	mov rax, QWORD PTR [rdi+616]
	mov QWORD PTR [rdi+520], rax
	mov rax, QWORD PTR [rdi+624]
	mov QWORD PTR [rdi+528], rax
	mov rax, QWORD PTR [rdi+632]
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [rdi+552], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [rdi+560], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [rdi+568], rax
	mov rax, QWORD PTR [rdi+672]
	mov QWORD PTR [rdi+576], rax
	mov rax, QWORD PTR [rdi+680]
	mov QWORD PTR [rdi+584], rax
	mov rax, QWORD PTR [rdi+688]
	mov QWORD PTR [rdi+592], rax
	mov rax, QWORD PTR [rdi+696]
	mov QWORD PTR [rdi+600], rax
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+984], rax
	jmp 24f
23:
	mov rax, QWORD PTR [rdi+704]
	mov QWORD PTR [rdi+512], rax
	mov rax, QWORD PTR [rdi+712]
	mov QWORD PTR [rdi+520], rax
	mov rax, QWORD PTR [rdi+720]
	mov QWORD PTR [rdi+528], rax
	mov rax, QWORD PTR [rdi+728]
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+552], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+560], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+568], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+576], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+584], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+592], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+600], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+984], rax
24:
	mov ebx, 18
25:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movq rdx, xmm8
	add rcx, rdx
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1512]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1510]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1508]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1506]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1504]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+1514]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 2048
	mul rcx
	lea rdx, {VG_BRAINPOOLP224R1_COMB}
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
	mov ecx, 32
26:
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
	add rdx, 64
	sub rcx, 1
	jne 26b
	movdqu XMMWORD PTR [rdi+704], xmm0
	movdqu XMMWORD PTR [rdi+720], xmm1
	movdqu XMMWORD PTR [rdi+736], xmm2
	movdqu XMMWORD PTR [rdi+752], xmm3
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, -2989694856949570825
	and rax, rcx
	or rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+736], rax
	movabs rax, -6275692897237007479
	and rax, rcx
	or rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+744], rax
	movabs rax, 2035541563791600885
	and rax, rcx
	or rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+752], rax
	mov eax, 2033583633
	and rax, rcx
	or rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+760], rax
	xor rcx, -1
	movabs rax, -2989694856949570825
	and rax, rcx
	mov QWORD PTR [rdi+768], rax
	movabs rax, -6275692897237007479
	and rax, rcx
	mov QWORD PTR [rdi+776], rax
	movabs rax, 2035541563791600885
	and rax, rcx
	mov QWORD PTR [rdi+784], rax
	mov eax, 2033583633
	and rax, rcx
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_brainpoolp224r1_sub_at}
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movq rdx, xmm8
	add rcx, rdx
	movzx eax, BYTE PTR [rdi+rcx*1+1514]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+736]
	mov rdx, QWORD PTR [rdi+1024]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+744]
	mov rdx, QWORD PTR [rdi+1032]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+752]
	mov rdx, QWORD PTR [rdi+1040]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+760]
	mov rdx, QWORD PTR [rdi+1048]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+760], rax
	mov r14, 704
	mov r15, 576
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r8
	mov QWORD PTR [rdi+824], r9
	mov r14, 736
	mov r15, 960
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	mov r14d, 800
	mov r15d, 512
	mov r13d, 800
	call {vg_brainpoolp224r1_sub_at}
	mov r14d, 832
	mov r15d, 544
	mov r13d, 832
	call {vg_brainpoolp224r1_sub_at}
	mov r14, 800
	mov r15, 800
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov r14, 800
	mov r15, 864
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	mov r14, 512
	mov r15, 864
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov r14, 576
	mov r15, 864
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r8
	mov QWORD PTR [rdi+696], r9
	mov r14, 960
	mov r15, 896
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+1024], r12
	mov QWORD PTR [rdi+1032], r13
	mov QWORD PTR [rdi+1040], r8
	mov QWORD PTR [rdi+1048], r9
	mov r14, 832
	mov r15, 832
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r8
	mov QWORD PTR [rdi+632], r9
	mov r14d, 608
	mov r15d, 896
	mov r13d, 608
	call {vg_brainpoolp224r1_sub_at}
	mov r14d, 608
	mov r15d, 928
	mov r13d, 608
	call {vg_brainpoolp224r1_sub_at}
	mov r14d, 608
	mov r15d, 928
	mov r13d, 608
	call {vg_brainpoolp224r1_sub_at}
	mov r14d, 928
	mov r15d, 608
	mov r13d, 928
	call {vg_brainpoolp224r1_sub_at}
	mov r14, 832
	mov r15, 928
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov r14, 544
	mov r15, 896
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	mov r14d, 928
	mov r15d, 896
	mov r13d, 640
	call {vg_brainpoolp224r1_sub_at}
	mov rax, QWORD PTR [rdi+608]
	mov QWORD PTR [rdi+512], rax
	mov rax, QWORD PTR [rdi+616]
	mov QWORD PTR [rdi+520], rax
	mov rax, QWORD PTR [rdi+624]
	mov QWORD PTR [rdi+528], rax
	mov rax, QWORD PTR [rdi+632]
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [rdi+552], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [rdi+560], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [rdi+568], rax
	mov rax, QWORD PTR [rdi+672]
	mov QWORD PTR [rdi+576], rax
	mov rax, QWORD PTR [rdi+680]
	mov QWORD PTR [rdi+584], rax
	mov rax, QWORD PTR [rdi+688]
	mov QWORD PTR [rdi+592], rax
	mov rax, QWORD PTR [rdi+696]
	mov QWORD PTR [rdi+600], rax
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+984], rax
	test rbx, rbx
	jne 25b
	movq rax, xmm8
	sub rax, 1
	movq xmm8, rax
	jae 20b
	mov r14, 512
	mov r15, 960
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+512], r12
	mov QWORD PTR [rdi+520], r13
	mov QWORD PTR [rdi+528], r8
	mov QWORD PTR [rdi+536], r9
	mov r14, 544
	mov r15, 576
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+544], r12
	mov QWORD PTR [rdi+552], r13
	mov QWORD PTR [rdi+560], r8
	mov QWORD PTR [rdi+568], r9
	mov r14, 576
	mov r15, 960
	call {vg_brainpoolp224r1_mul_p}
	mov QWORD PTR [rdi+576], r12
	mov QWORD PTR [rdi+584], r13
	mov QWORD PTR [rdi+592], r8
	mov QWORD PTR [rdi+600], r9
	mov rax, QWORD PTR [rdi+576]
	or rax, QWORD PTR [rdi+584]
	or rax, QWORD PTR [rdi+592]
	or rax, QWORD PTR [rdi+600]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+552]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+552], rax
	mov rax, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+560]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+560], rax
	mov rax, QWORD PTR [rdi+184]
	mov rdx, QWORD PTR [rdi+568]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+568], rax
	xor rcx, -1
	movabs rax, -2989694856949570825
	and rax, rcx
	or rax, QWORD PTR [rdi+544]
	mov QWORD PTR [rdi+544], rax
	movabs rax, -6275692897237007479
	and rax, rcx
	or rax, QWORD PTR [rdi+552]
	mov QWORD PTR [rdi+552], rax
	movabs rax, 2035541563791600885
	and rax, rcx
	or rax, QWORD PTR [rdi+560]
	mov QWORD PTR [rdi+560], rax
	mov eax, 2033583633
	and rax, rcx
	or rax, QWORD PTR [rdi+568]
	mov QWORD PTR [rdi+568], rax
	ret
	.p2align 6
