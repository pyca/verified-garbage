// The functions of `src/internal/vg_p224_mul_base.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p224_mul_base:
	mov QWORD PTR [rdi+992], rbx
	mov QWORD PTR [rdi+1008], r12
	mov QWORD PTR [rdi+1016], r13
	mov QWORD PTR [rdi+1376], r14
	mov QWORD PTR [rdi+1384], r15
	movabs rax, -715672817226355999
	mov QWORD PTR [rdi+608], rax
	movabs rax, 128293082990560
	mov QWORD PTR [rdi+616], rax
	xor eax, eax
	mov QWORD PTR [rdi+624], rax
	mov QWORD PTR [rdi+632], rax
	mov QWORD PTR [rdi+640], rax
	mov r8, QWORD PTR [rdi+608]
	add r8, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+608], r8
	mov r8, QWORD PTR [rdi+616]
	adc r8, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+616], r8
	mov r8, QWORD PTR [rdi+624]
	adc r8, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+624], r8
	mov r8, QWORD PTR [rdi+632]
	adc r8, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+632], r8
	mov r8, QWORD PTR [rdi+640]
	adc r8, 0
	mov QWORD PTR [rdi+640], r8
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+608]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1504], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1505], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1506], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1507], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1508], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1509], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1510], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1511], dl
	add rbx, 1
	cmp rbx, 32
	jne 20b
	movabs rax, 12884901889
	mov QWORD PTR [rdi+1344], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+1352], rax
	mov rax, -4
	mov QWORD PTR [rdi+1360], rax
	mov eax, -1
	mov QWORD PTR [rdi+1368], rax
	mov ebx, 0
	mov rax, rbx
	mov ecx, 8
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1725]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1723]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1721]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+1727]
	sub rdx, 1
	and rdx, 7
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 512
	mul rcx
	lea rdx, {VG_P224_HCOMB_TOP}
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
	add rdx, 64
	sub rcx, 1
	jne 21b
	movdqu XMMWORD PTR [rdi+704], xmm0
	movdqu XMMWORD PTR [rdi+720], xmm1
	movdqu XMMWORD PTR [rdi+736], xmm2
	movdqu XMMWORD PTR [rdi+752], xmm3
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, -4294967296
	and rax, rcx
	or rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+736], rax
	mov rax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+744], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+752], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+760], rax
	xor rcx, -1
	movabs rax, -4294967296
	and rax, rcx
	mov QWORD PTR [rdi+768], rax
	mov rax, -1
	and rax, rcx
	mov QWORD PTR [rdi+776], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+784], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_p224_sub_at}
	mov rax, rbx
	mov ecx, 8
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1727]
	sub rax, 1
	mov rcx, rax
	mov r13d, 736
	mov r14d, 736
	mov r15d, 1024
	call {vg_p224_select}
	mov r14d, 512
	mov r15d, 704
	call {vg_p224_copy}
	mov r14d, 544
	mov r15d, 736
	call {vg_p224_copy}
	mov r14d, 576
	mov r15d, 768
	call {vg_p224_copy}
	mov r14d, 960
	mov r15d, 768
	call {vg_p224_copy}
	mov ebx, 18
22:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1513]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1511]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1509]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1507]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1505]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+1515]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 2048
	mul rcx
	lea rdx, {VG_P224_HCOMB}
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
	add rdx, 64
	sub rcx, 1
	jne 23b
	movdqu XMMWORD PTR [rdi+704], xmm0
	movdqu XMMWORD PTR [rdi+720], xmm1
	movdqu XMMWORD PTR [rdi+736], xmm2
	movdqu XMMWORD PTR [rdi+752], xmm3
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, -4294967296
	and rax, rcx
	or rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+736], rax
	mov rax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+744], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+752], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+760], rax
	xor rcx, -1
	movabs rax, -4294967296
	and rax, rcx
	mov QWORD PTR [rdi+768], rax
	mov rax, -1
	and rax, rcx
	mov QWORD PTR [rdi+776], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+784], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_p224_sub_at}
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1515]
	sub rax, 1
	mov rcx, rax
	mov r13d, 736
	mov r14d, 736
	mov r15d, 1024
	call {vg_p224_select}
	call {vg_p224_comb_madd}
	mov r14d, 512
	mov r15d, 608
	call {vg_p224_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p224_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p224_copy}
	mov r14d, 960
	mov r15d, 1024
	call {vg_p224_copy}
	test rbx, rbx
	jne 22b
	call {vg_p224_comb_dbl}
	mov r14d, 512
	mov r15d, 608
	call {vg_p224_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p224_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p224_copy}
	mov r14d, 960
	mov r15d, 1024
	call {vg_p224_copy}
	mov ebx, 0
	mov rax, rbx
	mov ecx, 8
	mul rcx
	mov rcx, rax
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
	lea rdx, {VG_P224_HCOMB_TOP}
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
24:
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
	jne 24b
	movdqu XMMWORD PTR [rdi+704], xmm0
	movdqu XMMWORD PTR [rdi+720], xmm1
	movdqu XMMWORD PTR [rdi+736], xmm2
	movdqu XMMWORD PTR [rdi+752], xmm3
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, -4294967296
	and rax, rcx
	or rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+736], rax
	mov rax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+744], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+752], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+760], rax
	xor rcx, -1
	movabs rax, -4294967296
	and rax, rcx
	mov QWORD PTR [rdi+768], rax
	mov rax, -1
	and rax, rcx
	mov QWORD PTR [rdi+776], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+784], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_p224_sub_at}
	mov rax, rbx
	mov ecx, 8
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1726]
	sub rax, 1
	mov rcx, rax
	mov r13d, 736
	mov r14d, 736
	mov r15d, 1024
	call {vg_p224_select}
	call {vg_p224_comb_madd}
	mov r14d, 512
	mov r15d, 608
	call {vg_p224_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p224_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p224_copy}
	mov r14d, 960
	mov r15d, 1024
	call {vg_p224_copy}
	mov ebx, 18
25:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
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
	lea rdx, {VG_P224_HCOMB}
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
	movabs rax, -4294967296
	and rax, rcx
	or rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+736], rax
	mov rax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+744], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+752], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+760], rax
	xor rcx, -1
	movabs rax, -4294967296
	and rax, rcx
	mov QWORD PTR [rdi+768], rax
	mov rax, -1
	and rax, rcx
	mov QWORD PTR [rdi+776], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+784], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_p224_sub_at}
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1514]
	sub rax, 1
	mov rcx, rax
	mov r13d, 736
	mov r14d, 736
	mov r15d, 1024
	call {vg_p224_select}
	call {vg_p224_comb_madd}
	mov r14d, 512
	mov r15d, 608
	call {vg_p224_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p224_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p224_copy}
	mov r14d, 960
	mov r15d, 1024
	call {vg_p224_copy}
	test rbx, rbx
	jne 25b
	mov r14d, 512
	movabs r15, 562949953422272
	call {vg_p224_mul_at}
	mov r14d, 544
	movabs r15, 2306405959167115840
	call {vg_p224_mul_at}
	mov r14d, 576
	movabs r15, 4612248968380810176
	call {vg_p224_mul_at}
	mov rax, QWORD PTR [rdi+576]
	or rax, QWORD PTR [rdi+584]
	or rax, QWORD PTR [rdi+592]
	or rax, QWORD PTR [rdi+600]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov r13d, 544
	mov r14d, 160
	mov r15d, 544
	call {vg_p224_select}
	xor rcx, -1
	movabs rax, -4294967296
	and rax, rcx
	or rax, QWORD PTR [rdi+544]
	mov QWORD PTR [rdi+544], rax
	mov rax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+552]
	mov QWORD PTR [rdi+552], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+560]
	mov QWORD PTR [rdi+560], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+568]
	mov QWORD PTR [rdi+568], rax
	mov rax, -1235
	mov QWORD PTR [rdi+608], rax
	mov rax, -1
	mov QWORD PTR [rdi+616], rax
	mov QWORD PTR [rdi+624], rax
	mov QWORD PTR [rdi+632], rax
	xor eax, eax
	mov QWORD PTR [rdi+640], rax
	mov r8, QWORD PTR [rdi+608]
	add r8, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+608], r8
	mov r8, QWORD PTR [rdi+616]
	adc r8, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+616], r8
	mov r8, QWORD PTR [rdi+624]
	adc r8, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+624], r8
	mov r8, QWORD PTR [rdi+632]
	adc r8, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+632], r8
	mov r8, QWORD PTR [rdi+640]
	adc r8, 0
	mov QWORD PTR [rdi+640], r8
	mov rax, QWORD PTR [rdi+608]
	or rax, QWORD PTR [rdi+616]
	or rax, QWORD PTR [rdi+624]
	or rax, QWORD PTR [rdi+632]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	movabs rax, 8556396515146264517
	mov QWORD PTR [rdi+704], rax
	movabs rax, 2292149787584638875
	mov QWORD PTR [rdi+712], rax
	movabs rax, -7588752299559448315
	mov QWORD PTR [rdi+720], rax
	mov eax, -1793295248
	mov QWORD PTR [rdi+728], rax
	movabs rax, 6424366454760211913
	mov QWORD PTR [rdi+736], rax
	movabs rax, -7458670626874062068
	mov QWORD PTR [rdi+744], rax
	movabs rax, 203401462774836295
	mov QWORD PTR [rdi+752], rax
	mov eax, 162387942
	mov QWORD PTR [rdi+760], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+768], rax
	mov rax, -1
	mov QWORD PTR [rdi+776], rax
	xor eax, eax
	mov QWORD PTR [rdi+784], rax
	mov QWORD PTR [rdi+792], rax
	mov r13d, 512
	mov r14d, 704
	mov r15d, 512
	call {vg_p224_select}
	mov r13d, 544
	mov r14d, 736
	mov r15d, 544
	call {vg_p224_select}
	mov r13d, 576
	mov r14d, 768
	mov r15d, 576
	call {vg_p224_select}
	movabs rax, -1431345634452710762
	mov QWORD PTR [rdi+608], rax
	movabs rax, 256586165981121
	mov QWORD PTR [rdi+616], rax
	xor eax, eax
	mov QWORD PTR [rdi+624], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+632], rax
	xor eax, eax
	mov QWORD PTR [rdi+640], rax
	mov r8, QWORD PTR [rdi+608]
	add r8, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+608], r8
	mov r8, QWORD PTR [rdi+616]
	adc r8, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+616], r8
	mov r8, QWORD PTR [rdi+624]
	adc r8, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+624], r8
	mov r8, QWORD PTR [rdi+632]
	adc r8, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+632], r8
	mov r8, QWORD PTR [rdi+640]
	adc r8, 0
	mov QWORD PTR [rdi+640], r8
	mov rax, QWORD PTR [rdi+608]
	or rax, QWORD PTR [rdi+616]
	or rax, QWORD PTR [rdi+624]
	or rax, QWORD PTR [rdi+632]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	movabs rax, 8556396515146264517
	mov QWORD PTR [rdi+704], rax
	movabs rax, 2292149787584638875
	mov QWORD PTR [rdi+712], rax
	movabs rax, -7588752299559448315
	mov QWORD PTR [rdi+720], rax
	mov eax, -1793295248
	mov QWORD PTR [rdi+728], rax
	movabs rax, -6424366454760211912
	mov QWORD PTR [rdi+736], rax
	movabs rax, 7458670622579094771
	mov QWORD PTR [rdi+744], rax
	movabs rax, -203401462774836296
	mov QWORD PTR [rdi+752], rax
	mov eax, -162387943
	mov QWORD PTR [rdi+760], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+768], rax
	mov rax, -1
	mov QWORD PTR [rdi+776], rax
	xor eax, eax
	mov QWORD PTR [rdi+784], rax
	mov QWORD PTR [rdi+792], rax
	mov r13d, 512
	mov r14d, 704
	mov r15d, 512
	call {vg_p224_select}
	mov r13d, 544
	mov r14d, 736
	mov r15d, 544
	call {vg_p224_select}
	mov r13d, 576
	mov r14d, 768
	mov r15d, 576
	call {vg_p224_select}
	mov rbx, QWORD PTR [rdi+992]
	mov r12, QWORD PTR [rdi+1008]
	mov r13, QWORD PTR [rdi+1016]
	mov r14, QWORD PTR [rdi+1376]
	mov r15, QWORD PTR [rdi+1384]
	ret
	.p2align 6
