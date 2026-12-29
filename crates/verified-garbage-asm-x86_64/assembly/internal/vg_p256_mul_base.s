// The functions of `src/internal/vg_p256_mul_base.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_mul_base:
	mov QWORD PTR [rdi+992], rbx
	mov QWORD PTR [rdi+1008], r12
	mov QWORD PTR [rdi+1016], r13
	mov QWORD PTR [rdi+1376], r14
	mov QWORD PTR [rdi+1384], r15
	movabs rax, -8781145580357391017
	mov QWORD PTR [rdi+608], rax
	movabs rax, 2417450763098009789
	mov QWORD PTR [rdi+616], rax
	movabs rax, -9223372036854775808
	mov QWORD PTR [rdi+624], rax
	mov eax, 2147483647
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
	mov rax, -4
	mov QWORD PTR [rdi+1344], rax
	movabs rax, 17179869183
	mov QWORD PTR [rdi+1352], rax
	xor eax, eax
	mov QWORD PTR [rdi+1360], rax
	movabs rax, -17179869180
	mov QWORD PTR [rdi+1368], rax
	mov ebx, 0
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1757]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+1759]
	sub rdx, 1
	and rdx, 1
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 128
	mul rcx
	lea rdx, {VG_P256_COMB_TOP}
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
	mov ecx, 2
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
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+736], rax
	movabs rax, -4294967296
	and rax, rcx
	or rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+744], rax
	mov rax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+752], rax
	mov eax, -2
	and rax, rcx
	or rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+760], rax
	xor rcx, -1
	mov eax, 1
	and rax, rcx
	mov QWORD PTR [rdi+768], rax
	movabs rax, -4294967296
	and rax, rcx
	mov QWORD PTR [rdi+776], rax
	mov rax, -1
	and rax, rcx
	mov QWORD PTR [rdi+784], rax
	mov eax, -2
	and rax, rcx
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_p256_sub_at}
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1759]
	sub rax, 1
	mov rcx, rax
	mov r13d, 736
	mov r14d, 736
	mov r15d, 1024
	call {vg_p256_select}
	mov r14d, 512
	mov r15d, 704
	call {vg_p256_copy}
	mov r14d, 544
	mov r15d, 736
	call {vg_p256_copy}
	mov r14d, 576
	mov r15d, 768
	call {vg_p256_copy}
	mov r14d, 960
	mov r15d, 768
	call {vg_p256_copy}
	mov ebx, 18
22:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 14
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1515]
	add rax, rdx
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
	movzx edx, BYTE PTR [rdi+rcx*1+1517]
	sub rdx, 1
	and rdx, 63
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 4096
	mul rcx
	lea rdx, {VG_P256_COMB}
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
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+736], rax
	movabs rax, -4294967296
	and rax, rcx
	or rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+744], rax
	mov rax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+752], rax
	mov eax, -2
	and rax, rcx
	or rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+760], rax
	xor rcx, -1
	mov eax, 1
	and rax, rcx
	mov QWORD PTR [rdi+768], rax
	movabs rax, -4294967296
	and rax, rcx
	mov QWORD PTR [rdi+776], rax
	mov rax, -1
	and rax, rcx
	mov QWORD PTR [rdi+784], rax
	mov eax, -2
	and rax, rcx
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_p256_sub_at}
	mov rax, rbx
	mov ecx, 14
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1517]
	sub rax, 1
	mov rcx, rax
	mov r13d, 736
	mov r14d, 736
	mov r15d, 1024
	call {vg_p256_select}
	call {vg_p256_comb_madd}
	mov r14d, 512
	mov r15d, 608
	call {vg_p256_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p256_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p256_copy}
	mov r14d, 960
	mov r15d, 1024
	call {vg_p256_copy}
	test rbx, rbx
	jne 22b
	call {vg_p256_comb_dbl}
	mov r14d, 512
	mov r15d, 608
	call {vg_p256_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p256_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p256_copy}
	mov r14d, 960
	mov r15d, 1024
	call {vg_p256_copy}
	mov ebx, 0
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1756]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+1758]
	sub rdx, 1
	and rdx, 1
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 128
	mul rcx
	lea rdx, {VG_P256_COMB_TOP}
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
	mov ecx, 2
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
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+736], rax
	movabs rax, -4294967296
	and rax, rcx
	or rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+744], rax
	mov rax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+752], rax
	mov eax, -2
	and rax, rcx
	or rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+760], rax
	xor rcx, -1
	mov eax, 1
	and rax, rcx
	mov QWORD PTR [rdi+768], rax
	movabs rax, -4294967296
	and rax, rcx
	mov QWORD PTR [rdi+776], rax
	mov rax, -1
	and rax, rcx
	mov QWORD PTR [rdi+784], rax
	mov eax, -2
	and rax, rcx
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_p256_sub_at}
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1758]
	sub rax, 1
	mov rcx, rax
	mov r13d, 736
	mov r14d, 736
	mov r15d, 1024
	call {vg_p256_select}
	call {vg_p256_comb_madd}
	mov r14d, 512
	mov r15d, 608
	call {vg_p256_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p256_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p256_copy}
	mov r14d, 960
	mov r15d, 1024
	call {vg_p256_copy}
	mov ebx, 18
25:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 14
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+1514]
	add rax, rdx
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
	movzx edx, BYTE PTR [rdi+rcx*1+1516]
	sub rdx, 1
	and rdx, 63
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 4096
	mul rcx
	lea rdx, {VG_P256_COMB}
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
	mov ecx, 64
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
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+736], rax
	movabs rax, -4294967296
	and rax, rcx
	or rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+744], rax
	mov rax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+752], rax
	mov eax, -2
	and rax, rcx
	or rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+760], rax
	xor rcx, -1
	mov eax, 1
	and rax, rcx
	mov QWORD PTR [rdi+768], rax
	movabs rax, -4294967296
	and rax, rcx
	mov QWORD PTR [rdi+776], rax
	mov rax, -1
	and rax, rcx
	mov QWORD PTR [rdi+784], rax
	mov eax, -2
	and rax, rcx
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_p256_sub_at}
	mov rax, rbx
	mov ecx, 14
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+1516]
	sub rax, 1
	mov rcx, rax
	mov r13d, 736
	mov r14d, 736
	mov r15d, 1024
	call {vg_p256_select}
	call {vg_p256_comb_madd}
	mov r14d, 512
	mov r15d, 608
	call {vg_p256_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p256_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p256_copy}
	mov r14d, 960
	mov r15d, 1024
	call {vg_p256_copy}
	test rbx, rbx
	jne 25b
	mov r14, 512
	mov r15, 960
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+512], r12
	mov QWORD PTR [rdi+520], r13
	mov QWORD PTR [rdi+528], r8
	mov QWORD PTR [rdi+536], r9
	mov r14, 544
	mov r15, 576
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+544], r12
	mov QWORD PTR [rdi+552], r13
	mov QWORD PTR [rdi+560], r8
	mov QWORD PTR [rdi+568], r9
	mov r14, 576
	mov r15, 960
	call {vg_p256_mul_p}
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
	mov r13d, 544
	mov r14d, 160
	mov r15d, 544
	call {vg_p256_select}
	xor rcx, -1
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+544]
	mov QWORD PTR [rdi+544], rax
	movabs rax, -4294967296
	and rax, rcx
	or rax, QWORD PTR [rdi+552]
	mov QWORD PTR [rdi+552], rax
	mov rax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+560]
	mov QWORD PTR [rdi+560], rax
	mov eax, -2
	and rax, rcx
	or rax, QWORD PTR [rdi+568]
	mov QWORD PTR [rdi+568], rax
	mov rax, -2731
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
	movabs rax, -7175760931028365096
	mov QWORD PTR [rdi+704], rax
	movabs rax, 5754632360095747181
	mov QWORD PTR [rdi+712], rax
	movabs rax, -8515764678896526864
	mov QWORD PTR [rdi+720], rax
	movabs rax, -2620866985151460833
	mov QWORD PTR [rdi+728], rax
	movabs rax, 5605154341096298584
	mov QWORD PTR [rdi+736], rax
	movabs rax, -1526552980161464922
	mov QWORD PTR [rdi+744], rax
	movabs rax, -8933670969164374420
	mov QWORD PTR [rdi+752], rax
	movabs rax, -643858134370738575
	mov QWORD PTR [rdi+760], rax
	mov eax, 1
	mov QWORD PTR [rdi+768], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+776], rax
	mov rax, -1
	mov QWORD PTR [rdi+784], rax
	mov eax, -2
	mov QWORD PTR [rdi+792], rax
	mov r13d, 512
	mov r14d, 704
	mov r15d, 512
	call {vg_p256_select}
	mov r13d, 544
	mov r14d, 736
	mov r15d, 544
	call {vg_p256_select}
	mov r13d, 576
	mov r14d, 768
	mov r15d, 576
	call {vg_p256_select}
	movabs rax, 884452912994772314
	mov QWORD PTR [rdi+608], rax
	movabs rax, 4834901526196019579
	mov QWORD PTR [rdi+616], rax
	xor eax, eax
	mov QWORD PTR [rdi+624], rax
	mov eax, -1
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
	movabs rax, -7175760931028365096
	mov QWORD PTR [rdi+704], rax
	movabs rax, 5754632360095747181
	mov QWORD PTR [rdi+712], rax
	movabs rax, -8515764678896526864
	mov QWORD PTR [rdi+720], rax
	movabs rax, -2620866985151460833
	mov QWORD PTR [rdi+728], rax
	movabs rax, -5605154341096298585
	mov QWORD PTR [rdi+736], rax
	movabs rax, 1526552984456432217
	mov QWORD PTR [rdi+744], rax
	movabs rax, 8933670969164374419
	mov QWORD PTR [rdi+752], rax
	movabs rax, 643858130075771279
	mov QWORD PTR [rdi+760], rax
	mov eax, 1
	mov QWORD PTR [rdi+768], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+776], rax
	mov rax, -1
	mov QWORD PTR [rdi+784], rax
	mov eax, -2
	mov QWORD PTR [rdi+792], rax
	mov r13d, 512
	mov r14d, 704
	mov r15d, 512
	call {vg_p256_select}
	mov r13d, 544
	mov r14d, 736
	mov r15d, 544
	call {vg_p256_select}
	mov r13d, 576
	mov r14d, 768
	mov r15d, 576
	call {vg_p256_select}
	mov rbx, QWORD PTR [rdi+992]
	mov r12, QWORD PTR [rdi+1008]
	mov r13, QWORD PTR [rdi+1016]
	mov r14, QWORD PTR [rdi+1376]
	mov r15, QWORD PTR [rdi+1384]
	ret
	.p2align 6
