// The functions of `src/ecdh_p224.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_p224:
	push rbp
	mov rbp, rsp
	push rbx
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_p224_setup}
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+1056]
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
	call {vg_p224_peer}
	call {vg_p224_check_point}
	movabs rax, -8608480567731124088
	mov QWORD PTR [rdi+2336], rax
	mov QWORD PTR [rdi+2344], rax
	mov QWORD PTR [rdi+2352], rax
	movabs rax, 36650387592
	mov QWORD PTR [rdi+2360], rax
	xor eax, eax
	mov QWORD PTR [rdi+2368], rax
	mov r8, QWORD PTR [rdi+2336]
	add r8, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+2336], r8
	mov r8, QWORD PTR [rdi+2344]
	adc r8, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+2344], r8
	mov r8, QWORD PTR [rdi+2352]
	adc r8, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+2352], r8
	mov r8, QWORD PTR [rdi+2360]
	adc r8, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+2360], r8
	mov r8, QWORD PTR [rdi+2368]
	adc r8, 0
	mov QWORD PTR [rdi+2368], r8
	xor ebx, ebx
21:
	movzx eax, BYTE PTR [rdi+rbx*1+2336]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2400], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2401], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2402], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2403], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2404], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2405], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2406], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2407], dl
	add rbx, 1
	cmp rbx, 40
	jne 21b
	mov r14d, 2752
	mov r15d, 1280
	call {vg_p224_copy}
	mov r14d, 2784
	mov r15d, 1440
	call {vg_p224_copy}
	mov r14d, 2816
	mov r15d, 224
	call {vg_p224_copy}
	mov r14d, 704
	mov r15d, 1280
	call {vg_p224_copy}
	mov r14d, 736
	mov r15d, 1440
	call {vg_p224_copy}
	mov r14d, 768
	mov r15d, 224
	call {vg_p224_copy}
	mov ebx, 7
22:
	sub rbx, 1
	mov r14d, 512
	mov r15d, 1280
	call {vg_p224_copy}
	mov r14d, 544
	mov r15d, 1440
	call {vg_p224_copy}
	mov r14d, 576
	mov r15d, 224
	call {vg_p224_copy}
	call {vg_p224_win_add}
	mov r14d, 704
	mov r15d, 608
	call {vg_p224_copy}
	mov r14d, 736
	mov r15d, 640
	call {vg_p224_copy}
	mov r14d, 768
	mov r15d, 672
	call {vg_p224_copy}
	mov eax, 7
	sub rax, rbx
	mov ecx, 96
	mul rcx
	mov rdx, rdi
	add rdx, 2752
	add rdx, rax
	mov rax, QWORD PTR [rdi+608]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+616]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+624]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+632]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+672]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+680]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+688]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+696]
	mov QWORD PTR [rdx+88], rax
	test rbx, rbx
	jne 22b
	xor eax, eax
	mov QWORD PTR [rdi+512], rax
	mov QWORD PTR [rdi+520], rax
	mov QWORD PTR [rdi+528], rax
	mov QWORD PTR [rdi+536], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+544], rax
	mov rax, -1
	mov QWORD PTR [rdi+552], rax
	xor eax, eax
	mov QWORD PTR [rdi+560], rax
	mov QWORD PTR [rdi+568], rax
	xor eax, eax
	mov QWORD PTR [rdi+576], rax
	mov QWORD PTR [rdi+584], rax
	mov QWORD PTR [rdi+592], rax
	mov QWORD PTR [rdi+600], rax
	mov ebx, 57
23:
	sub rbx, 1
	mov r14d, 512
	movabs r15, -4611123068473966016
	call {vg_p224_mul_at}
	mov r14d, 576
	movabs r15, 2306687434143826496
	call {vg_p224_mul_at}
	mov r14d, 544
	movabs r15, -2305280059260271840
	call {vg_p224_mul_at}
	mov r14d, 576
	mov r15d, 160
	mov r13d, 768
	call {vg_p224_add_at}
	add rbx, 8192
24:
	mov r14d, 512
	mov r15d, 704
	call {vg_p224_copy}
	mov r14d, 544
	mov r15d, 736
	call {vg_p224_copy}
	mov r14d, 576
	mov r15d, 768
	call {vg_p224_copy}
	call {vg_p224_jac_double_core}
	mov r14d, 512
	mov r15d, 608
	call {vg_p224_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p224_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p224_copy}
	call {vg_p224_jac_double_core}
	mov r14d, 704
	mov r15d, 608
	call {vg_p224_copy}
	mov r14d, 736
	mov r15d, 640
	call {vg_p224_copy}
	mov r14d, 768
	mov r15d, 672
	call {vg_p224_copy}
	sub rbx, 4096
	cmp rbx, 4096
	jae 24b
	mov r14d, 704
	movabs r15, 562949953422080
	call {vg_p224_mul_at}
	mov r14d, 768
	movabs r15, 2306687434143826688
	call {vg_p224_mul_at}
	mov r14d, 800
	movabs r15, 4612248968380809984
	call {vg_p224_mul_at}
	mov r14d, 736
	mov r15d, 160
	mov r13d, 544
	call {vg_p224_add_at}
	mov rdx, QWORD PTR [rdi+768]
	or rdx, QWORD PTR [rdi+776]
	or rdx, QWORD PTR [rdi+784]
	or rdx, QWORD PTR [rdi+792]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+544]
	movabs r8, -4294967296
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+552]
	mov r8, -1
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+552], rax
	mov rax, QWORD PTR [rdi+560]
	mov r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+560], rax
	mov rax, QWORD PTR [rdi+568]
	mov r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+568], rax
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2403]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2402]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2401]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2400]
	add rax, rdx
	sub rax, 8
	mov rdx, rax
	shr rdx, 63
	xor r8d, r8d
	sub r8, rdx
	xor rax, r8
	sub rax, r8
	mov r8, rax
	mov rdx, rdi
	add rdx, 2752
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	mov ecx, 1
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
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
	mov ecx, 2
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+96]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+112]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+128]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+144]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+160]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+176]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 3
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+192]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+208]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+224]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+240]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+256]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+272]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 4
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+288]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+304]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+320]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+336]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+352]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+368]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 5
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+384]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+400]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+416]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+432]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+448]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+464]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 6
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+480]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+496]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+512]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+528]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+544]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+560]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 7
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+576]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+592]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+608]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+624]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+640]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+656]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 8
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+672]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+688]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+704]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+720]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+736]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+752]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu XMMWORD PTR [rdi+704], xmm0
	movdqu XMMWORD PTR [rdi+720], xmm1
	movdqu XMMWORD PTR [rdi+736], xmm2
	movdqu XMMWORD PTR [rdi+752], xmm3
	movdqu XMMWORD PTR [rdi+768], xmm4
	movdqu XMMWORD PTR [rdi+784], xmm5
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
	mov r14d, 160
	mov r15d, 736
	mov r13d, 1024
	call {vg_p224_sub_at}
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+2403]
	sub rax, 1
	mov rcx, rax
	mov r13d, 736
	mov r14d, 736
	mov r15d, 1024
	call {vg_p224_select}
	call {vg_p224_win_add}
	mov r14d, 512
	mov r15d, 608
	call {vg_p224_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p224_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p224_copy}
	test rbx, rbx
	jne 23b
	mov r14d, 608
	mov r15d, 64
	call {vg_p224_copy}
	mov r14d, 640
	mov r15d, 576
	call {vg_p224_copy}
	mov rax, -1
	mov QWORD PTR [rdi+128], rax
	mov eax, 1
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 1125895611613184
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 1125899906842624
	mov QWORD PTR [rdi+1040], rax
	mov eax, -524288
	mov QWORD PTR [rdi+1048], rax
	call {vg_inv4}
	call {vg_p224_affine_x}
	mov rdx, QWORD PTR [rdi+1088]
	sub rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1096]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1104]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1112]
	sbb rdx, QWORD PTR [rdi+120]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+1088]
	or rdx, QWORD PTR [rdi+1096]
	or rdx, QWORD PTR [rdi+1104]
	or rdx, QWORD PTR [rdi+1112]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rax
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rdx, QWORD PTR [rdi+576]
	or rdx, QWORD PTR [rdi+584]
	or rdx, QWORD PTR [rdi+592]
	or rdx, QWORD PTR [rdi+600]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+1472]
	mov rax, QWORD PTR [rdi+1184]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+20], rax
	mov rax, QWORD PTR [rdi+1192]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+12], rax
	mov rax, QWORD PTR [rdi+1200]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+4], rax
	mov rax, QWORD PTR [rdi+1208]
	and rax, rcx
	mov rdx, rax
	shr rdx, 24
	mov BYTE PTR [rsi], dl
	mov rdx, rax
	shr rdx, 16
	mov BYTE PTR [rsi+1], dl
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsi+2], dl
	mov rdx, rax
	mov BYTE PTR [rsi+3], dl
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
