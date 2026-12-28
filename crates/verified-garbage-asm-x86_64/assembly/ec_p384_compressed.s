// The functions of `src/ec_p384_compressed.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p384_compress_public_key:
	push rbp
	mov rbp, rsp
	push rbx
	mov r8, rdx
	mov r9, rsi
	mov rcx, rsi
	add rcx, 1
	mov rsi, rcx
	mov rdx, rcx
	call {vg_p384_setup}
	call {vg_p384_peer}
	call {vg_p384_check_point}
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2176]
	mov rdx, QWORD PTR [rdi+1792]
	and rdx, 1
	add rdx, 2
	and rdx, rcx
	mov BYTE PTR [rsi], dl
	mov rax, QWORD PTR [rdi+1648]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1656]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1664]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+1672]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+1680]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+1688]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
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

vg_ec_p384_decompress_public_key:
	push rbp
	mov rbp, rsp
	push rbx
	mov r8, rdx
	mov r9, rsi
	mov rcx, rsi
	add rcx, 1
	mov rsi, rcx
	mov rdx, rcx
	call {vg_p384_setup}
	movabs rax, -8589934591
	mov QWORD PTR [rdi+1936], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+1944], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+1952], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+1960], rax
	mov eax, 1
	mov QWORD PTR [rdi+1968], rax
	xor eax, eax
	mov QWORD PTR [rdi+1976], rax
	movabs rax, 581395848458481100
	mov QWORD PTR [rdi+1984], rax
	movabs rax, -636786727019859220
	mov QWORD PTR [rdi+1992], rax
	movabs rax, 8643006485390950958
	mov QWORD PTR [rdi+2000], rax
	movabs rax, -2074105615313827102
	mov QWORD PTR [rdi+2008], rax
	movabs rax, -5320121202432139116
	mov QWORD PTR [rdi+2016], rax
	movabs rax, -3672666480684580871
	mov QWORD PTR [rdi+2024], rax
	movzx edx, BYTE PTR [r9]
	mov QWORD PTR [rdi+1600], rdx
	and rdx, -2
	xor rdx, 2
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+1648]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1656]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1664]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1672]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+1680]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1688]
	sbb rdx, QWORD PTR [rdi+104]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov esi, 1696
	mov edx, 1648
	mov ecx, 1936
	call {vg_p384_mul_mod_p}
	mov esi, 2032
	mov edx, 1696
	mov ecx, 1696
	call {vg_p384_mul_mod_p}
	mov esi, 2080
	mov edx, 2032
	mov ecx, 1696
	call {vg_p384_mul_mod_p}
	mov esi, 2032
	mov edx, 352
	mov ecx, 1696
	call {vg_p384_mul_mod_p}
	mov esi, 1888
	mov edx, 2080
	mov ecx, 2032
	call {vg_p384_add}
	mov esi, 2080
	mov edx, 1888
	mov ecx, 1984
	call {vg_p384_add}
	mov esi, 1312
	mov edx, 2080
	mov ecx, 2080
	call {vg_p384_mul_mod_p}
	mov esi, 1168
	mov edx, 1312
	mov ecx, 2080
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1168
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 1216
	mov edx, 1312
	mov ecx, 2080
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov ebx, 2
	call {vg_p384_sqr_n}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov ebx, 5
	call {vg_p384_sqr_n}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov ebx, 2
	call {vg_p384_sqr_n}
	mov esi, 1264
	mov edx, 1312
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov ebx, 14
	call {vg_p384_sqr_n}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov ebx, 1
	call {vg_p384_sqr_n}
	mov esi, 1360
	mov edx, 1312
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov ebx, 29
	call {vg_p384_sqr_n}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov ebx, 59
	call {vg_p384_sqr_n}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov ebx, 119
	call {vg_p384_sqr_n}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov ebx, 14
	call {vg_p384_sqr_n}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov ebx, 32
	call {vg_p384_sqr_n}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov ebx, 63
	call {vg_p384_sqr_n}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 2080
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov ebx, 29
	call {vg_p384_sqr_n}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 304
	call {vg_p384_mul_mod_p}
	mov esi, 1792
	mov edx, 1456
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+1792]
	sbb r9, QWORD PTR [rdi+1800]
	sbb r10, QWORD PTR [rdi+1808]
	sbb r11, QWORD PTR [rdi+1816]
	sbb r12, QWORD PTR [rdi+1824]
	sbb r13, QWORD PTR [rdi+1832]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1840], r8
	mov QWORD PTR [rdi+1848], r9
	mov QWORD PTR [rdi+1856], r10
	mov QWORD PTR [rdi+1864], r11
	mov QWORD PTR [rdi+1872], r12
	mov QWORD PTR [rdi+1880], r13
	mov rdx, QWORD PTR [rdi+1792]
	xor rdx, QWORD PTR [rdi+1600]
	and rdx, 1
	xor ecx, ecx
	sub rcx, rdx
	mov rax, QWORD PTR [rdi+1792]
	mov rdx, QWORD PTR [rdi+1840]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1792], rax
	mov rax, QWORD PTR [rdi+1800]
	mov rdx, QWORD PTR [rdi+1848]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1800], rax
	mov rax, QWORD PTR [rdi+1808]
	mov rdx, QWORD PTR [rdi+1856]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1808], rax
	mov rax, QWORD PTR [rdi+1816]
	mov rdx, QWORD PTR [rdi+1864]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1816], rax
	mov rax, QWORD PTR [rdi+1824]
	mov rdx, QWORD PTR [rdi+1872]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rax, QWORD PTR [rdi+1832]
	mov rdx, QWORD PTR [rdi+1880]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1832], rax
	mov esi, 1744
	mov edx, 1792
	mov ecx, 1936
	call {vg_p384_mul_mod_p}
	mov esi, 2032
	mov edx, 1744
	mov ecx, 1744
	call {vg_p384_mul_mod_p}
	mov esi, 1888
	mov edx, 2032
	mov ecx, 2080
	call {vg_p384_sub}
	mov rdx, QWORD PTR [rdi+1888]
	or rdx, QWORD PTR [rdi+1896]
	or rdx, QWORD PTR [rdi+1904]
	or rdx, QWORD PTR [rdi+1912]
	or rdx, QWORD PTR [rdi+1920]
	or rdx, QWORD PTR [rdi+1928]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+1792]
	xor rdx, QWORD PTR [rdi+1600]
	and rdx, 1
	xor ecx, ecx
	sub rcx, rdx
	mov rdx, rcx
	xor rdx, -1
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2176]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+1648]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1656]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1664]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+1672]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+1680]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+1688]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
	mov rax, QWORD PTR [rdi+1792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+89], rax
	mov rax, QWORD PTR [rdi+1800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+81], rax
	mov rax, QWORD PTR [rdi+1808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+73], rax
	mov rax, QWORD PTR [rdi+1816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+65], rax
	mov rax, QWORD PTR [rdi+1824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+57], rax
	mov rax, QWORD PTR [rdi+1832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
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

vg_ec_p384_compress_public_key_adx:
	push rbp
	mov rbp, rsp
	push rbx
	mov r8, rdx
	mov r9, rsi
	mov rcx, rsi
	add rcx, 1
	mov rsi, rcx
	mov rdx, rcx
	call {vg_p384_setup}
	call {vg_p384_peer}
	call {vg_p384_check_point_adx}
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2176]
	mov rdx, QWORD PTR [rdi+1792]
	and rdx, 1
	add rdx, 2
	and rdx, rcx
	mov BYTE PTR [rsi], dl
	mov rax, QWORD PTR [rdi+1648]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1656]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1664]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+1672]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+1680]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+1688]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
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

vg_ec_p384_decompress_public_key_adx:
	push rbp
	mov rbp, rsp
	push rbx
	mov r8, rdx
	mov r9, rsi
	mov rcx, rsi
	add rcx, 1
	mov rsi, rcx
	mov rdx, rcx
	call {vg_p384_setup}
	movabs rax, -8589934591
	mov QWORD PTR [rdi+1936], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+1944], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+1952], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+1960], rax
	mov eax, 1
	mov QWORD PTR [rdi+1968], rax
	xor eax, eax
	mov QWORD PTR [rdi+1976], rax
	movabs rax, 581395848458481100
	mov QWORD PTR [rdi+1984], rax
	movabs rax, -636786727019859220
	mov QWORD PTR [rdi+1992], rax
	movabs rax, 8643006485390950958
	mov QWORD PTR [rdi+2000], rax
	movabs rax, -2074105615313827102
	mov QWORD PTR [rdi+2008], rax
	movabs rax, -5320121202432139116
	mov QWORD PTR [rdi+2016], rax
	movabs rax, -3672666480684580871
	mov QWORD PTR [rdi+2024], rax
	movzx edx, BYTE PTR [r9]
	mov QWORD PTR [rdi+1600], rdx
	and rdx, -2
	xor rdx, 2
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+1648]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1656]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1664]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1672]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+1680]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1688]
	sbb rdx, QWORD PTR [rdi+104]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov esi, 1696
	mov edx, 1648
	mov ecx, 1936
	call {vg_p384_mul_mod_p_adx}
	mov esi, 2032
	mov edx, 1696
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov esi, 2080
	mov edx, 2032
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov esi, 2032
	mov edx, 352
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1888
	mov edx, 2080
	mov ecx, 2032
	call {vg_p384_add}
	mov esi, 2080
	mov edx, 1888
	mov ecx, 1984
	call {vg_p384_add}
	mov esi, 1312
	mov edx, 2080
	mov ecx, 2080
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1168
	mov edx, 1312
	mov ecx, 2080
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1168
	mov ecx, 1168
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 1312
	mov ecx, 2080
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 2
	call {vg_p384_sqr_n_adx}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 5
	call {vg_p384_sqr_n_adx}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 2
	call {vg_p384_sqr_n_adx}
	mov esi, 1264
	mov edx, 1312
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 14
	call {vg_p384_sqr_n_adx}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1264
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 1
	call {vg_p384_sqr_n_adx}
	mov esi, 1360
	mov edx, 1312
	mov ecx, 1168
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 29
	call {vg_p384_sqr_n_adx}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 59
	call {vg_p384_sqr_n_adx}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 119
	call {vg_p384_sqr_n_adx}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 14
	call {vg_p384_sqr_n_adx}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1264
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 32
	call {vg_p384_sqr_n_adx}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 1360
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 63
	call {vg_p384_sqr_n_adx}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 2080
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 1456
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov ebx, 29
	call {vg_p384_sqr_n_adx}
	mov esi, 1456
	mov edx, 1312
	mov ecx, 304
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1792
	mov edx, 1456
	mov ecx, 256
	call {vg_p384_mul_mod_p_adx}
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+1792]
	sbb r9, QWORD PTR [rdi+1800]
	sbb r10, QWORD PTR [rdi+1808]
	sbb r11, QWORD PTR [rdi+1816]
	sbb r12, QWORD PTR [rdi+1824]
	sbb r13, QWORD PTR [rdi+1832]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1840], r8
	mov QWORD PTR [rdi+1848], r9
	mov QWORD PTR [rdi+1856], r10
	mov QWORD PTR [rdi+1864], r11
	mov QWORD PTR [rdi+1872], r12
	mov QWORD PTR [rdi+1880], r13
	mov rdx, QWORD PTR [rdi+1792]
	xor rdx, QWORD PTR [rdi+1600]
	and rdx, 1
	xor ecx, ecx
	sub rcx, rdx
	mov rax, QWORD PTR [rdi+1792]
	mov rdx, QWORD PTR [rdi+1840]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1792], rax
	mov rax, QWORD PTR [rdi+1800]
	mov rdx, QWORD PTR [rdi+1848]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1800], rax
	mov rax, QWORD PTR [rdi+1808]
	mov rdx, QWORD PTR [rdi+1856]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1808], rax
	mov rax, QWORD PTR [rdi+1816]
	mov rdx, QWORD PTR [rdi+1864]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1816], rax
	mov rax, QWORD PTR [rdi+1824]
	mov rdx, QWORD PTR [rdi+1872]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rax, QWORD PTR [rdi+1832]
	mov rdx, QWORD PTR [rdi+1880]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1832], rax
	mov esi, 1744
	mov edx, 1792
	mov ecx, 1936
	call {vg_p384_mul_mod_p_adx}
	mov esi, 2032
	mov edx, 1744
	mov ecx, 1744
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1888
	mov edx, 2032
	mov ecx, 2080
	call {vg_p384_sub}
	mov rdx, QWORD PTR [rdi+1888]
	or rdx, QWORD PTR [rdi+1896]
	or rdx, QWORD PTR [rdi+1904]
	or rdx, QWORD PTR [rdi+1912]
	or rdx, QWORD PTR [rdi+1920]
	or rdx, QWORD PTR [rdi+1928]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+1792]
	xor rdx, QWORD PTR [rdi+1600]
	and rdx, 1
	xor ecx, ecx
	sub rcx, rdx
	mov rdx, rcx
	xor rdx, -1
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2176]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+1648]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1656]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1664]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+1672]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+1680]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+1688]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
	mov rax, QWORD PTR [rdi+1792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+89], rax
	mov rax, QWORD PTR [rdi+1800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+81], rax
	mov rax, QWORD PTR [rdi+1808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+73], rax
	mov rax, QWORD PTR [rdi+1816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+65], rax
	mov rax, QWORD PTR [rdi+1824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+57], rax
	mov rax, QWORD PTR [rdi+1832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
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
