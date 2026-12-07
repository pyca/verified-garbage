// The functions of `src/ec_p384.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p384_public_key_ifma:
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_p384_setup}
	call {vg_p384_mul_base_ifma}
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r12, rsi
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1888
	mov edx, 784
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2128
	mov edx, 1888
	mov ecx, 256
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+1600]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1608]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1616]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1624]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1632]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1640]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rcx, QWORD PTR [rdi+2176]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+1744]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1752]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1760]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+1768]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+1776]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
	mov rax, QWORD PTR [rdi+2128]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+89], rax
	mov rax, QWORD PTR [rdi+2136]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+81], rax
	mov rax, QWORD PTR [rdi+2144]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+73], rax
	mov rax, QWORD PTR [rdi+2152]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+65], rax
	mov rax, QWORD PTR [rdi+2160]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+57], rax
	mov rax, QWORD PTR [rdi+2168]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ec_p384_public_key_avx2_adx:
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_p384_setup}
	call {vg_p384_mul_base_avx2}
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r12, rsi
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1888
	mov edx, 784
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2128
	mov edx, 1888
	mov ecx, 256
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+1600]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1608]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1616]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1624]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1632]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1640]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rcx, QWORD PTR [rdi+2176]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+1744]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1752]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1760]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+1768]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+1776]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
	mov rax, QWORD PTR [rdi+2128]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+89], rax
	mov rax, QWORD PTR [rdi+2136]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+81], rax
	mov rax, QWORD PTR [rdi+2144]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+73], rax
	mov rax, QWORD PTR [rdi+2152]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+65], rax
	mov rax, QWORD PTR [rdi+2160]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+57], rax
	mov rax, QWORD PTR [rdi+2168]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ec_p384_public_key_avx2:
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_p384_setup}
	call {vg_p384_mul_base_avx2_noadx}
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r12, rsi
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1888
	mov edx, 784
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2128
	mov edx, 1888
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+1600]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1608]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1616]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1624]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1632]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1640]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rcx, QWORD PTR [rdi+2176]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+1744]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1752]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1760]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+1768]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+1776]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
	mov rax, QWORD PTR [rdi+2128]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+89], rax
	mov rax, QWORD PTR [rdi+2136]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+81], rax
	mov rax, QWORD PTR [rdi+2144]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+73], rax
	mov rax, QWORD PTR [rdi+2152]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+65], rax
	mov rax, QWORD PTR [rdi+2160]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+57], rax
	mov rax, QWORD PTR [rdi+2168]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ec_p384_public_key:
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_p384_setup}
	call {vg_p384_mul_base}
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r12, rsi
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1888
	mov edx, 784
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2128
	mov edx, 1888
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+1600]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1608]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1616]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1624]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1632]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1640]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rcx, QWORD PTR [rdi+2176]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+1744]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1752]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1760]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+1768]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+1776]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
	mov rax, QWORD PTR [rdi+2128]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+89], rax
	mov rax, QWORD PTR [rdi+2136]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+81], rax
	mov rax, QWORD PTR [rdi+2144]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+73], rax
	mov rax, QWORD PTR [rdi+2152]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+65], rax
	mov rax, QWORD PTR [rdi+2160]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+57], rax
	mov rax, QWORD PTR [rdi+2168]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6
