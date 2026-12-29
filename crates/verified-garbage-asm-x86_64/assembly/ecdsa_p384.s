// The functions of `src/ecdsa_p384.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_verify_ifma:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 88
	test byte ptr [rsp], 0
	mov r9, rsp
	add r9, 8
	cmp rdx, 48
	jb 20f
	mov r11, r9
	mov edx, 48
22:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 22b
	jmp 21f
20:
	xor r10d, r10d
	mov r11d, 72
23:
	sub r11, 1
	mov BYTE PTR [r9+r11*1], r10b
	jne 23b
	mov r11, r9
	add r11, 48
	sub r11, rdx
	test rdx, rdx
	je 24f
25:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 25b
24:
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 48
	mov rdx, rdi
	add rdx, 1
	call {vg_p384_setup}
	mov rax, QWORD PTR [r10+40]
	bswap rax
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [r10+32]
	bswap rax
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [r10+24]
	bswap rax
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [r10+16]
	bswap rax
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [r10+8]
	bswap rax
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	mov QWORD PTR [rdi+1544], rax
	call {vg_p384_peer}
	call {vg_p384_check_point_adx}
	call {vg_ecdsa_p384_verify_scalars_adx}
	mov r9d, 880
	mov r8d, 112
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 1840
	call {vg_p384_copy}
	movabs rax, 7986114184663260229
	mov QWORD PTR [rdi+4048], rax
	movabs rax, -8702302077221747845
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 8493012947163144518
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 1688941736189804155
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 5240594956706248728
	mov QWORD PTR [rdi+1528], rax
	movabs rax, -2607231020819373974
	mov QWORD PTR [rdi+1536], rax
	movabs rax, 8073082548219673986
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6_ifma}
	call {vg_ecdsa_p384_verify_uv_adx}
	mov r9d, 1600
	mov r8d, 1696
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+1648], rax
	mov rax, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+1656], rax
	mov rax, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+2184], rax
	mov rax, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+2192], rax
	mov rax, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+2200], rax
	mov rax, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+2208], rax
	mov r9d, 1552
	mov r8d, 1744
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+1552]
	and rax, 1
	mov BYTE PTR [rdi+2224], al
	mov rdx, QWORD PTR [rdi+1744]
	or rdx, QWORD PTR [rdi+1752]
	or rdx, QWORD PTR [rdi+1760]
	or rdx, QWORD PTR [rdi+1768]
	or rdx, QWORD PTR [rdi+1776]
	or rdx, QWORD PTR [rdi+1784]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov QWORD PTR [rdi+2216], rdx
	call {vg_p384_comb6_ifma}
	mov r9d, 6784
	mov r8d, 736
	call {vg_p384_copy}
	mov r9d, 6832
	mov r8d, 784
	call {vg_p384_copy}
	mov r9d, 6880
	mov r8d, 832
	call {vg_p384_copy}
	mov r9d, 1552
	mov r8d, 1600
	call {vg_p384_copy}
	call {vg_p384_mul_base_ifma}
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rcx, rdx
	mov r9d, 736
	mov r8d, 208
	mov r11d, 736
	call {vg_p384_select}
	mov r9d, 784
	mov r8d, 304
	mov r11d, 784
	call {vg_p384_select}
	mov r9d, 832
	mov r8d, 208
	mov r11d, 832
	call {vg_p384_select}
	mov rcx, QWORD PTR [rdi+2216]
	mov r9d, 6784
	mov r8d, 208
	mov r11d, 6784
	call {vg_p384_select}
	mov r9d, 6832
	mov r8d, 304
	mov r11d, 6832
	call {vg_p384_select}
	mov r9d, 6880
	mov r8d, 208
	mov r11d, 6880
	call {vg_p384_select}
	movabs rax, 581395848458481100
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -636786727019859220
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 8643006485390950958
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -2074105615313827102
	mov QWORD PTR [rdi+1528], rax
	movabs rax, -5320121202432139116
	mov QWORD PTR [rdi+1536], rax
	movabs rax, -3672666480684580871
	mov QWORD PTR [rdi+1544], rax
	mov esi, 1168
	mov edx, 736
	mov ecx, 6784
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 784
	mov ecx, 6832
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1264
	mov edx, 832
	mov ecx, 6880
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 736
	mov ecx, 784
	call {vg_p384_add}
	mov esi, 1360
	mov edx, 6784
	mov ecx, 6832
	call {vg_p384_add}
	mov esi, 1312
	mov edx, 1312
	mov ecx, 1360
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1360
	mov edx, 1168
	mov ecx, 1216
	call {vg_p384_add}
	mov esi, 1312
	mov edx, 1312
	mov ecx, 1360
	call {vg_p384_sub}
	mov esi, 1360
	mov edx, 784
	mov ecx, 832
	call {vg_p384_add}
	mov esi, 880
	mov edx, 6832
	mov ecx, 6880
	call {vg_p384_add}
	mov esi, 1360
	mov edx, 1360
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov esi, 880
	mov edx, 1216
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 1360
	mov edx, 1360
	mov ecx, 880
	call {vg_p384_sub}
	mov esi, 880
	mov edx, 736
	mov ecx, 832
	call {vg_p384_add}
	mov esi, 928
	mov edx, 6784
	mov ecx, 6880
	call {vg_p384_add}
	mov esi, 880
	mov edx, 880
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov esi, 928
	mov edx, 1168
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 928
	mov edx, 880
	mov ecx, 928
	call {vg_p384_sub}
	mov esi, 976
	mov edx, 1504
	mov ecx, 1264
	call {vg_p384_mul_mod_p_adx}
	mov esi, 880
	mov edx, 928
	mov ecx, 976
	call {vg_p384_sub}
	mov esi, 976
	mov edx, 880
	mov ecx, 880
	call {vg_p384_add}
	mov esi, 880
	mov edx, 880
	mov ecx, 976
	call {vg_p384_add}
	mov esi, 976
	mov edx, 1216
	mov ecx, 880
	call {vg_p384_sub}
	mov esi, 880
	mov edx, 1216
	mov ecx, 880
	call {vg_p384_add}
	mov esi, 928
	mov edx, 1504
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 1264
	mov edx, 1216
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 928
	mov edx, 928
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 928
	mov edx, 928
	mov ecx, 1168
	call {vg_p384_sub}
	mov esi, 1216
	mov edx, 928
	mov ecx, 928
	call {vg_p384_add}
	mov esi, 928
	mov edx, 1216
	mov ecx, 928
	call {vg_p384_add}
	mov esi, 1216
	mov edx, 1168
	mov ecx, 1168
	call {vg_p384_add}
	mov esi, 1168
	mov edx, 1216
	mov ecx, 1168
	call {vg_p384_add}
	mov esi, 1168
	mov edx, 1168
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 1216
	mov edx, 1360
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1264
	mov edx, 1168
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov esi, 928
	mov edx, 880
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov esi, 928
	mov edx, 928
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 880
	mov edx, 1312
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov esi, 880
	mov edx, 880
	mov ecx, 1216
	call {vg_p384_sub}
	mov esi, 976
	mov edx, 1360
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 1312
	mov ecx, 1168
	call {vg_p384_mul_mod_p_adx}
	mov esi, 976
	mov edx, 976
	mov ecx, 1216
	call {vg_p384_add}
	mov esi, 736
	mov edx, 880
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1168
	mov edx, 976
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov esi, 784
	mov edx, 928
	mov ecx, 1168
	call {vg_p384_mul_mod_p_adx}
	mov r9d, 832
	mov r8d, 976
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+1648]
	mov QWORD PTR [rdi+1552], rax
	mov rax, QWORD PTR [rdi+1656]
	mov QWORD PTR [rdi+1560], rax
	mov rax, QWORD PTR [rdi+2184]
	mov QWORD PTR [rdi+1568], rax
	mov rax, QWORD PTR [rdi+2192]
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+2200]
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+2208]
	mov QWORD PTR [rdi+1592], rax
	call {vg_ecdsa_p384_verify_tail_adx}
	add rsp, 88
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
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 120
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+88], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 120
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	kxorw k6, k6, k6
	kxorw k7, k7, k7
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_ecdsa_p384_verify_ifma_zmm:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 88
	test byte ptr [rsp], 0
	mov r9, rsp
	add r9, 8
	cmp rdx, 48
	jb 20f
	mov r11, r9
	mov edx, 48
22:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 22b
	jmp 21f
20:
	xor r10d, r10d
	mov r11d, 72
23:
	sub r11, 1
	mov BYTE PTR [r9+r11*1], r10b
	jne 23b
	mov r11, r9
	add r11, 48
	sub r11, rdx
	test rdx, rdx
	je 24f
25:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 25b
24:
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 48
	mov rdx, rdi
	add rdx, 1
	call {vg_p384_setup}
	mov rax, QWORD PTR [r10+40]
	bswap rax
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [r10+32]
	bswap rax
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [r10+24]
	bswap rax
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [r10+16]
	bswap rax
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [r10+8]
	bswap rax
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	mov QWORD PTR [rdi+1544], rax
	call {vg_p384_peer}
	call {vg_p384_check_point_adx}
	call {vg_ecdsa_p384_verify_scalars_adx}
	mov r9d, 880
	mov r8d, 112
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 1840
	call {vg_p384_copy}
	movabs rax, 7986114184663260229
	mov QWORD PTR [rdi+4048], rax
	movabs rax, -8702302077221747845
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 8493012947163144518
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 1688941736189804155
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 5240594956706248728
	mov QWORD PTR [rdi+1528], rax
	movabs rax, -2607231020819373974
	mov QWORD PTR [rdi+1536], rax
	movabs rax, 8073082548219673986
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6_ifma}
	call {vg_ecdsa_p384_verify_uv_adx}
	mov r9d, 1600
	mov r8d, 1696
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+1648], rax
	mov rax, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+1656], rax
	mov rax, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+2184], rax
	mov rax, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+2192], rax
	mov rax, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+2200], rax
	mov rax, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+2208], rax
	mov r9d, 1552
	mov r8d, 1744
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+1552]
	and rax, 1
	mov BYTE PTR [rdi+2224], al
	mov rdx, QWORD PTR [rdi+1744]
	or rdx, QWORD PTR [rdi+1752]
	or rdx, QWORD PTR [rdi+1760]
	or rdx, QWORD PTR [rdi+1768]
	or rdx, QWORD PTR [rdi+1776]
	or rdx, QWORD PTR [rdi+1784]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov QWORD PTR [rdi+2216], rdx
	call {vg_p384_comb6_zmm}
	mov r9d, 6784
	mov r8d, 736
	call {vg_p384_copy}
	mov r9d, 6832
	mov r8d, 784
	call {vg_p384_copy}
	mov r9d, 6880
	mov r8d, 832
	call {vg_p384_copy}
	mov r9d, 1552
	mov r8d, 1600
	call {vg_p384_copy}
	call {vg_p384_mul_base_ifma}
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rcx, rdx
	mov r9d, 736
	mov r8d, 208
	mov r11d, 736
	call {vg_p384_select}
	mov r9d, 784
	mov r8d, 304
	mov r11d, 784
	call {vg_p384_select}
	mov r9d, 832
	mov r8d, 208
	mov r11d, 832
	call {vg_p384_select}
	mov rcx, QWORD PTR [rdi+2216]
	mov r9d, 6784
	mov r8d, 208
	mov r11d, 6784
	call {vg_p384_select}
	mov r9d, 6832
	mov r8d, 304
	mov r11d, 6832
	call {vg_p384_select}
	mov r9d, 6880
	mov r8d, 208
	mov r11d, 6880
	call {vg_p384_select}
	movabs rax, 581395848458481100
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -636786727019859220
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 8643006485390950958
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -2074105615313827102
	mov QWORD PTR [rdi+1528], rax
	movabs rax, -5320121202432139116
	mov QWORD PTR [rdi+1536], rax
	movabs rax, -3672666480684580871
	mov QWORD PTR [rdi+1544], rax
	mov esi, 1168
	mov edx, 736
	mov ecx, 6784
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 784
	mov ecx, 6832
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1264
	mov edx, 832
	mov ecx, 6880
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1312
	mov edx, 736
	mov ecx, 784
	call {vg_p384_add}
	mov esi, 1360
	mov edx, 6784
	mov ecx, 6832
	call {vg_p384_add}
	mov esi, 1312
	mov edx, 1312
	mov ecx, 1360
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1360
	mov edx, 1168
	mov ecx, 1216
	call {vg_p384_add}
	mov esi, 1312
	mov edx, 1312
	mov ecx, 1360
	call {vg_p384_sub}
	mov esi, 1360
	mov edx, 784
	mov ecx, 832
	call {vg_p384_add}
	mov esi, 880
	mov edx, 6832
	mov ecx, 6880
	call {vg_p384_add}
	mov esi, 1360
	mov edx, 1360
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov esi, 880
	mov edx, 1216
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 1360
	mov edx, 1360
	mov ecx, 880
	call {vg_p384_sub}
	mov esi, 880
	mov edx, 736
	mov ecx, 832
	call {vg_p384_add}
	mov esi, 928
	mov edx, 6784
	mov ecx, 6880
	call {vg_p384_add}
	mov esi, 880
	mov edx, 880
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov esi, 928
	mov edx, 1168
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 928
	mov edx, 880
	mov ecx, 928
	call {vg_p384_sub}
	mov esi, 976
	mov edx, 1504
	mov ecx, 1264
	call {vg_p384_mul_mod_p_adx}
	mov esi, 880
	mov edx, 928
	mov ecx, 976
	call {vg_p384_sub}
	mov esi, 976
	mov edx, 880
	mov ecx, 880
	call {vg_p384_add}
	mov esi, 880
	mov edx, 880
	mov ecx, 976
	call {vg_p384_add}
	mov esi, 976
	mov edx, 1216
	mov ecx, 880
	call {vg_p384_sub}
	mov esi, 880
	mov edx, 1216
	mov ecx, 880
	call {vg_p384_add}
	mov esi, 928
	mov edx, 1504
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 1264
	mov edx, 1216
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 928
	mov edx, 928
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 928
	mov edx, 928
	mov ecx, 1168
	call {vg_p384_sub}
	mov esi, 1216
	mov edx, 928
	mov ecx, 928
	call {vg_p384_add}
	mov esi, 928
	mov edx, 1216
	mov ecx, 928
	call {vg_p384_add}
	mov esi, 1216
	mov edx, 1168
	mov ecx, 1168
	call {vg_p384_add}
	mov esi, 1168
	mov edx, 1216
	mov ecx, 1168
	call {vg_p384_add}
	mov esi, 1168
	mov edx, 1168
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 1216
	mov edx, 1360
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1264
	mov edx, 1168
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov esi, 928
	mov edx, 880
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov esi, 928
	mov edx, 928
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 880
	mov edx, 1312
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov esi, 880
	mov edx, 880
	mov ecx, 1216
	call {vg_p384_sub}
	mov esi, 976
	mov edx, 1360
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 1312
	mov ecx, 1168
	call {vg_p384_mul_mod_p_adx}
	mov esi, 976
	mov edx, 976
	mov ecx, 1216
	call {vg_p384_add}
	mov esi, 736
	mov edx, 880
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1168
	mov edx, 976
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov esi, 784
	mov edx, 928
	mov ecx, 1168
	call {vg_p384_mul_mod_p_adx}
	mov r9d, 832
	mov r8d, 976
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+1648]
	mov QWORD PTR [rdi+1552], rax
	mov rax, QWORD PTR [rdi+1656]
	mov QWORD PTR [rdi+1560], rax
	mov rax, QWORD PTR [rdi+2184]
	mov QWORD PTR [rdi+1568], rax
	mov rax, QWORD PTR [rdi+2192]
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+2200]
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+2208]
	mov QWORD PTR [rdi+1592], rax
	call {vg_ecdsa_p384_verify_tail_adx}
	add rsp, 88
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
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 120
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+88], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 120
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	kxorw k6, k6, k6
	kxorw k7, k7, k7
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_ecdsa_p384_verify_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 88
	test byte ptr [rsp], 0
	mov r9, rsp
	add r9, 8
	cmp rdx, 48
	jb 20f
	mov r11, r9
	mov edx, 48
22:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 22b
	jmp 21f
20:
	xor r10d, r10d
	mov r11d, 72
23:
	sub r11, 1
	mov BYTE PTR [r9+r11*1], r10b
	jne 23b
	mov r11, r9
	add r11, 48
	sub r11, rdx
	test rdx, rdx
	je 24f
25:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 25b
24:
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 48
	mov rdx, rdi
	add rdx, 1
	call {vg_p384_setup}
	mov rax, QWORD PTR [r10+40]
	bswap rax
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [r10+32]
	bswap rax
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [r10+24]
	bswap rax
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [r10+16]
	bswap rax
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [r10+8]
	bswap rax
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	mov QWORD PTR [rdi+1544], rax
	call {vg_p384_peer}
	call {vg_p384_check_point}
	call {vg_ecdsa_p384_verify_scalars}
	mov r9d, 880
	mov r8d, 112
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 1840
	call {vg_p384_copy}
	call {vg_p384_inv_consts_n}
	call {vg_inv6}
	call {vg_ecdsa_p384_verify_uv}
	mov r9d, 1600
	mov r8d, 1888
	call {vg_p384_copy}
	mov r9d, 1648
	mov r8d, 2128
	call {vg_p384_copy}
	mov eax, 1
	mov QWORD PTR [rdi+928], rax
	xor eax, eax
	mov QWORD PTR [rdi+936], rax
	mov QWORD PTR [rdi+944], rax
	mov QWORD PTR [rdi+952], rax
	mov QWORD PTR [rdi+960], rax
	mov QWORD PTR [rdi+968], rax
	mov esi, 736
	mov edx, 1600
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 784
	mov edx, 1648
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	call {vg_p384_consts_avx2}
	call {vg_p384_table_first_avx2}
	vmovdqu ymm0, YMMWORD PTR [rdi+2240]
	vmovdqu ymm1, YMMWORD PTR [rdi+2272]
	vmovdqu ymm2, YMMWORD PTR [rdi+2304]
	vmovdqu ymm3, YMMWORD PTR [rdi+2336]
	vmovdqu ymm4, YMMWORD PTR [rdi+2368]
	vmovdqu ymm5, YMMWORD PTR [rdi+2400]
	vmovdqu ymm6, YMMWORD PTR [rdi+2432]
	vmovdqu ymm7, YMMWORD PTR [rdi+2464]
	call {vg_p384_table_double_avx2}
	xor ebx, ebx
26:
	call {vg_p384_table_add_avx2}
	mov rdx, rbx
	shl rdx, 8
	add rdx, rdi
	add rdx, 4096
	vmovdqu ymm15, YMMWORD PTR [rdi+3008]
	vmovdqu YMMWORD PTR [rdx], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3040]
	vmovdqu YMMWORD PTR [rdx+32], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3072]
	vmovdqu YMMWORD PTR [rdx+64], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3104]
	vmovdqu YMMWORD PTR [rdx+96], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3136]
	vmovdqu YMMWORD PTR [rdx+128], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3168]
	vmovdqu YMMWORD PTR [rdx+160], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3200]
	vmovdqu YMMWORD PTR [rdx+192], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3232]
	vmovdqu YMMWORD PTR [rdx+224], ymm15
	add rbx, 1
	cmp rbx, 7
	jne 26b
	call {vg_p384_table_z_avx2}
	mov r9d, 3008
	mov r8d, 3568
	call {vg_p384_copy}
	mov r9d, 3056
	mov r8d, 3616
	call {vg_p384_copy}
	mov r9d, 3104
	mov r8d, 3664
	call {vg_p384_copy}
	mov r9d, 3152
	mov r8d, 3712
	call {vg_p384_copy}
	mov r9d, 3200
	mov r8d, 3760
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+3808]
	mov QWORD PTR [rdi+3248], rax
	mov rax, QWORD PTR [rdi+3816]
	mov QWORD PTR [rdi+3256], rax
	mov rax, QWORD PTR [rdi+3824]
	mov QWORD PTR [rdi+3264], rax
	mov rax, QWORD PTR [rdi+3832]
	mov QWORD PTR [rdi+3272], rax
	mov rax, QWORD PTR [rdi+3840]
	mov QWORD PTR [rdi+3280], rax
	mov r9d, 3288
	mov r8d, 1504
	call {vg_p384_copy}
	mov r9d, 880
	mov r8d, 64
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 832
	call {vg_p384_copy}
	call {vg_p384_inv_consts_p}
	call {vg_inv6}
	mov r9d, 7936
	mov r8d, 1456
	call {vg_p384_copy}
	mov r9d, 1504
	mov r8d, 3288
	call {vg_p384_copy}
	mov r9d, 3568
	mov r8d, 3008
	call {vg_p384_copy}
	mov r9d, 3616
	mov r8d, 3056
	call {vg_p384_copy}
	mov r9d, 3664
	mov r8d, 3104
	call {vg_p384_copy}
	mov r9d, 3712
	mov r8d, 3152
	call {vg_p384_copy}
	mov r9d, 3760
	mov r8d, 3200
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+3248]
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3256]
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3264]
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3272]
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3280]
	mov QWORD PTR [rdi+3840], rax
	movabs rax, -133143986170
	mov QWORD PTR [rdi+928], rax
	movabs rax, -85899345960
	mov QWORD PTR [rdi+936], rax
	movabs rax, -17179869187
	mov QWORD PTR [rdi+944], rax
	movabs rax, -12884901894
	mov QWORD PTR [rdi+952], rax
	movabs rax, 51539607554
	mov QWORD PTR [rdi+960], rax
	movabs rax, 85899345940
	mov QWORD PTR [rdi+968], rax
	mov esi, 7936
	mov edx, 7936
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	call {vg_p384_consts_avx2}
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+7936]
	mov rcx, QWORD PTR [rdi+7944]
	mov rdx, QWORD PTR [rdi+7952]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2240], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2272], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2304], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2336], rdx
	mov rax, QWORD PTR [rdi+7960]
	mov rcx, QWORD PTR [rdi+7968]
	mov rdx, QWORD PTR [rdi+7976]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2368], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2400], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2432], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2464], rdx
	mov ebx, 7
27:
	call {vg_p384_table_entry_avx2}
	jne 27b
	mov r9d, 4096
	mov r8d, 736
	call {vg_p384_copy}
	mov r9d, 4144
	mov r8d, 784
	call {vg_p384_copy}
	call {vg_p384_joint_digits}
	movabs rax, 281341832724486
	mov QWORD PTR [rdi+6016], rax
	movabs rax, 281474974154751
	mov QWORD PTR [rdi+6024], rax
	movabs rax, 281466386776043
	mov QWORD PTR [rdi+6032], rax
	movabs rax, 281474976448511
	mov QWORD PTR [rdi+6040], rax
	movabs rax, 281462091808762
	mov QWORD PTR [rdi+6048], rax
	mov eax, 196607
	mov QWORD PTR [rdi+6056], rax
	movabs rax, 85899345932
	mov QWORD PTR [rdi+6064], rax
	mov eax, 1310720
	mov QWORD PTR [rdi+6072], rax
	mov r10, rdi
	add r10, 3296
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vmovdqu YMMWORD PTR [rdi+2528], ymm0
	vmovdqu YMMWORD PTR [rdi+2560], ymm0
	vmovdqu YMMWORD PTR [rdi+2592], ymm0
	vmovdqu YMMWORD PTR [rdi+2624], ymm0
	vmovdqu YMMWORD PTR [rdi+2656], ymm0
	vmovdqu YMMWORD PTR [rdi+2688], ymm0
	vmovdqu YMMWORD PTR [rdi+2720], ymm0
	vmovdqu YMMWORD PTR [rdi+2752], ymm0
	vmovdqu YMMWORD PTR [rdi+2784], ymm0
	vmovdqu YMMWORD PTR [rdi+2816], ymm0
	vmovdqu YMMWORD PTR [rdi+2848], ymm0
	vmovdqu YMMWORD PTR [rdi+2880], ymm0
	vmovdqu YMMWORD PTR [rdi+2912], ymm0
	vmovdqu YMMWORD PTR [rdi+2944], ymm0
	vmovdqu YMMWORD PTR [rdi+2976], ymm0
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vmovdqu YMMWORD PTR [rdi+3040], ymm0
	vmovdqu YMMWORD PTR [rdi+3072], ymm0
	vmovdqu YMMWORD PTR [rdi+3104], ymm0
	vmovdqu YMMWORD PTR [rdi+3136], ymm0
	vmovdqu YMMWORD PTR [rdi+3168], ymm0
	vmovdqu YMMWORD PTR [rdi+3200], ymm0
	vmovdqu YMMWORD PTR [rdi+3232], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+2752]
	vmovq xmm8, QWORD PTR [rdi+2496]
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm8
	vmovdqu ymm1, YMMWORD PTR [rdi+2784]
	vmovq xmm8, QWORD PTR [rdi+2528]
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+2816]
	vmovq xmm8, QWORD PTR [rdi+2560]
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm8
	vmovdqu ymm3, YMMWORD PTR [rdi+2848]
	vmovq xmm8, QWORD PTR [rdi+2592]
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm8
	vmovdqu ymm4, YMMWORD PTR [rdi+2880]
	vmovq xmm8, QWORD PTR [rdi+2624]
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm8
	vmovdqu ymm5, YMMWORD PTR [rdi+2912]
	vmovq xmm8, QWORD PTR [rdi+2656]
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm8
	vmovdqu ymm6, YMMWORD PTR [rdi+2944]
	vmovq xmm8, QWORD PTR [rdi+2688]
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm8
	vmovdqu ymm7, YMMWORD PTR [rdi+2976]
	vmovq xmm8, QWORD PTR [rdi+2720]
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm8
	xor r15d, r15d
	mov ebx, 385
28:
	sub rbx, 1
	call {vg_p384_double_avx2}
	movzx r8d, BYTE PTR [rdi+rbx*1+3568]
	test r8, r8
	je 29f
	mov rax, r8
	shr rax, 7
	xor r9d, r9d
	sub r9, rax
	xor r8, r9
	sub r8, r9
	and r8, 255
	mov rdx, r8
	sub rdx, 1
	shl rdx, 3
	mov rcx, rdx
	shl rdx, 4
	sub rdx, rcx
	add rdx, rdi
	add rdx, 4096
	vmovq xmm10, r9
	vpermq ymm10, ymm10, 81
	vpxor ymm11, ymm11, ymm11
	vmovdqu ymm9, YMMWORD PTR [r10]
	vpblendd ymm9, ymm9, ymm11, 240
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm8, YMMWORD PTR [rdx+24]
	vpermq ymm8, ymm8, 252
	vpblendd ymm0, ymm0, ymm8, 252
	vpand ymm0, ymm0, ymm9
	vpxor ymm0, ymm0, ymm10
	vpsubq ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdx+6]
	vmovdqu ymm8, YMMWORD PTR [rdx+30]
	vpermq ymm8, ymm8, 252
	vpblendd ymm1, ymm1, ymm8, 252
	vpand ymm1, ymm1, ymm9
	vpxor ymm1, ymm1, ymm10
	vpsubq ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdx+12]
	vmovdqu ymm8, YMMWORD PTR [rdx+36]
	vpermq ymm8, ymm8, 252
	vpblendd ymm2, ymm2, ymm8, 252
	vpand ymm2, ymm2, ymm9
	vpxor ymm2, ymm2, ymm10
	vpsubq ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdx+18]
	vmovdqu ymm8, YMMWORD PTR [rdx+42]
	vpermq ymm8, ymm8, 252
	vpblendd ymm3, ymm3, ymm8, 252
	vpand ymm3, ymm3, ymm9
	vpxor ymm3, ymm3, ymm10
	vpsubq ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdx+24]
	vmovdqu ymm8, YMMWORD PTR [rdx+48]
	vpermq ymm8, ymm8, 252
	vpblendd ymm4, ymm4, ymm8, 252
	vpand ymm4, ymm4, ymm9
	vpxor ymm4, ymm4, ymm10
	vpsubq ymm4, ymm4, ymm10
	vmovdqu ymm5, YMMWORD PTR [rdx+30]
	vmovdqu ymm8, YMMWORD PTR [rdx+54]
	vpermq ymm8, ymm8, 252
	vpblendd ymm5, ymm5, ymm8, 252
	vpand ymm5, ymm5, ymm9
	vpxor ymm5, ymm5, ymm10
	vpsubq ymm5, ymm5, ymm10
	vmovdqu ymm6, YMMWORD PTR [rdx+36]
	vmovdqu ymm8, YMMWORD PTR [rdx+60]
	vpermq ymm8, ymm8, 252
	vpblendd ymm6, ymm6, ymm8, 252
	vpand ymm6, ymm6, ymm9
	vpxor ymm6, ymm6, ymm10
	vpsubq ymm6, ymm6, ymm10
	vmovdqu ymm7, YMMWORD PTR [rdx+40]
	vmovdqu ymm8, YMMWORD PTR [rdx+64]
	vpsrlq ymm7, ymm7, 16
	vpsrlq ymm8, ymm8, 16
	vpermq ymm8, ymm8, 252
	vpblendd ymm7, ymm7, ymm8, 252
	vpand ymm7, ymm7, ymm9
	vpxor ymm7, ymm7, ymm10
	vpsubq ymm7, ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm1
	vmovdqu YMMWORD PTR [rdi+2304], ymm2
	vmovdqu YMMWORD PTR [rdi+2336], ymm3
	vmovdqu YMMWORD PTR [rdi+2368], ymm4
	vmovdqu YMMWORD PTR [rdi+2400], ymm5
	vmovdqu YMMWORD PTR [rdi+2432], ymm6
	vmovdqu YMMWORD PTR [rdi+2464], ymm7
	call {vg_p384_add_or_set_avx2}
29:
	movzx r8d, WORD PTR [rdi+rbx*2+6400]
	test r8, r8
	je 210f
	mov rax, r8
	shr rax, 15
	xor r9d, r9d
	sub r9, rax
	xor r8, r9
	sub r8, r9
	and r8, 65535
	mov rax, r8
	sub rax, 1
	mov ecx, 48
	mul rcx
	lea rdx, {VG_P384_GTAB}
	add rdx, rax
	vmovq xmm10, r9
	vpermq ymm10, ymm10, 81
	vpxor ymm11, ymm11, ymm11
	vmovdqu ymm9, YMMWORD PTR [r10]
	vpblendd ymm9, ymm9, ymm11, 240
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm8, YMMWORD PTR [rdx+24]
	vpermq ymm8, ymm8, 252
	vpblendd ymm0, ymm0, ymm8, 252
	vpand ymm0, ymm0, ymm9
	vpxor ymm0, ymm0, ymm10
	vpsubq ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdx+6]
	vmovdqu ymm8, YMMWORD PTR [rdx+30]
	vpermq ymm8, ymm8, 252
	vpblendd ymm1, ymm1, ymm8, 252
	vpand ymm1, ymm1, ymm9
	vpxor ymm1, ymm1, ymm10
	vpsubq ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdx+12]
	vmovdqu ymm8, YMMWORD PTR [rdx+36]
	vpermq ymm8, ymm8, 252
	vpblendd ymm2, ymm2, ymm8, 252
	vpand ymm2, ymm2, ymm9
	vpxor ymm2, ymm2, ymm10
	vpsubq ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdx+18]
	vmovdqu ymm8, YMMWORD PTR [rdx+42]
	vpermq ymm8, ymm8, 252
	vpblendd ymm3, ymm3, ymm8, 252
	vpand ymm3, ymm3, ymm9
	vpxor ymm3, ymm3, ymm10
	vpsubq ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdx+24]
	vmovdqu ymm8, YMMWORD PTR [rdx+48]
	vpermq ymm8, ymm8, 252
	vpblendd ymm4, ymm4, ymm8, 252
	vpand ymm4, ymm4, ymm9
	vpxor ymm4, ymm4, ymm10
	vpsubq ymm4, ymm4, ymm10
	vmovdqu ymm5, YMMWORD PTR [rdx+30]
	vmovdqu ymm8, YMMWORD PTR [rdx+54]
	vpermq ymm8, ymm8, 252
	vpblendd ymm5, ymm5, ymm8, 252
	vpand ymm5, ymm5, ymm9
	vpxor ymm5, ymm5, ymm10
	vpsubq ymm5, ymm5, ymm10
	vmovdqu ymm6, YMMWORD PTR [rdx+36]
	vmovdqu ymm8, YMMWORD PTR [rdx+60]
	vpermq ymm8, ymm8, 252
	vpblendd ymm6, ymm6, ymm8, 252
	vpand ymm6, ymm6, ymm9
	vpxor ymm6, ymm6, ymm10
	vpsubq ymm6, ymm6, ymm10
	vmovdqu ymm7, YMMWORD PTR [rdx+40]
	vmovdqu ymm8, YMMWORD PTR [rdx+64]
	vpsrlq ymm7, ymm7, 16
	vpsrlq ymm8, ymm8, 16
	vpermq ymm8, ymm8, 252
	vpblendd ymm7, ymm7, ymm8, 252
	vpand ymm7, ymm7, ymm9
	vpxor ymm7, ymm7, ymm10
	vpsubq ymm7, ymm7, ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+6016]
	vpermq ymm8, ymm8, 0
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6016]
	vpermq ymm8, ymm8, 85
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6016]
	vpermq ymm8, ymm8, 170
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6016]
	vpermq ymm8, ymm8, 255
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6048]
	vpermq ymm8, ymm8, 0
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6048]
	vpermq ymm8, ymm8, 85
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6048]
	vpermq ymm8, ymm8, 170
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6048]
	vpermq ymm8, ymm8, 255
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm1
	vmovdqu YMMWORD PTR [rdi+2304], ymm2
	vmovdqu YMMWORD PTR [rdi+2336], ymm3
	vmovdqu YMMWORD PTR [rdi+2368], ymm4
	vmovdqu YMMWORD PTR [rdi+2400], ymm5
	vmovdqu YMMWORD PTR [rdi+2432], ymm6
	vmovdqu YMMWORD PTR [rdi+2464], ymm7
	call {vg_p384_add_or_set_avx2}
210:
	test rbx, rbx
	jne 28b
	call {vg_p384_result_avx2}
	mov esi, 736
	mov edx, 736
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 784
	mov edx, 784
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 832
	mov edx, 832
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	test rdx, rdx
	je 211f
	jmp 212f
211:
	mov r9d, 1888
	mov r8d, 1600
	call {vg_p384_copy}
	mov r9d, 2128
	mov r8d, 1648
	call {vg_p384_copy}
	mov r9d, 1984
	mov r8d, 352
	call {vg_p384_copy}
	call {vg_p384_joint}
212:
	call {vg_ecdsa_p384_verify_tail}
	add rsp, 88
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
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 120
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+88], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 120
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_ecdsa_p384_verify:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 88
	test byte ptr [rsp], 0
	mov r9, rsp
	add r9, 8
	cmp rdx, 48
	jb 20f
	mov r11, r9
	mov edx, 48
22:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 22b
	jmp 21f
20:
	xor r10d, r10d
	mov r11d, 72
23:
	sub r11, 1
	mov BYTE PTR [r9+r11*1], r10b
	jne 23b
	mov r11, r9
	add r11, 48
	sub r11, rdx
	test rdx, rdx
	je 24f
25:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 25b
24:
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 48
	mov rdx, rdi
	add rdx, 1
	call {vg_p384_setup}
	mov rax, QWORD PTR [r10+40]
	bswap rax
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [r10+32]
	bswap rax
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [r10+24]
	bswap rax
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [r10+16]
	bswap rax
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [r10+8]
	bswap rax
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	mov QWORD PTR [rdi+1544], rax
	call {vg_p384_peer}
	call {vg_p384_check_point}
	call {vg_ecdsa_p384_verify_scalars}
	mov r9d, 880
	mov r8d, 112
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 1840
	call {vg_p384_copy}
	call {vg_p384_inv_consts_n}
	call {vg_inv6}
	call {vg_ecdsa_p384_verify_uv}
	call {vg_p384_joint_digits}
	call {vg_p384_joint}
	call {vg_ecdsa_p384_verify_tail}
	add rsp, 88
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
	sub rsp, 112
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 112
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_ecdsa_p384_sign_ifma:
	push rbp
	mov rbp, rsp
	push rbx
	sub rsp, 64
	test byte ptr [rsp], 0
	lea rax, {vg_ecdsa_p384_sign_k_ifma}
	mov QWORD PTR [rsp], rax
	mov eax, 8
	mov QWORD PTR [rsp+8], rax
	movabs rax, -1374695839762142861
	mov QWORD PTR [rsp+16], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rsp+24], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rsp+32], rax
	mov rax, -1
	mov QWORD PTR [rsp+40], rax
	mov rax, -1
	mov QWORD PTR [rsp+48], rax
	mov rax, -1
	mov QWORD PTR [rsp+56], rax
	call {vg_ecdsa_rfc6979_sign_q48}
	add rsp, 64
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
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 704
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+672], ymm0
	vmovdqu YMMWORD PTR [rsp+640], ymm0
	vmovdqu YMMWORD PTR [rsp+608], ymm0
	vmovdqu YMMWORD PTR [rsp+576], ymm0
	vmovdqu YMMWORD PTR [rsp+544], ymm0
	vmovdqu YMMWORD PTR [rsp+512], ymm0
	vmovdqu YMMWORD PTR [rsp+480], ymm0
	vmovdqu YMMWORD PTR [rsp+448], ymm0
	vmovdqu YMMWORD PTR [rsp+416], ymm0
	vmovdqu YMMWORD PTR [rsp+384], ymm0
	vmovdqu YMMWORD PTR [rsp+352], ymm0
	vmovdqu YMMWORD PTR [rsp+320], ymm0
	vmovdqu YMMWORD PTR [rsp+288], ymm0
	vmovdqu YMMWORD PTR [rsp+256], ymm0
	vmovdqu YMMWORD PTR [rsp+224], ymm0
	vmovdqu YMMWORD PTR [rsp+192], ymm0
	vmovdqu YMMWORD PTR [rsp+160], ymm0
	vmovdqu YMMWORD PTR [rsp+128], ymm0
	vmovdqu YMMWORD PTR [rsp+96], ymm0
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 704
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	kxorw k6, k6, k6
	kxorw k7, k7, k7
	pop rbx
	pop rbp
	ret
	.p2align 6

vg_ecdsa_p384_sign_avx2:
	push rbp
	mov rbp, rsp
	push rbx
	sub rsp, 64
	test byte ptr [rsp], 0
	lea rax, {vg_ecdsa_p384_sign_k_avx2_noadx}
	mov QWORD PTR [rsp], rax
	mov eax, 8
	mov QWORD PTR [rsp+8], rax
	movabs rax, -1374695839762142861
	mov QWORD PTR [rsp+16], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rsp+24], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rsp+32], rax
	mov rax, -1
	mov QWORD PTR [rsp+40], rax
	mov rax, -1
	mov QWORD PTR [rsp+48], rax
	mov rax, -1
	mov QWORD PTR [rsp+56], rax
	call {vg_ecdsa_rfc6979_sign_q48}
	add rsp, 64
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
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 712
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+680], ymm0
	vmovdqu YMMWORD PTR [rsp+648], ymm0
	vmovdqu YMMWORD PTR [rsp+616], ymm0
	vmovdqu YMMWORD PTR [rsp+584], ymm0
	vmovdqu YMMWORD PTR [rsp+552], ymm0
	vmovdqu YMMWORD PTR [rsp+520], ymm0
	vmovdqu YMMWORD PTR [rsp+488], ymm0
	vmovdqu YMMWORD PTR [rsp+456], ymm0
	vmovdqu YMMWORD PTR [rsp+424], ymm0
	vmovdqu YMMWORD PTR [rsp+392], ymm0
	vmovdqu YMMWORD PTR [rsp+360], ymm0
	vmovdqu YMMWORD PTR [rsp+328], ymm0
	vmovdqu YMMWORD PTR [rsp+296], ymm0
	vmovdqu YMMWORD PTR [rsp+264], ymm0
	vmovdqu YMMWORD PTR [rsp+232], ymm0
	vmovdqu YMMWORD PTR [rsp+200], ymm0
	vmovdqu YMMWORD PTR [rsp+168], ymm0
	vmovdqu YMMWORD PTR [rsp+136], ymm0
	vmovdqu YMMWORD PTR [rsp+104], ymm0
	vmovdqu YMMWORD PTR [rsp+72], ymm0
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 712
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

vg_ecdsa_p384_sign:
	push rbp
	mov rbp, rsp
	push rbx
	sub rsp, 64
	test byte ptr [rsp], 0
	lea rax, {vg_ecdsa_p384_sign_k}
	mov QWORD PTR [rsp], rax
	mov eax, 8
	mov QWORD PTR [rsp+8], rax
	movabs rax, -1374695839762142861
	mov QWORD PTR [rsp+16], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rsp+24], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rsp+32], rax
	mov rax, -1
	mov QWORD PTR [rsp+40], rax
	mov rax, -1
	mov QWORD PTR [rsp+48], rax
	mov rax, -1
	mov QWORD PTR [rsp+56], rax
	call {vg_ecdsa_rfc6979_sign_q48}
	add rsp, 64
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
	sub rsp, 704
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+688], xmm0
	movdqu XMMWORD PTR [rsp+672], xmm0
	movdqu XMMWORD PTR [rsp+656], xmm0
	movdqu XMMWORD PTR [rsp+640], xmm0
	movdqu XMMWORD PTR [rsp+624], xmm0
	movdqu XMMWORD PTR [rsp+608], xmm0
	movdqu XMMWORD PTR [rsp+592], xmm0
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 704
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
