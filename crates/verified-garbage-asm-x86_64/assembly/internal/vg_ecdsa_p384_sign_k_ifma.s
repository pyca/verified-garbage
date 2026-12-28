// The functions of `src/internal/vg_ecdsa_p384_sign_k_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_sign_k_ifma:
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
	movabs rax, -4503599626846208
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 4503599627894783
	mov QWORD PTR [rdi+1512], rax
	movabs rax, -4503599627370496
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 4503599627894783
	mov QWORD PTR [rdi+1528], rax
	mov eax, 524288
	mov QWORD PTR [rdi+1536], rax
	xor eax, eax
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6_ifma}
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p_adx}
	mov r8, QWORD PTR [rdi+1744]
	mov r9, QWORD PTR [rdi+1752]
	mov r10, QWORD PTR [rdi+1760]
	mov r11, QWORD PTR [rdi+1768]
	mov r12, QWORD PTR [rdi+1776]
	mov r13, QWORD PTR [rdi+1784]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+208]
	adc r9, QWORD PTR [rdi+216]
	adc r10, QWORD PTR [rdi+224]
	adc r11, QWORD PTR [rdi+232]
	adc r12, QWORD PTR [rdi+240]
	adc r13, QWORD PTR [rdi+248]
	adc r14, 0
	mov QWORD PTR [rdi+4048], r8
	mov QWORD PTR [rdi+4056], r9
	mov QWORD PTR [rdi+4064], r10
	mov QWORD PTR [rdi+4072], r11
	mov QWORD PTR [rdi+4080], r12
	mov QWORD PTR [rdi+4088], r13
	sub r8, QWORD PTR [rdi+112]
	sbb r9, QWORD PTR [rdi+120]
	sbb r10, QWORD PTR [rdi+128]
	sbb r11, QWORD PTR [rdi+136]
	sbb r12, QWORD PTR [rdi+144]
	sbb r13, QWORD PTR [rdi+152]
	sbb r14, 0
	cmovb r8, QWORD PTR [rdi+4048]
	cmovb r9, QWORD PTR [rdi+4056]
	cmovb r10, QWORD PTR [rdi+4064]
	cmovb r11, QWORD PTR [rdi+4072]
	cmovb r12, QWORD PTR [rdi+4080]
	cmovb r13, QWORD PTR [rdi+4088]
	mov QWORD PTR [rdi+1792], r8
	mov QWORD PTR [rdi+1800], r9
	mov QWORD PTR [rdi+1808], r10
	mov QWORD PTR [rdi+1816], r11
	mov QWORD PTR [rdi+1824], r12
	mov QWORD PTR [rdi+1832], r13
	mov esi, 1840
	mov edx, 1552
	mov ecx, 544
	call {vg_p384_mul_mod_n_adx}
	call {vg_ecdsa_p384_sign_checks}
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+1840]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+1848]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+1856]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+1864]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+1872]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1880]
	mov QWORD PTR [rdi+968], rax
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
	mov esi, 1888
	mov edx, 1792
	mov ecx, 544
	call {vg_p384_mul_mod_n_adx}
	mov esi, 1936
	mov edx, 1600
	mov ecx, 544
	call {vg_p384_mul_mod_n_adx}
	mov esi, 1984
	mov edx, 1648
	mov ecx, 544
	call {vg_p384_mul_mod_n_adx}
	mov esi, 2032
	mov edx, 1888
	mov ecx, 1936
	call {vg_p384_mul_mod_n_adx}
	mov r8, QWORD PTR [rdi+2032]
	mov r9, QWORD PTR [rdi+2040]
	mov r10, QWORD PTR [rdi+2048]
	mov r11, QWORD PTR [rdi+2056]
	mov r12, QWORD PTR [rdi+2064]
	mov r13, QWORD PTR [rdi+2072]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1984]
	adc r9, QWORD PTR [rdi+1992]
	adc r10, QWORD PTR [rdi+2000]
	adc r11, QWORD PTR [rdi+2008]
	adc r12, QWORD PTR [rdi+2016]
	adc r13, QWORD PTR [rdi+2024]
	adc r14, 0
	mov QWORD PTR [rdi+4048], r8
	mov QWORD PTR [rdi+4056], r9
	mov QWORD PTR [rdi+4064], r10
	mov QWORD PTR [rdi+4072], r11
	mov QWORD PTR [rdi+4080], r12
	mov QWORD PTR [rdi+4088], r13
	sub r8, QWORD PTR [rdi+112]
	sbb r9, QWORD PTR [rdi+120]
	sbb r10, QWORD PTR [rdi+128]
	sbb r11, QWORD PTR [rdi+136]
	sbb r12, QWORD PTR [rdi+144]
	sbb r13, QWORD PTR [rdi+152]
	sbb r14, 0
	cmovb r8, QWORD PTR [rdi+4048]
	cmovb r9, QWORD PTR [rdi+4056]
	cmovb r10, QWORD PTR [rdi+4064]
	cmovb r11, QWORD PTR [rdi+4072]
	cmovb r12, QWORD PTR [rdi+4080]
	cmovb r13, QWORD PTR [rdi+4088]
	mov QWORD PTR [rdi+2032], r8
	mov QWORD PTR [rdi+2040], r9
	mov QWORD PTR [rdi+2048], r10
	mov QWORD PTR [rdi+2056], r11
	mov QWORD PTR [rdi+2064], r12
	mov QWORD PTR [rdi+2072], r13
	mov esi, 2080
	mov edx, 1456
	mov ecx, 2032
	call {vg_p384_mul_mod_n_adx}
	mov esi, 2128
	mov edx, 2080
	mov ecx, 256
	call {vg_p384_mul_mod_n_adx}
	call {vg_ecdsa_p384_sign_finish}
	ret
	.p2align 6
