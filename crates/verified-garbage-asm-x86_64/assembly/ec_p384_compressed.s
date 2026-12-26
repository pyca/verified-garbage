// The functions of `src/ec_p384_compressed.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p384_compress_public_key:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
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
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_ec_p384_decompress_public_key:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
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
	mov r12, rsi
	mov esi, 1696
	mov edx, 1648
	mov ecx, 1936
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2032
	mov edx, 1696
	mov ecx, 1696
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 2032
	mov ecx, 1696
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2032
	mov edx, 352
	mov ecx, 1696
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+2080]
	mov r9, QWORD PTR [rdi+2088]
	mov r10, QWORD PTR [rdi+2096]
	mov r11, QWORD PTR [rdi+2104]
	mov r12, QWORD PTR [rdi+2112]
	mov r13, QWORD PTR [rdi+2120]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+2032]
	adc r9, QWORD PTR [rdi+2040]
	adc r10, QWORD PTR [rdi+2048]
	adc r11, QWORD PTR [rdi+2056]
	adc r12, QWORD PTR [rdi+2064]
	adc r13, QWORD PTR [rdi+2072]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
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
	mov QWORD PTR [rdi+1888], r8
	mov QWORD PTR [rdi+1896], r9
	mov QWORD PTR [rdi+1904], r10
	mov QWORD PTR [rdi+1912], r11
	mov QWORD PTR [rdi+1920], r12
	mov QWORD PTR [rdi+1928], r13
	mov r8, QWORD PTR [rdi+1888]
	mov r9, QWORD PTR [rdi+1896]
	mov r10, QWORD PTR [rdi+1904]
	mov r11, QWORD PTR [rdi+1912]
	mov r12, QWORD PTR [rdi+1920]
	mov r13, QWORD PTR [rdi+1928]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1984]
	adc r9, QWORD PTR [rdi+1992]
	adc r10, QWORD PTR [rdi+2000]
	adc r11, QWORD PTR [rdi+2008]
	adc r12, QWORD PTR [rdi+2016]
	adc r13, QWORD PTR [rdi+2024]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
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
	mov QWORD PTR [rdi+2080], r8
	mov QWORD PTR [rdi+2088], r9
	mov QWORD PTR [rdi+2096], r10
	mov QWORD PTR [rdi+2104], r11
	mov QWORD PTR [rdi+2112], r12
	mov QWORD PTR [rdi+2120], r13
	mov eax, 1073741824
	mov QWORD PTR [rdi+640], rax
	movabs rax, -4611686019501129728
	mov QWORD PTR [rdi+648], rax
	mov rax, -1
	mov QWORD PTR [rdi+656], rax
	mov QWORD PTR [rdi+664], rax
	mov QWORD PTR [rdi+672], rax
	movabs rax, 4611686018427387903
	mov QWORD PTR [rdi+680], rax
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+640]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3008], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3009], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3010], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3011], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3012], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3013], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3014], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3015], dl
	add rbx, 1
	cmp rbx, 48
	jne 20b
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+1496], rax
	mov ebx, 384
21:
	sub rbx, 1
	mov rcx, QWORD PTR [rdi+1456]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor esi, esi
	mov rax, QWORD PTR [rdi+1464]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1472]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1480]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1488]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1496]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov r13, rsi
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+1464]
	xor esi, esi
	mov rax, QWORD PTR [rdi+1472]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1480]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1488]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1496]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov r14, rsi
	mov rcx, QWORD PTR [rdi+1472]
	xor esi, esi
	mov rax, QWORD PTR [rdi+1480]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1488]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1496]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov r15, rsi
	mov rcx, QWORD PTR [rdi+1480]
	xor esi, esi
	mov rax, QWORD PTR [rdi+1488]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1496]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	mov r8, rsi
	mov rcx, QWORD PTR [rdi+1488]
	xor esi, esi
	mov rax, QWORD PTR [rdi+1496]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov r9, rsi
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+1456]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rdi+1464]
	mul rax
	add rax, rsi
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rdi+1472]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rdi+1480]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rdi+1488]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rdi+1496]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov esi, 0
	adc rsi, 0
	mov QWORD PTR [rdi+1456], r13
	mov QWORD PTR [rdi+1464], r14
	mov QWORD PTR [rdi+1472], r15
	mov QWORD PTR [rdi+1480], r8
	mov QWORD PTR [rdi+1488], r9
	mov QWORD PTR [rdi+1496], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rsi
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rsi
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rsi
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rsi
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rsi
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rsi
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1456]
	adc r14, QWORD PTR [rdi+1464]
	adc r15, QWORD PTR [rdi+1472]
	adc r10, QWORD PTR [rdi+1480]
	adc r11, QWORD PTR [rdi+1488]
	adc r12, QWORD PTR [rdi+1496]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r8, rax
	shl r8, 1
	add r13, rcx
	adc r14, rdx
	adc r15, r8
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1456], r13
	mov QWORD PTR [rdi+1464], r14
	mov QWORD PTR [rdi+1472], r15
	mov QWORD PTR [rdi+1480], r10
	mov QWORD PTR [rdi+1488], r11
	mov QWORD PTR [rdi+1496], r12
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+1456]
	xor esi, esi
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2112]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2120]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r14, rsi
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rsi
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1464]
	xor esi, esi
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2112]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2120]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	add r15, rsi
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rsi
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1472]
	xor esi, esi
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2112]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2120]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rsi
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1480]
	xor esi, esi
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2112]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2120]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rsi
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+1488]
	xor esi, esi
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2112]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2120]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	add r10, rsi
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rsi
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+1496]
	xor esi, esi
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2112]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+2120]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	add r11, rsi
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rsi
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r12, rax
	shl r12, 1
	add r14, rcx
	adc r15, rdx
	adc r8, r12
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1504], r14
	mov QWORD PTR [rdi+1512], r15
	mov QWORD PTR [rdi+1520], r8
	mov QWORD PTR [rdi+1528], r9
	mov QWORD PTR [rdi+1536], r10
	mov QWORD PTR [rdi+1544], r11
	movzx eax, BYTE PTR [rdi+rbx*1+3008]
	xor ecx, ecx
	sub rcx, rax
	mov rax, QWORD PTR [rdi+1456]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1464]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+1472]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1480]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+1488]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+1496]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1496], rax
	test rbx, rbx
	jne 21b
	mov r12, rsi
	mov esi, 1792
	mov edx, 1456
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov rsi, r12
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
	mov r12, rsi
	mov esi, 1744
	mov edx, 1792
	mov ecx, 1936
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2032
	mov edx, 1744
	mov ecx, 1744
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+2032]
	mov r9, QWORD PTR [rdi+2040]
	mov r10, QWORD PTR [rdi+2048]
	mov r11, QWORD PTR [rdi+2056]
	mov r12, QWORD PTR [rdi+2064]
	mov r13, QWORD PTR [rdi+2072]
	sub r8, QWORD PTR [rdi+2080]
	sbb r9, QWORD PTR [rdi+2088]
	sbb r10, QWORD PTR [rdi+2096]
	sbb r11, QWORD PTR [rdi+2104]
	sbb r12, QWORD PTR [rdi+2112]
	sbb r13, QWORD PTR [rdi+2120]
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
	mov QWORD PTR [rdi+1888], r8
	mov QWORD PTR [rdi+1896], r9
	mov QWORD PTR [rdi+1904], r10
	mov QWORD PTR [rdi+1912], r11
	mov QWORD PTR [rdi+1920], r12
	mov QWORD PTR [rdi+1928], r13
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
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_ec_p384_compress_public_key_adx:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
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
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_ec_p384_decompress_public_key_adx:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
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
	mov r12, rsi
	mov esi, 1696
	mov edx, 1648
	mov ecx, 1936
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2032
	mov edx, 1696
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 2032
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2032
	mov edx, 352
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+2080]
	mov r9, QWORD PTR [rdi+2088]
	mov r10, QWORD PTR [rdi+2096]
	mov r11, QWORD PTR [rdi+2104]
	mov r12, QWORD PTR [rdi+2112]
	mov r13, QWORD PTR [rdi+2120]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+2032]
	adc r9, QWORD PTR [rdi+2040]
	adc r10, QWORD PTR [rdi+2048]
	adc r11, QWORD PTR [rdi+2056]
	adc r12, QWORD PTR [rdi+2064]
	adc r13, QWORD PTR [rdi+2072]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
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
	mov QWORD PTR [rdi+1888], r8
	mov QWORD PTR [rdi+1896], r9
	mov QWORD PTR [rdi+1904], r10
	mov QWORD PTR [rdi+1912], r11
	mov QWORD PTR [rdi+1920], r12
	mov QWORD PTR [rdi+1928], r13
	mov r8, QWORD PTR [rdi+1888]
	mov r9, QWORD PTR [rdi+1896]
	mov r10, QWORD PTR [rdi+1904]
	mov r11, QWORD PTR [rdi+1912]
	mov r12, QWORD PTR [rdi+1920]
	mov r13, QWORD PTR [rdi+1928]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1984]
	adc r9, QWORD PTR [rdi+1992]
	adc r10, QWORD PTR [rdi+2000]
	adc r11, QWORD PTR [rdi+2008]
	adc r12, QWORD PTR [rdi+2016]
	adc r13, QWORD PTR [rdi+2024]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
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
	mov QWORD PTR [rdi+2080], r8
	mov QWORD PTR [rdi+2088], r9
	mov QWORD PTR [rdi+2096], r10
	mov QWORD PTR [rdi+2104], r11
	mov QWORD PTR [rdi+2112], r12
	mov QWORD PTR [rdi+2120], r13
	mov eax, 1073741824
	mov QWORD PTR [rdi+640], rax
	movabs rax, -4611686019501129728
	mov QWORD PTR [rdi+648], rax
	mov rax, -1
	mov QWORD PTR [rdi+656], rax
	mov QWORD PTR [rdi+664], rax
	mov QWORD PTR [rdi+672], rax
	movabs rax, 4611686018427387903
	mov QWORD PTR [rdi+680], rax
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+640]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3008], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3009], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3010], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3011], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3012], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3013], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3014], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3015], dl
	add rbx, 1
	cmp rbx, 48
	jne 20b
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+1496], rax
	mov ebx, 384
21:
	sub rbx, 1
	mov rdx, QWORD PTR [rdi+1456]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+1464]
	mulx r10, rax, QWORD PTR [rdi+1472]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1480]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1488]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1496]
	adcx r12, rax
	adcx r13, rsi
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rdx, QWORD PTR [rdi+1464]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+1472]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1480]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1488]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+1496]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+1472]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+1480]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1488]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+1496]
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov rdx, QWORD PTR [rdi+1480]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+1488]
	adox r14, rax
	adcx r15, rcx
	mulx r8, rax, QWORD PTR [rdi+1496]
	adox r15, rax
	adcx r8, rsi
	adox r8, rsi
	mov rdx, QWORD PTR [rdi+1488]
	xor esi, esi
	mulx r9, rax, QWORD PTR [rdi+1496]
	adox r8, rax
	adcx r9, rsi
	adox r9, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+1456]
	mulx rcx, rax, rdx
	adcx rsi, rsi
	adox rsi, rax
	mov QWORD PTR [rdi+4048], rsi
	mov rdx, QWORD PTR [rdi+4056]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4056], rdx
	mov rdx, QWORD PTR [rdi+1464]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4064]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4064], rdx
	adcx r10, r10
	adox r10, rcx
	mov rdx, QWORD PTR [rdi+1472]
	mulx rcx, rax, rdx
	adcx r11, r11
	adox r11, rax
	adcx r12, r12
	adox r12, rcx
	mov rdx, QWORD PTR [rdi+1480]
	mulx rcx, rax, rdx
	adcx r13, r13
	adox r13, rax
	adcx r14, r14
	adox r14, rcx
	mov rdx, QWORD PTR [rdi+1488]
	mulx rcx, rax, rdx
	adcx r15, r15
	adox r15, rax
	adcx r8, r8
	adox r8, rcx
	mov rdx, QWORD PTR [rdi+1496]
	mulx rcx, rax, rdx
	adcx r9, r9
	adox r9, rax
	mov edx, 0
	adcx rcx, rdx
	adox rcx, rdx
	mov QWORD PTR [rdi+1456], r13
	mov QWORD PTR [rdi+1464], r14
	mov QWORD PTR [rdi+1472], r15
	mov QWORD PTR [rdi+1480], r8
	mov QWORD PTR [rdi+1488], r9
	mov QWORD PTR [rdi+1496], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor esi, esi
	add rax, r13
	adc rcx, rdx
	adc rsi, rsi
	sub r14, rax
	sbb r15, rcx
	sbb r10, rsi
	sbb r11, 0
	sbb r12, 0
	mov r13, rdx
	sbb r13, 0
	movabs rdx, 4294967297
	imul rdx, r14
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r14, rcx
	xor esi, esi
	add rax, r14
	adc rcx, rdx
	adc rsi, rsi
	sub r15, rax
	sbb r10, rcx
	sbb r11, rsi
	sbb r12, 0
	sbb r13, 0
	mov r14, rdx
	sbb r14, 0
	movabs rdx, 4294967297
	imul rdx, r15
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r15, rcx
	xor esi, esi
	add rax, r15
	adc rcx, rdx
	adc rsi, rsi
	sub r10, rax
	sbb r11, rcx
	sbb r12, rsi
	sbb r13, 0
	sbb r14, 0
	mov r15, rdx
	sbb r15, 0
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor esi, esi
	add rax, r10
	adc rcx, rdx
	adc rsi, rsi
	sub r11, rax
	sbb r12, rcx
	sbb r13, rsi
	sbb r14, 0
	sbb r15, 0
	mov r10, rdx
	sbb r10, 0
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor esi, esi
	add rax, r11
	adc rcx, rdx
	adc rsi, rsi
	sub r12, rax
	sbb r13, rcx
	sbb r14, rsi
	sbb r15, 0
	sbb r10, 0
	mov r11, rdx
	sbb r11, 0
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor esi, esi
	add rax, r12
	adc rcx, rdx
	adc rsi, rsi
	sub r13, rax
	sbb r14, rcx
	sbb r15, rsi
	sbb r10, 0
	sbb r11, 0
	mov r12, rdx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1456]
	adc r14, QWORD PTR [rdi+1464]
	adc r15, QWORD PTR [rdi+1472]
	adc r10, QWORD PTR [rdi+1480]
	adc r11, QWORD PTR [rdi+1488]
	adc r12, QWORD PTR [rdi+1496]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r8, rax
	shl r8, 1
	add r13, rcx
	adc r14, rdx
	adc r15, r8
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1456], r13
	mov QWORD PTR [rdi+1464], r14
	mov QWORD PTR [rdi+1472], r15
	mov QWORD PTR [rdi+1480], r10
	mov QWORD PTR [rdi+1488], r11
	mov QWORD PTR [rdi+1496], r12
	mov rdx, QWORD PTR [rdi+1456]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+2080]
	mulx r10, rax, QWORD PTR [rdi+2088]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+2096]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+2104]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+2112]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+2120]
	adcx r13, rax
	adcx r14, rsi
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor esi, esi
	add rax, r8
	adc rcx, rdx
	adc rsi, rsi
	sub r9, rax
	sbb r10, rcx
	sbb r11, rsi
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rdi+1464]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+2080]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+2088]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+2096]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+2104]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+2112]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+2120]
	adox r14, rax
	adcx r15, rcx
	adox r15, rsi
	adcx r8, rsi
	adox r8, rsi
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor esi, esi
	add rax, r9
	adc rcx, rdx
	adc rsi, rsi
	sub r10, rax
	sbb r11, rcx
	sbb r12, rsi
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rdi+1472]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+2080]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+2088]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+2096]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+2104]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+2112]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+2120]
	adox r15, rax
	adcx r8, rcx
	adox r8, rsi
	adcx r9, rsi
	adox r9, rsi
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor esi, esi
	add rax, r10
	adc rcx, rdx
	adc rsi, rsi
	sub r11, rax
	sbb r12, rcx
	sbb r13, rsi
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rdi+1480]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+2080]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+2088]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+2096]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+2104]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+2112]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+2120]
	adox r8, rax
	adcx r9, rcx
	adox r9, rsi
	adcx r10, rsi
	adox r10, rsi
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor esi, esi
	add rax, r11
	adc rcx, rdx
	adc rsi, rsi
	sub r12, rax
	sbb r13, rcx
	sbb r14, rsi
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rdi+1488]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+2080]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+2088]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+2096]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+2104]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+2112]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+2120]
	adox r9, rax
	adcx r10, rcx
	adox r10, rsi
	adcx r11, rsi
	adox r11, rsi
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor esi, esi
	add rax, r12
	adc rcx, rdx
	adc rsi, rsi
	sub r13, rax
	sbb r14, rcx
	sbb r15, rsi
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rdi+1496]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+2080]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+2088]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+2096]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+2104]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+2112]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+2120]
	adox r10, rax
	adcx r11, rcx
	adox r11, rsi
	adcx r12, rsi
	adox r12, rsi
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor esi, esi
	add rax, r13
	adc rcx, rdx
	adc rsi, rsi
	sub r14, rax
	sbb r15, rcx
	sbb r8, rsi
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r12, rax
	shl r12, 1
	add r14, rcx
	adc r15, rdx
	adc r8, r12
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1504], r14
	mov QWORD PTR [rdi+1512], r15
	mov QWORD PTR [rdi+1520], r8
	mov QWORD PTR [rdi+1528], r9
	mov QWORD PTR [rdi+1536], r10
	mov QWORD PTR [rdi+1544], r11
	movzx eax, BYTE PTR [rdi+rbx*1+3008]
	xor ecx, ecx
	sub rcx, rax
	mov rax, QWORD PTR [rdi+1456]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1464]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+1472]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1480]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+1488]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+1496]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1496], rax
	test rbx, rbx
	jne 21b
	mov r12, rsi
	mov esi, 1792
	mov edx, 1456
	mov ecx, 256
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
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
	mov r12, rsi
	mov esi, 1744
	mov edx, 1792
	mov ecx, 1936
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2032
	mov edx, 1744
	mov ecx, 1744
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+2032]
	mov r9, QWORD PTR [rdi+2040]
	mov r10, QWORD PTR [rdi+2048]
	mov r11, QWORD PTR [rdi+2056]
	mov r12, QWORD PTR [rdi+2064]
	mov r13, QWORD PTR [rdi+2072]
	sub r8, QWORD PTR [rdi+2080]
	sbb r9, QWORD PTR [rdi+2088]
	sbb r10, QWORD PTR [rdi+2096]
	sbb r11, QWORD PTR [rdi+2104]
	sbb r12, QWORD PTR [rdi+2112]
	sbb r13, QWORD PTR [rdi+2120]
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
	mov QWORD PTR [rdi+1888], r8
	mov QWORD PTR [rdi+1896], r9
	mov QWORD PTR [rdi+1904], r10
	mov QWORD PTR [rdi+1912], r11
	mov QWORD PTR [rdi+1920], r12
	mov QWORD PTR [rdi+1928], r13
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
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6
