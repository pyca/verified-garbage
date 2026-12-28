// The functions of `src/internal/vg_ecdsa_p384_verify_tail_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_verify_tail_adx:
	mov esi, 832
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p_adx}
	movabs rax, -8589934591
	mov QWORD PTR [rdi+1696], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+1704], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+1712], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+1720], rax
	mov eax, 1
	mov QWORD PTR [rdi+1728], rax
	xor eax, eax
	mov QWORD PTR [rdi+1736], rax
	movabs rax, 2316802901605165427
	mov QWORD PTR [rdi+1456], rax
	movabs rax, -2580967570294927855
	mov QWORD PTR [rdi+1464], rax
	movabs rax, 633002615215383305
	mov QWORD PTR [rdi+1472], rax
	movabs rax, 5499242126189750188
	mov QWORD PTR [rdi+1480], rax
	movabs rax, -4079331617873953950
	mov QWORD PTR [rdi+1488], rax
	mov rax, -1
	mov QWORD PTR [rdi+1496], rax
	movabs rax, 1374695844057110156
	mov QWORD PTR [rdi+112], rax
	movabs rax, -6348401688401979259
	mov QWORD PTR [rdi+120], rax
	movabs rax, 4079331616924160543
	mov QWORD PTR [rdi+128], rax
	xor eax, eax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov esi, 1696
	mov edx, 1552
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1744
	mov edx, 1696
	mov ecx, 832
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1984
	mov edx, 736
	mov ecx, 1744
	call {vg_p384_sub}
	mov esi, 1696
	mov edx, 1696
	mov ecx, 1456
	call {vg_p384_add}
	mov esi, 1744
	mov edx, 1696
	mov ecx, 832
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1888
	mov edx, 736
	mov ecx, 1744
	call {vg_p384_sub}
	mov rdx, QWORD PTR [rdi+1984]
	or rdx, QWORD PTR [rdi+1992]
	or rdx, QWORD PTR [rdi+2000]
	or rdx, QWORD PTR [rdi+2008]
	or rdx, QWORD PTR [rdi+2016]
	or rdx, QWORD PTR [rdi+2024]
	cmp rdx, 1
	sbb rdx, rdx
	mov rcx, rdx
	mov rdx, QWORD PTR [rdi+1552]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1560]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1568]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1576]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1584]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1592]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov r12, rax
	mov rdx, QWORD PTR [rdi+1888]
	or rdx, QWORD PTR [rdi+1896]
	or rdx, QWORD PTR [rdi+1904]
	or rdx, QWORD PTR [rdi+1912]
	or rdx, QWORD PTR [rdi+1920]
	or rdx, QWORD PTR [rdi+1928]
	cmp rdx, 1
	sbb rdx, rdx
	and rdx, r12
	or rdx, rcx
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
	mov rax, QWORD PTR [rdi+2176]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.p2align 6
