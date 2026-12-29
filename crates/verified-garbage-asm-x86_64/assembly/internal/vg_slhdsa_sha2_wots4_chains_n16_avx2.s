// The functions of `src/internal/vg_slhdsa_sha2_wots4_chains_n16_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_wots4_chains_n16_avx2:
	mov QWORD PTR [rdi+2400], rbx
	mov QWORD PTR [rdi+2408], r12
	mov QWORD PTR [rdi+2416], r13
	mov QWORD PTR [rdi+2424], r14
	mov QWORD PTR [rdi+2432], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, rcx
	mov QWORD PTR [rbx+2448], rdx
	mov r10, r12
	add r10, 0
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3332], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3844], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+3840], eax
	mov eax, 0
	mov DWORD PTR [rbx+3848], eax
	mov eax, 0
	mov DWORD PTR [rbx+3852], eax
	mov r10, r12
	add r10, 1
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3460], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6052], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+6048], eax
	mov eax, 0
	mov DWORD PTR [rbx+6056], eax
	mov eax, 0
	mov DWORD PTR [rbx+6060], eax
	mov r10, r12
	add r10, 2
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3588], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8260], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+8256], eax
	mov eax, 0
	mov DWORD PTR [rbx+8264], eax
	mov eax, 0
	mov DWORD PTR [rbx+8268], eax
	mov r10, r12
	add r10, 3
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3716], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10468], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+10464], eax
	mov eax, 0
	mov DWORD PTR [rbx+10472], eax
	mov eax, 0
	mov DWORD PTR [rbx+10476], eax
	mov r13d, 0
20:
	mov r8, rbx
	add r8, 63
	and r8, -64
	mov rax, QWORD PTR [rbx+3320]
	bswap rax
	movzx ecx, BYTE PTR [rbx+3315]
	shl rcx, 24
	mov rdx, rax
	shr rdx, 40
	or rcx, rdx
	mov DWORD PTR [r8+736], ecx
	mov rdx, rax
	shr rdx, 8
	mov DWORD PTR [r8+740], edx
	shl rax, 24
	or rax, 327680
	mov DWORD PTR [r8+744], eax
	mov r14d, 0
	mov DWORD PTR [r8+748], r14d
	mov DWORD PTR [r8+752], r14d
	mov eax, 32768
	mov DWORD PTR [r8+756], eax
	mov eax, 816
	mov DWORD PTR [r8+760], eax
	mov eax, -1
	mov DWORD PTR [r8+764], eax
	mov eax, DWORD PTR [rbx+3168]
	bswap eax
	mov DWORD PTR [r8], eax
	vpbroadcastd ymm8, DWORD PTR [r8]
	vmovdqu YMMWORD PTR [r8], ymm8
	mov eax, DWORD PTR [rbx+3172]
	bswap eax
	mov DWORD PTR [r8+32], eax
	vpbroadcastd ymm8, DWORD PTR [r8+32]
	vmovdqu YMMWORD PTR [r8+32], ymm8
	mov eax, DWORD PTR [rbx+3176]
	bswap eax
	mov DWORD PTR [r8+64], eax
	vpbroadcastd ymm8, DWORD PTR [r8+64]
	vmovdqu YMMWORD PTR [r8+64], ymm8
	mov eax, DWORD PTR [rbx+3180]
	bswap eax
	mov DWORD PTR [r8+96], eax
	vpbroadcastd ymm8, DWORD PTR [r8+96]
	vmovdqu YMMWORD PTR [r8+96], ymm8
	mov r10d, 0
21:
	mov rax, r10
	and rax, 3
	add rax, r12
	shl rax, 16
	mov DWORD PTR [r8+r10*4+640], eax
	mov rax, r10
	shr rax, 2
	add rax, r13
	movzx ecx, BYTE PTR [rbx+rax*1+30368]
	mov DWORD PTR [r8+r10*4+704], ecx
	shl rax, 16
	mov DWORD PTR [r8+r10*4+672], eax
	add r10, 1
	cmp r10, 8
	jne 21b
22:
	call {vg_slhdsa_sha2_hash_n16_avx2}
	vmovdqu ymm9, YMMWORD PTR [r8+704]
	vpbroadcastd ymm8, DWORD PTR [r8+752]
	vpxor ymm9, ymm9, ymm8
	vpbroadcastd ymm8, DWORD PTR [r8+764]
	vpaddd ymm9, ymm9, ymm8
	vpsrad ymm9, ymm9, 31
	vmovdqu ymm8, YMMWORD PTR [r8+512]
	vpxor ymm0, ymm0, ymm8
	vpand ymm0, ymm0, ymm9
	vpxor ymm8, ymm8, ymm0
	vmovdqu YMMWORD PTR [r8+512], ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+544]
	vpxor ymm1, ymm1, ymm8
	vpand ymm1, ymm1, ymm9
	vpxor ymm8, ymm8, ymm1
	vmovdqu YMMWORD PTR [r8+544], ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+576]
	vpxor ymm2, ymm2, ymm8
	vpand ymm2, ymm2, ymm9
	vpxor ymm8, ymm8, ymm2
	vmovdqu YMMWORD PTR [r8+576], ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+608]
	vpxor ymm3, ymm3, ymm8
	vpand ymm3, ymm3, ymm9
	vpxor ymm8, ymm8, ymm3
	vmovdqu YMMWORD PTR [r8+608], ymm8
	mov eax, DWORD PTR [r8+744]
	and eax, -16777216
	mov DWORD PTR [r8+744], eax
	mov rax, r14
	shl rax, 16
	mov DWORD PTR [r8+748], eax
	add r14, 1
	mov DWORD PTR [r8+752], r14d
	cmp r14, 16
	jne 22b
	mov r10, r13
	add r10, 2
	mov eax, 35
	cmp r10, rax
	cmova r10, rax
23:
	movzx r14d, BYTE PTR [rbx+r13*1+30368]
	mov eax, DWORD PTR [r8+512]
	bswap eax
	mov DWORD PTR [rbx+3344], eax
	mov eax, DWORD PTR [r8+544]
	bswap eax
	mov DWORD PTR [rbx+3348], eax
	mov eax, DWORD PTR [r8+576]
	bswap eax
	mov DWORD PTR [rbx+3352], eax
	mov eax, DWORD PTR [r8+608]
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov eax, DWORD PTR [r8+516]
	bswap eax
	mov DWORD PTR [rbx+3472], eax
	mov eax, DWORD PTR [r8+548]
	bswap eax
	mov DWORD PTR [rbx+3476], eax
	mov eax, DWORD PTR [r8+580]
	bswap eax
	mov DWORD PTR [rbx+3480], eax
	mov eax, DWORD PTR [r8+612]
	bswap eax
	mov DWORD PTR [rbx+3484], eax
	mov eax, DWORD PTR [r8+520]
	bswap eax
	mov DWORD PTR [rbx+3600], eax
	mov eax, DWORD PTR [r8+552]
	bswap eax
	mov DWORD PTR [rbx+3604], eax
	mov eax, DWORD PTR [r8+584]
	bswap eax
	mov DWORD PTR [rbx+3608], eax
	mov eax, DWORD PTR [r8+616]
	bswap eax
	mov DWORD PTR [rbx+3612], eax
	mov eax, DWORD PTR [r8+524]
	bswap eax
	mov DWORD PTR [rbx+3728], eax
	mov eax, DWORD PTR [r8+556]
	bswap eax
	mov DWORD PTR [rbx+3732], eax
	mov eax, DWORD PTR [r8+588]
	bswap eax
	mov DWORD PTR [rbx+3736], eax
	mov eax, DWORD PTR [r8+620]
	bswap eax
	mov DWORD PTR [rbx+3740], eax
	movzx ecx, BYTE PTR [rbx+r13*1+30368]
	mov rdx, r14
	xor rdx, rcx
	mov rsi, r13
	shl rsi, 4
	add rsi, r15
	mov rax, r12
	add rax, 0
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3344]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3352]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, r12
	add rax, 1
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3472]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3480]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, r12
	add rax, 2
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3600]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3608]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, r12
	add rax, 3
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3728]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3736]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov eax, DWORD PTR [r8]
	bswap eax
	mov DWORD PTR [rbx+3344], eax
	mov eax, DWORD PTR [r8+32]
	bswap eax
	mov DWORD PTR [rbx+3348], eax
	mov eax, DWORD PTR [r8+64]
	bswap eax
	mov DWORD PTR [rbx+3352], eax
	mov eax, DWORD PTR [r8+96]
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov eax, DWORD PTR [r8+4]
	bswap eax
	mov DWORD PTR [rbx+3472], eax
	mov eax, DWORD PTR [r8+36]
	bswap eax
	mov DWORD PTR [rbx+3476], eax
	mov eax, DWORD PTR [r8+68]
	bswap eax
	mov DWORD PTR [rbx+3480], eax
	mov eax, DWORD PTR [r8+100]
	bswap eax
	mov DWORD PTR [rbx+3484], eax
	mov eax, DWORD PTR [r8+8]
	bswap eax
	mov DWORD PTR [rbx+3600], eax
	mov eax, DWORD PTR [r8+40]
	bswap eax
	mov DWORD PTR [rbx+3604], eax
	mov eax, DWORD PTR [r8+72]
	bswap eax
	mov DWORD PTR [rbx+3608], eax
	mov eax, DWORD PTR [r8+104]
	bswap eax
	mov DWORD PTR [rbx+3612], eax
	mov eax, DWORD PTR [r8+12]
	bswap eax
	mov DWORD PTR [rbx+3728], eax
	mov eax, DWORD PTR [r8+44]
	bswap eax
	mov DWORD PTR [rbx+3732], eax
	mov eax, DWORD PTR [r8+76]
	bswap eax
	mov DWORD PTR [rbx+3736], eax
	mov eax, DWORD PTR [r8+108]
	bswap eax
	mov DWORD PTR [rbx+3740], eax
	mov rdx, r13
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3344]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3352]
	mov QWORD PTR [rdx+3864], rax
	mov rax, QWORD PTR [rbx+3472]
	mov QWORD PTR [rdx+6064], rax
	mov rax, QWORD PTR [rbx+3480]
	mov QWORD PTR [rdx+6072], rax
	mov rax, QWORD PTR [rbx+3600]
	mov QWORD PTR [rdx+8272], rax
	mov rax, QWORD PTR [rbx+3608]
	mov QWORD PTR [rdx+8280], rax
	mov rax, QWORD PTR [rbx+3728]
	mov QWORD PTR [rdx+10480], rax
	mov rax, QWORD PTR [rbx+3736]
	mov QWORD PTR [rdx+10488], rax
	add r8, 16
	add r13, 1
	cmp r13, r10
	jne 23b
	vzeroupper
	cmp r13, 35
	jne 20b
	ret
	.p2align 6
