// The functions of `src/internal/vg_slhdsa_fors_256s_s128.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_fors_256s_s128:
	mov QWORD PTR [rdi+2656], rbx
	mov QWORD PTR [rdi+2664], r12
	mov QWORD PTR [rdi+2672], r13
	mov QWORD PTR [rdi+2680], r14
	mov QWORD PTR [rdi+2688], r15
	mov rbx, rdi
	mov r14, rsi
	mov r12, rdx
	mov r15, rdi
	add r15, 30496
	mov esi, 0
	mov r8d, 0
20:
	mov rdx, rsi
	shr rdx, 3
	movzx eax, BYTE PTR [rbx+rdx*1+30304]
	shl rax, 16
	movzx ecx, BYTE PTR [rbx+rdx*1+30305]
	shl rcx, 8
	or rax, rcx
	movzx ecx, BYTE PTR [rbx+rdx*1+30306]
	or rax, rcx
	mov rcx, rsi
	and rcx, 7
	xor rcx, 7
	add rcx, 3
	shr rax, cl
	and rax, 16383
	mov QWORD PTR [rbx+r8*8+31328], rax
	add rsi, 14
	add r8, 1
	cmp r8, 22
	jne 20b
	mov eax, 0
	mov QWORD PTR [rbx+2704], rax
	mov QWORD PTR [rbx+2736], rax
	mov QWORD PTR [rbx+2712], r14
21:
	mov rax, QWORD PTR [rbx+2704]
	mov r13, QWORD PTR [rbx+rax*8+31328]
	mov rsi, QWORD PTR [rbx+2712]
	mov eax, 0
	mov QWORD PTR [rbx+2720], rax
	mov ecx, 480
22:
	sub rcx, 8
	mov QWORD PTR [rsi+rcx*1], rax
	jne 22b
23:
	call QWORD PTR [rsp+144]
	mov r10, QWORD PTR [rbx+2712]
	add r10, 32
	mov rcx, QWORD PTR [rbx+2736]
	add rcx, QWORD PTR [rbx+2720]
	mov rax, QWORD PTR [rbx+2720]
	mov QWORD PTR [rbx+3000], rax
	mov rax, rcx
	mov QWORD PTR [rbx+3008], rax
	mov rax, 3
	mov QWORD PTR [rbx+3016], rax
	mov rax, r12
	mov QWORD PTR [rbx+3024], rax
	mov rdi, rbx
	mov rsi, rbx
	add rsi, 12640
	mov edx, 512
	mov ecx, 0
	mov r8, r10
	mov r9, r13
	call {vg_slhdsa_levels_n32_s136}
	mov rdx, QWORD PTR [rbx+2720]
	shr rdx, 9
	shl rdx, 5
	add rdx, rbx
	mov rax, QWORD PTR [rbx+12640]
	mov QWORD PTR [rdx+29280], rax
	mov rax, QWORD PTR [rbx+12648]
	mov QWORD PTR [rdx+29288], rax
	mov rax, QWORD PTR [rbx+12656]
	mov QWORD PTR [rdx+29296], rax
	mov rax, QWORD PTR [rbx+12664]
	mov QWORD PTR [rdx+29304], rax
	mov rax, QWORD PTR [rbx+2720]
	add rax, 512
	mov QWORD PTR [rbx+2720], rax
	cmp rax, 16384
	jne 23b
	mov r10, QWORD PTR [rbx+2712]
	add r10, 320
	mov rax, 0
	mov QWORD PTR [rbx+3000], rax
	mov rax, QWORD PTR [rbx+2736]
	mov QWORD PTR [rbx+3008], rax
	mov rax, 3
	mov QWORD PTR [rbx+3016], rax
	mov rax, r12
	mov QWORD PTR [rbx+3024], rax
	mov rdi, rbx
	mov rsi, rbx
	add rsi, 29280
	mov edx, 32
	mov ecx, 9
	mov r8, r10
	mov r9, r13
	call {vg_slhdsa_levels_n32_s136}
	mov rdx, QWORD PTR [rbx+2704]
	shl rdx, 5
	add rdx, rbx
	mov rax, QWORD PTR [rbx+29280]
	mov QWORD PTR [rdx+3872], rax
	mov rax, QWORD PTR [rbx+29288]
	mov QWORD PTR [rdx+3880], rax
	mov rax, QWORD PTR [rbx+29296]
	mov QWORD PTR [rdx+3888], rax
	mov rax, QWORD PTR [rbx+29304]
	mov QWORD PTR [rdx+3896], rax
	mov rax, QWORD PTR [rbx+2712]
	add rax, 480
	mov QWORD PTR [rbx+2712], rax
	mov rax, QWORD PTR [rbx+2736]
	add rax, 16384
	mov QWORD PTR [rbx+2736], rax
	mov rax, QWORD PTR [rbx+2704]
	add rax, 1
	mov QWORD PTR [rbx+2704], rax
	cmp rax, 22
	jne 21b
	mov eax, 67108864
	mov DWORD PTR [rbx+3856], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3860], eax
	mov eax, 0
	mov DWORD PTR [rbx+3864], eax
	mov eax, 0
	mov DWORD PTR [rbx+3868], eax
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 768
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+3872]
	mov QWORD PTR [r15], rax
	mov rax, QWORD PTR [rbx+3880]
	mov QWORD PTR [r15+8], rax
	mov rax, QWORD PTR [rbx+3888]
	mov QWORD PTR [r15+16], rax
	mov rax, QWORD PTR [rbx+3896]
	mov QWORD PTR [r15+24], rax
	mov r15, QWORD PTR [rbx+2688]
	mov r14, QWORD PTR [rbx+2680]
	mov r13, QWORD PTR [rbx+2672]
	mov r12, QWORD PTR [rbx+2664]
	mov rbx, QWORD PTR [rbx+2656]
	ret
	.p2align 6
