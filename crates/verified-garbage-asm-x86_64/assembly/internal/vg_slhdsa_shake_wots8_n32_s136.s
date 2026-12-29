// The functions of `src/internal/vg_slhdsa_shake_wots8_n32_s136.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_wots8_n32_s136:
	mov QWORD PTR [rdi+2400], rbx
	mov QWORD PTR [rdi+2408], r12
	mov QWORD PTR [rdi+2416], r13
	mov QWORD PTR [rdi+2424], r14
	mov QWORD PTR [rdi+2432], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, rcx
	mov QWORD PTR [rbx+2448], rdx
	mov r13d, 0
	mov r11, rbx
	mov r10, rbx
	mov r9, r12
20:
	mov eax, r9d
	bswap eax
	mov DWORD PTR [r11+3348], eax
	mov eax, r9d
	bswap eax
	mov DWORD PTR [r10+3860], eax
	mov eax, 16777216
	mov DWORD PTR [r10+3856], eax
	mov eax, 0
	mov DWORD PTR [r10+3864], eax
	mov eax, 0
	mov DWORD PTR [r10+3868], eax
	add r11, 128
	add r10, 2208
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 20b
21:
	mov rax, r12
	add rax, 0
	bswap rax
	mov QWORD PTR [rbx+2368], rax
	mov rax, r12
	add rax, 1
	bswap rax
	mov QWORD PTR [rbx+2376], rax
	mov rax, r12
	add rax, 2
	bswap rax
	mov QWORD PTR [rbx+2384], rax
	mov rax, r12
	add rax, 3
	bswap rax
	mov QWORD PTR [rbx+2392], rax
	vpbroadcastq ymm0, QWORD PTR [rbx+3168]
	vmovdqu YMMWORD PTR [rbx], ymm0
	vmovdqu YMMWORD PTR [rbx+800], ymm0
	vpbroadcastq ymm0, QWORD PTR [rbx+3176]
	vmovdqu YMMWORD PTR [rbx+32], ymm0
	vmovdqu YMMWORD PTR [rbx+832], ymm0
	vpbroadcastq ymm0, QWORD PTR [rbx+3184]
	vmovdqu YMMWORD PTR [rbx+64], ymm0
	vmovdqu YMMWORD PTR [rbx+864], ymm0
	vpbroadcastq ymm0, QWORD PTR [rbx+3192]
	vmovdqu YMMWORD PTR [rbx+96], ymm0
	vmovdqu YMMWORD PTR [rbx+896], ymm0
	mov r9d, 83886080
	mov r10d, 0
	mov r14d, 0
22:
	vmovdqu ymm0, YMMWORD PTR [rbx]
	vmovdqu YMMWORD PTR [rbx+256], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+32]
	vmovdqu YMMWORD PTR [rbx+288], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+64]
	vmovdqu YMMWORD PTR [rbx+320], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+96]
	vmovdqu YMMWORD PTR [rbx+352], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+800]
	vmovdqu YMMWORD PTR [rbx+1056], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+832]
	vmovdqu YMMWORD PTR [rbx+1088], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+864]
	vmovdqu YMMWORD PTR [rbx+1120], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+896]
	vmovdqu YMMWORD PTR [rbx+1152], ymm0
	vpbroadcastq ymm0, QWORD PTR [rbx+3296]
	vmovdqu YMMWORD PTR [rbx], ymm0
	vmovdqu YMMWORD PTR [rbx+800], ymm0
	vpbroadcastq ymm0, QWORD PTR [rbx+3304]
	vmovdqu YMMWORD PTR [rbx+32], ymm0
	vmovdqu YMMWORD PTR [rbx+832], ymm0
	vpbroadcastq ymm0, QWORD PTR [rbx+3312]
	vmovdqu YMMWORD PTR [rbx+64], ymm0
	vmovdqu YMMWORD PTR [rbx+864], ymm0
	vpbroadcastq ymm0, QWORD PTR [rbx+3320]
	vmovdqu YMMWORD PTR [rbx+96], ymm0
	vmovdqu YMMWORD PTR [rbx+896], ymm0
	vpbroadcastq ymm0, QWORD PTR [rbx+3328]
	vmovdqu YMMWORD PTR [rbx+128], ymm0
	vmovdqu YMMWORD PTR [rbx+928], ymm0
	vpbroadcastq ymm0, QWORD PTR [rbx+3336]
	vmovdqu YMMWORD PTR [rbx+160], ymm0
	vmovdqu YMMWORD PTR [rbx+960], ymm0
	vmovq xmm0, r9
	vpbroadcastq ymm0, xmm0
	vpxor ymm0, ymm0, YMMWORD PTR [rbx+2368]
	vmovdqu YMMWORD PTR [rbx+192], ymm0
	vmovdqu YMMWORD PTR [rbx+992], ymm0
	mov rax, r13
	add rax, 0
	shl rax, 24
	or rax, r10
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+224], ymm0
	mov rax, r13
	add rax, 1
	shl rax, 24
	or rax, r10
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1024], ymm0
	mov eax, 31
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+384], ymm0
	vmovdqu YMMWORD PTR [rbx+1184], ymm0
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+416], ymm0
	vmovdqu YMMWORD PTR [rbx+1216], ymm0
	vmovdqu YMMWORD PTR [rbx+448], ymm0
	vmovdqu YMMWORD PTR [rbx+1248], ymm0
	vmovdqu YMMWORD PTR [rbx+480], ymm0
	vmovdqu YMMWORD PTR [rbx+1280], ymm0
	vmovdqu YMMWORD PTR [rbx+544], ymm0
	vmovdqu YMMWORD PTR [rbx+1344], ymm0
	vmovdqu YMMWORD PTR [rbx+576], ymm0
	vmovdqu YMMWORD PTR [rbx+1376], ymm0
	vmovdqu YMMWORD PTR [rbx+608], ymm0
	vmovdqu YMMWORD PTR [rbx+1408], ymm0
	vmovdqu YMMWORD PTR [rbx+640], ymm0
	vmovdqu YMMWORD PTR [rbx+1440], ymm0
	vmovdqu YMMWORD PTR [rbx+672], ymm0
	vmovdqu YMMWORD PTR [rbx+1472], ymm0
	vmovdqu YMMWORD PTR [rbx+704], ymm0
	vmovdqu YMMWORD PTR [rbx+1504], ymm0
	vmovdqu YMMWORD PTR [rbx+736], ymm0
	vmovdqu YMMWORD PTR [rbx+1536], ymm0
	vmovdqu YMMWORD PTR [rbx+768], ymm0
	vmovdqu YMMWORD PTR [rbx+1568], ymm0
	movabs rax, -9223372036854775808
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+512], ymm0
	vmovdqu YMMWORD PTR [rbx+1312], ymm0
	mov rdi, rbx
	mov rsi, rbx
	add rsi, 800
	call {vg_keccak_f1600x8_avx512}
	movzx eax, BYTE PTR [rbx+r13*1+30368]
	xor rax, r14
	sub rax, 1
	shr rax, 63
	mov ecx, 0
	sub rcx, rax
	vmovq xmm1, rcx
	vpbroadcastq ymm1, xmm1
	vmovdqu ymm0, YMMWORD PTR [rbx]
	vmovdqu ymm2, YMMWORD PTR [rbx+3360]
	vpxor ymm0, ymm0, ymm2
	vpand ymm0, ymm0, ymm1
	vpxor ymm2, ymm2, ymm0
	vmovdqu YMMWORD PTR [rbx+3360], ymm2
	vmovdqu ymm0, YMMWORD PTR [rbx+32]
	vmovdqu ymm2, YMMWORD PTR [rbx+3392]
	vpxor ymm0, ymm0, ymm2
	vpand ymm0, ymm0, ymm1
	vpxor ymm2, ymm2, ymm0
	vmovdqu YMMWORD PTR [rbx+3392], ymm2
	vmovdqu ymm0, YMMWORD PTR [rbx+64]
	vmovdqu ymm2, YMMWORD PTR [rbx+3488]
	vpxor ymm0, ymm0, ymm2
	vpand ymm0, ymm0, ymm1
	vpxor ymm2, ymm2, ymm0
	vmovdqu YMMWORD PTR [rbx+3488], ymm2
	vmovdqu ymm0, YMMWORD PTR [rbx+96]
	vmovdqu ymm2, YMMWORD PTR [rbx+3520]
	vpxor ymm0, ymm0, ymm2
	vpand ymm0, ymm0, ymm1
	vpxor ymm2, ymm2, ymm0
	vmovdqu YMMWORD PTR [rbx+3520], ymm2
	movzx eax, BYTE PTR [rbx+r13*1+30369]
	xor rax, r14
	sub rax, 1
	shr rax, 63
	mov ecx, 0
	sub rcx, rax
	vmovq xmm1, rcx
	vpbroadcastq ymm1, xmm1
	vmovdqu ymm0, YMMWORD PTR [rbx+800]
	vmovdqu ymm2, YMMWORD PTR [rbx+3616]
	vpxor ymm0, ymm0, ymm2
	vpand ymm0, ymm0, ymm1
	vpxor ymm2, ymm2, ymm0
	vmovdqu YMMWORD PTR [rbx+3616], ymm2
	vmovdqu ymm0, YMMWORD PTR [rbx+832]
	vmovdqu ymm2, YMMWORD PTR [rbx+3648]
	vpxor ymm0, ymm0, ymm2
	vpand ymm0, ymm0, ymm1
	vpxor ymm2, ymm2, ymm0
	vmovdqu YMMWORD PTR [rbx+3648], ymm2
	vmovdqu ymm0, YMMWORD PTR [rbx+864]
	vmovdqu ymm2, YMMWORD PTR [rbx+3744]
	vpxor ymm0, ymm0, ymm2
	vpand ymm0, ymm0, ymm1
	vpxor ymm2, ymm2, ymm0
	vmovdqu YMMWORD PTR [rbx+3744], ymm2
	vmovdqu ymm0, YMMWORD PTR [rbx+896]
	vmovdqu ymm2, YMMWORD PTR [rbx+3776]
	vpxor ymm0, ymm0, ymm2
	vpand ymm0, ymm0, ymm1
	vpxor ymm2, ymm2, ymm0
	vmovdqu YMMWORD PTR [rbx+3776], ymm2
	mov r9d, 0
	mov r10, r14
	shl r10, 56
	add r14, 1
	cmp r14, 16
	jne 22b
	vmovdqu ymm0, YMMWORD PTR [rbx+3360]
	vmovdqu YMMWORD PTR [rbx+256], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+3392]
	vmovdqu YMMWORD PTR [rbx+288], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+3488]
	vmovdqu YMMWORD PTR [rbx+320], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+3520]
	vmovdqu YMMWORD PTR [rbx+352], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+3616]
	vmovdqu YMMWORD PTR [rbx+1056], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+3648]
	vmovdqu YMMWORD PTR [rbx+1088], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+3744]
	vmovdqu YMMWORD PTR [rbx+1120], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+3776]
	vmovdqu YMMWORD PTR [rbx+1152], ymm0
	mov r8, rbx
	mov r10, r13
	add r10, 2
	mov eax, 67
	cmp r10, rax
	cmova r10, rax
23:
	mov rsi, r13
	shl rsi, 5
	mov r14, rsi
	add r14, rbx
	add rsi, r15
	mov edx, 0
	mov r9, r12
24:
	mov rax, QWORD PTR [r8+256]
	mov QWORD PTR [r14+3872], rax
	mov rax, QWORD PTR [r8+288]
	mov QWORD PTR [r14+3880], rax
	mov rax, QWORD PTR [r8+320]
	mov QWORD PTR [r14+3888], rax
	mov rax, QWORD PTR [r8+352]
	mov QWORD PTR [r14+3896], rax
	mov rax, r9
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [r14+3872]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [r14+3880]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rsi+16]
	mov rcx, QWORD PTR [r14+3888]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rsi+24]
	mov rcx, QWORD PTR [r14+3896]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [r8]
	mov QWORD PTR [r14+3872], rax
	mov rax, QWORD PTR [r8+32]
	mov QWORD PTR [r14+3880], rax
	mov rax, QWORD PTR [r8+64]
	mov QWORD PTR [r14+3888], rax
	mov rax, QWORD PTR [r8+96]
	mov QWORD PTR [r14+3896], rax
	add r8, 8
	add r14, 2208
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 24b
	add r8, 768
	add r13, 1
	cmp r13, r10
	jne 23b
	vzeroupper
	cmp r13, 67
	jne 21b
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 2208
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+136]
	mov rdx, r12
	shl rdx, 5
	add rdx, rbx
	add rdx, 12640
	mov r10, rbx
	mov r9, r12
25:
	mov rax, QWORD PTR [r10+3872]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [r10+3880]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [r10+3888]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [r10+3896]
	mov QWORD PTR [rdx+24], rax
	add rdx, 32
	add r10, 2208
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 25b
	mov r15, QWORD PTR [rbx+2432]
	mov r14, QWORD PTR [rbx+2424]
	mov r13, QWORD PTR [rbx+2416]
	mov r12, QWORD PTR [rbx+2408]
	mov rbx, QWORD PTR [rbx+2400]
	ret
	.p2align 6
