// The functions of `src/internal/vg_inv9.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv9:
	movq xmm0, rbx
	movq xmm1, rbp
	movq xmm2, r12
	movq xmm3, r13
	movq xmm4, r14
	movq xmm5, r15
	movq xmm6, rsi
	mov r15, QWORD PTR [rdi+4024]
	mov ebx, 1
	mov r14d, 21
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+5056], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+5064], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+5072], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+5080], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+5088], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+5096], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+5104], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+5112], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+5120], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+5128], r8
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+5136], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+5144], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+5152], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+5160], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+5168], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+5176], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+5184], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+5192], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+5200], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+5208], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+5216], r8
	mov QWORD PTR [rdi+5224], r8
	mov QWORD PTR [rdi+5232], r8
	mov QWORD PTR [rdi+5240], r8
	mov QWORD PTR [rdi+5248], r8
	mov QWORD PTR [rdi+5256], r8
	mov QWORD PTR [rdi+5264], r8
	mov QWORD PTR [rdi+5272], r8
	mov QWORD PTR [rdi+5280], r8
	mov QWORD PTR [rdi+5288], r8
	mov rax, QWORD PTR [rdi+2224]
	mov QWORD PTR [rdi+5296], rax
	mov rax, QWORD PTR [rdi+2232]
	mov QWORD PTR [rdi+5304], rax
	mov rax, QWORD PTR [rdi+2240]
	mov QWORD PTR [rdi+5312], rax
	mov rax, QWORD PTR [rdi+2248]
	mov QWORD PTR [rdi+5320], rax
	mov rax, QWORD PTR [rdi+2256]
	mov QWORD PTR [rdi+5328], rax
	mov rax, QWORD PTR [rdi+2264]
	mov QWORD PTR [rdi+5336], rax
	mov rax, QWORD PTR [rdi+2272]
	mov QWORD PTR [rdi+5344], rax
	mov rax, QWORD PTR [rdi+2280]
	mov QWORD PTR [rdi+5352], rax
	mov rax, QWORD PTR [rdi+2288]
	mov QWORD PTR [rdi+5360], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+5368], r8
	mov eax, 20
	movq xmm7, rax
	mov rax, QWORD PTR [rdi+5056]
	mov QWORD PTR [rdi+5640], rax
	mov rax, QWORD PTR [rdi+5136]
	mov QWORD PTR [rdi+5648], rax
	xor rbx, -1
	mov r9, QWORD PTR [rdi+5640]
	and r9, 32767
	movabs rsi, 2147483648
	add r9, rsi
	mov r10, QWORD PTR [rdi+5648]
	and r10, 32767
	movabs rsi, 140737488355328
	add r10, rsi
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 63
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 62
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 61
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 60
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 59
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 58
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 57
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 56
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 55
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 54
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 53
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 52
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 51
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 50
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 49
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	movabs r14, 2305878194659524608
	add r9, r14
	add r10, r14
	mov r14, r9
	shr r14, 47
	sub r14, 16384
	shl r9, 17
	shr r9, 48
	sub r9, 16384
	mov r15, r10
	shr r15, 47
	sub r15, 16384
	shl r10, 17
	shr r10, 48
	sub r10, 16384
	mov rsi, QWORD PTR [rdi+5640]
	mov r11, rsi
	imul r11, r9
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r14
	add r11, r12
	shr r11, 15
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r15
	add rsi, r12
	shr rsi, 15
	mov QWORD PTR [rdi+5640], r11
	mov QWORD PTR [rdi+5648], rsi
	mov QWORD PTR [rdi+5664], r9
	mov QWORD PTR [rdi+5672], r14
	mov QWORD PTR [rdi+5680], r10
	mov QWORD PTR [rdi+5688], r15
	mov r9, QWORD PTR [rdi+5640]
	and r9, 32767
	movabs rsi, 2147483648
	add r9, rsi
	mov r10, QWORD PTR [rdi+5648]
	and r10, 32767
	movabs rsi, 140737488355328
	add r10, rsi
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 63
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 62
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 61
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 60
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 59
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 58
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 57
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 56
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 55
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 54
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 53
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 52
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 51
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 50
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 49
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	movabs r14, 2305878194659524608
	add r9, r14
	add r10, r14
	mov r14, r9
	shr r14, 47
	sub r14, 16384
	shl r9, 17
	shr r9, 48
	sub r9, 16384
	mov r15, r10
	shr r15, 47
	sub r15, 16384
	shl r10, 17
	shr r10, 48
	sub r10, 16384
	mov rsi, QWORD PTR [rdi+5640]
	mov r11, rsi
	imul r11, r9
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r14
	add r11, r12
	shr r11, 15
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r15
	add rsi, r12
	shr rsi, 15
	mov QWORD PTR [rdi+5640], r11
	mov QWORD PTR [rdi+5648], rsi
	mov rsi, QWORD PTR [rdi+5664]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5664], r11
	mov QWORD PTR [rdi+5680], rsi
	mov rsi, QWORD PTR [rdi+5672]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5672], r11
	mov QWORD PTR [rdi+5688], rsi
	mov r9, QWORD PTR [rdi+5640]
	and r9, 32767
	movabs rsi, 2147483648
	add r9, rsi
	mov r10, QWORD PTR [rdi+5648]
	and r10, 32767
	movabs rsi, 140737488355328
	add r10, rsi
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 63
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 62
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 61
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 60
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 59
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 58
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 57
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 56
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 55
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 54
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 53
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 52
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 51
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 50
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 49
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	movabs r14, 2305878194659524608
	add r9, r14
	add r10, r14
	mov r14, r9
	shr r14, 47
	sub r14, 16384
	shl r9, 17
	shr r9, 48
	sub r9, 16384
	mov r15, r10
	shr r15, 47
	sub r15, 16384
	shl r10, 17
	shr r10, 48
	sub r10, 16384
	mov rsi, QWORD PTR [rdi+5640]
	mov r11, rsi
	imul r11, r9
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r14
	add r11, r12
	shr r11, 15
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r15
	add rsi, r12
	shr rsi, 15
	mov QWORD PTR [rdi+5640], r11
	mov QWORD PTR [rdi+5648], rsi
	mov rsi, QWORD PTR [rdi+5664]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5664], r11
	mov QWORD PTR [rdi+5680], rsi
	mov rsi, QWORD PTR [rdi+5672]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5672], r11
	mov QWORD PTR [rdi+5688], rsi
	mov r9, QWORD PTR [rdi+5640]
	and r9, 32767
	movabs rsi, 2147483648
	add r9, rsi
	mov r10, QWORD PTR [rdi+5648]
	and r10, 32767
	movabs rsi, 140737488355328
	add r10, rsi
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 63
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 62
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 61
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 60
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 59
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 58
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 57
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 56
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 55
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 54
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 53
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 52
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 51
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 50
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	movabs r14, 2305878194659524608
	add r9, r14
	add r10, r14
	mov r14, r9
	shr r14, 47
	sub r14, 16384
	shl r9, 17
	shr r9, 48
	sub r9, 16384
	mov r15, r10
	shr r15, 47
	sub r15, 16384
	shl r10, 17
	shr r10, 48
	sub r10, 16384
	mov rsi, QWORD PTR [rdi+5664]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5664], r11
	mov QWORD PTR [rdi+5680], rsi
	mov rsi, QWORD PTR [rdi+5672]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5672], r11
	mov QWORD PTR [rdi+5688], rsi
	xor rbx, -1
	mov rcx, QWORD PTR [rdi+5664]
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	mov rbp, QWORD PTR [rdi+5672]
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5056]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5136]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5064]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5144]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov r8, QWORD PTR [rdi+5544]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5640], rax
	mov rcx, QWORD PTR [rdi+5680]
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	mov rbp, QWORD PTR [rdi+5688]
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5056]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5136]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5064]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5144]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov r8, QWORD PTR [rdi+5544]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5648], rax
	mov rax, QWORD PTR [rdi+5664]
	movq xmm8, rax
	mov rax, QWORD PTR [rdi+5672]
	movq xmm9, rax
	mov rax, QWORD PTR [rdi+5680]
	movq xmm10, rax
	mov rax, QWORD PTR [rdi+5688]
	movq xmm11, rax
20:
	xor rbx, -1
	movq rcx, xmm8
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	mov r9, QWORD PTR [rdi+5640]
	and r9, 32767
	movabs rsi, 2147483648
	add r9, rsi
	mov r10, QWORD PTR [rdi+5648]
	and r10, 32767
	movabs rsi, 140737488355328
	add r10, rsi
	movq rbp, xmm9
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 63
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5056]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5136]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5064]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5144]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 62
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5072]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5152]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5080]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5160]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, r13
	xor r13d, r13d
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 61
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5088]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5168]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5096]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5176]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, r13
	xor r13d, r13d
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 60
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5104]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5184]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5112]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5192]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, r13
	xor r13d, r13d
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 59
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5120]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5200]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5128]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5208]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5608], r8
	mov r8, r13
	xor r13d, r13d
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 58
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5536]
	mov r8, QWORD PTR [rdi+5544]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5376], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 57
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5544]
	mov r8, QWORD PTR [rdi+5552]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5384], rax
	mov rax, QWORD PTR [rdi+5552]
	mov r8, QWORD PTR [rdi+5560]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5392], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 56
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5560]
	mov r8, QWORD PTR [rdi+5568]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5400], rax
	mov rax, QWORD PTR [rdi+5568]
	mov r8, QWORD PTR [rdi+5576]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5408], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 55
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5576]
	mov r8, QWORD PTR [rdi+5584]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5416], rax
	mov rax, QWORD PTR [rdi+5584]
	mov r8, QWORD PTR [rdi+5592]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5424], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 54
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5592]
	mov r8, QWORD PTR [rdi+5600]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5432], rax
	mov rax, QWORD PTR [rdi+5600]
	mov r8, QWORD PTR [rdi+5608]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5440], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 53
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rdx, QWORD PTR [rdi+5608]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5448], rax
	movq rcx, xmm10
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 52
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	movq rbp, xmm11
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 51
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5056]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5136]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5064]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5144]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 50
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5072]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5152]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, r13
	xor r13d, r13d
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 49
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5080]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5160]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5088]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5168]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, r13
	xor r13d, r13d
	mov r10, r11
	mov rax, QWORD PTR [rdi+5096]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5176]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5104]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5184]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r8, r13
	xor r13d, r13d
	movabs r14, 2305878194659524608
	add r9, r14
	add r10, r14
	mov r14, r9
	shr r14, 47
	sub r14, 16384
	shl r9, 17
	shr r9, 48
	sub r9, 16384
	mov r15, r10
	shr r15, 47
	sub r15, 16384
	shl r10, 17
	shr r10, 48
	sub r10, 16384
	mov rax, QWORD PTR [rdi+5112]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5192]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5120]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5200]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r8, r13
	xor r13d, r13d
	mov rsi, QWORD PTR [rdi+5640]
	mov r11, rsi
	imul r11, r9
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r14
	add r11, r12
	shr r11, 15
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r15
	add rsi, r12
	shr rsi, 15
	mov QWORD PTR [rdi+5640], r11
	mov QWORD PTR [rdi+5648], rsi
	mov rax, QWORD PTR [rdi+5128]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5208]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5608], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov r8, QWORD PTR [rdi+5544]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5456], rax
	mov QWORD PTR [rdi+5664], r9
	mov QWORD PTR [rdi+5672], r14
	mov QWORD PTR [rdi+5680], r10
	mov QWORD PTR [rdi+5688], r15
	mov rax, QWORD PTR [rdi+5544]
	mov r8, QWORD PTR [rdi+5552]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5464], rax
	mov rax, QWORD PTR [rdi+5552]
	mov r8, QWORD PTR [rdi+5560]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5472], rax
	mov r9, QWORD PTR [rdi+5640]
	and r9, 32767
	movabs rsi, 2147483648
	add r9, rsi
	mov r10, QWORD PTR [rdi+5648]
	and r10, 32767
	movabs rsi, 140737488355328
	add r10, rsi
	mov rax, QWORD PTR [rdi+5560]
	mov r8, QWORD PTR [rdi+5568]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5480], rax
	mov rax, QWORD PTR [rdi+5568]
	mov r8, QWORD PTR [rdi+5576]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5488], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 63
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5576]
	mov r8, QWORD PTR [rdi+5584]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5496], rax
	mov rax, QWORD PTR [rdi+5584]
	mov r8, QWORD PTR [rdi+5592]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5504], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 62
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5592]
	mov r8, QWORD PTR [rdi+5600]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5512], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 61
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5600]
	mov r8, QWORD PTR [rdi+5608]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5520], rax
	mov rdx, QWORD PTR [rdi+5608]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5528], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 60
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5376]
	mov QWORD PTR [rdi+5056], rax
	mov rax, QWORD PTR [rdi+5384]
	mov QWORD PTR [rdi+5064], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 59
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5392]
	mov QWORD PTR [rdi+5072], rax
	mov rax, QWORD PTR [rdi+5400]
	mov QWORD PTR [rdi+5080], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 58
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5408]
	mov QWORD PTR [rdi+5088], rax
	mov rax, QWORD PTR [rdi+5416]
	mov QWORD PTR [rdi+5096], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 57
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5424]
	mov QWORD PTR [rdi+5104], rax
	mov rax, QWORD PTR [rdi+5432]
	mov QWORD PTR [rdi+5112], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 56
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5440]
	mov QWORD PTR [rdi+5120], rax
	mov rax, QWORD PTR [rdi+5448]
	mov QWORD PTR [rdi+5128], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 55
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5456]
	mov QWORD PTR [rdi+5136], rax
	mov rax, QWORD PTR [rdi+5464]
	mov QWORD PTR [rdi+5144], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 54
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5472]
	mov QWORD PTR [rdi+5152], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 53
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5480]
	mov QWORD PTR [rdi+5160], rax
	mov rax, QWORD PTR [rdi+5488]
	mov QWORD PTR [rdi+5168], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 52
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5496]
	mov QWORD PTR [rdi+5176], rax
	mov rax, QWORD PTR [rdi+5504]
	mov QWORD PTR [rdi+5184], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 51
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5512]
	mov QWORD PTR [rdi+5192], rax
	mov rax, QWORD PTR [rdi+5520]
	mov QWORD PTR [rdi+5200], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 50
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5528]
	mov QWORD PTR [rdi+5208], rax
	movq rcx, xmm8
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 49
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	movq rbp, xmm9
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov r10, r11
	mov rax, QWORD PTR [rdi+5216]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5296]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5224]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5304]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	movabs r14, 2305878194659524608
	add r9, r14
	add r10, r14
	mov r14, r9
	shr r14, 47
	sub r14, 16384
	shl r9, 17
	shr r9, 48
	sub r9, 16384
	mov r15, r10
	shr r15, 47
	sub r15, 16384
	shl r10, 17
	shr r10, 48
	sub r10, 16384
	mov rax, QWORD PTR [rdi+5232]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5312]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5240]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5320]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, r13
	xor r13d, r13d
	mov rsi, QWORD PTR [rdi+5640]
	mov r11, rsi
	imul r11, r9
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r14
	add r11, r12
	shr r11, 15
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r15
	add rsi, r12
	shr rsi, 15
	mov QWORD PTR [rdi+5640], r11
	mov QWORD PTR [rdi+5648], rsi
	mov rax, QWORD PTR [rdi+5248]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5328]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, r13
	xor r13d, r13d
	mov rsi, QWORD PTR [rdi+5664]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5664], r11
	mov QWORD PTR [rdi+5680], rsi
	mov rsi, QWORD PTR [rdi+5672]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5672], r11
	mov QWORD PTR [rdi+5688], rsi
	mov rax, QWORD PTR [rdi+5256]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5336]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5264]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5344]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r8, r13
	xor r13d, r13d
	mov r9, QWORD PTR [rdi+5640]
	and r9, 32767
	movabs rsi, 2147483648
	add r9, rsi
	mov r10, QWORD PTR [rdi+5648]
	and r10, 32767
	movabs rsi, 140737488355328
	add r10, rsi
	mov rax, QWORD PTR [rdi+5272]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5352]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5280]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5360]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r8, r13
	xor r13d, r13d
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 63
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5288]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5368]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5608], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov rcx, QWORD PTR [rdi+4024]
	mul rcx
	mov rcx, rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 62
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rdx, QWORD PTR [rdi+5608]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+5616], r8
	xor ebp, ebp
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 61
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5536]
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, QWORD PTR [rdi+5544]
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 60
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5552]
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, QWORD PTR [rdi+5560]
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 59
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5568]
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, QWORD PTR [rdi+5576]
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 58
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5584]
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 57
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5592]
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, QWORD PTR [rdi+5600]
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 56
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5608]
	add r8, rbp
	mov QWORD PTR [rdi+5608], r8
	mov r8, QWORD PTR [rdi+5616]
	adc r8, 0
	mov QWORD PTR [rdi+5616], r8
	mov rax, QWORD PTR [rdi+5544]
	mov QWORD PTR [rdi+5376], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 55
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5552]
	mov QWORD PTR [rdi+5384], rax
	mov rax, QWORD PTR [rdi+5560]
	mov QWORD PTR [rdi+5392], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 54
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5568]
	mov QWORD PTR [rdi+5400], rax
	mov rax, QWORD PTR [rdi+5576]
	mov QWORD PTR [rdi+5408], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 53
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5584]
	mov QWORD PTR [rdi+5416], rax
	mov rax, QWORD PTR [rdi+5592]
	mov QWORD PTR [rdi+5424], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 52
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5600]
	mov QWORD PTR [rdi+5432], rax
	mov rax, QWORD PTR [rdi+5608]
	mov QWORD PTR [rdi+5440], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 51
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5616]
	mov QWORD PTR [rdi+5448], rax
	movq rcx, xmm10
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 50
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	movq rbp, xmm11
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 49
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5216]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5296]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov r10, r11
	mov rax, QWORD PTR [rdi+5224]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5304]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5232]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5312]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, r13
	xor r13d, r13d
	movabs r14, 2305878194659524608
	add r9, r14
	add r10, r14
	mov r14, r9
	shr r14, 47
	sub r14, 16384
	shl r9, 17
	shr r9, 48
	sub r9, 16384
	mov r15, r10
	shr r15, 47
	sub r15, 16384
	shl r10, 17
	shr r10, 48
	sub r10, 16384
	mov rax, QWORD PTR [rdi+5240]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5320]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5248]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5328]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, r13
	xor r13d, r13d
	mov rsi, QWORD PTR [rdi+5640]
	mov r11, rsi
	imul r11, r9
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r14
	add r11, r12
	shr r11, 15
	mov r12, QWORD PTR [rdi+5648]
	imul r12, r15
	add rsi, r12
	shr rsi, 15
	mov QWORD PTR [rdi+5640], r11
	mov QWORD PTR [rdi+5648], rsi
	mov rax, QWORD PTR [rdi+5256]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5336]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5264]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5344]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r8, r13
	xor r13d, r13d
	mov rsi, QWORD PTR [rdi+5664]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5664], r11
	mov QWORD PTR [rdi+5680], rsi
	mov rsi, QWORD PTR [rdi+5672]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5672], r11
	mov QWORD PTR [rdi+5688], rsi
	mov rax, QWORD PTR [rdi+5272]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5352]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5280]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5360]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r8, r13
	xor r13d, r13d
	mov r9, QWORD PTR [rdi+5640]
	and r9, 32767
	movabs rsi, 2147483648
	add r9, rsi
	mov r10, QWORD PTR [rdi+5648]
	and r10, 32767
	movabs rsi, 140737488355328
	add r10, rsi
	mov rax, QWORD PTR [rdi+5288]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5368]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5608], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov rcx, QWORD PTR [rdi+4024]
	mul rcx
	mov rcx, rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 63
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rdx, QWORD PTR [rdi+5608]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+5616], r8
	xor ebp, ebp
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 62
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5536]
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 61
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5544]
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, QWORD PTR [rdi+5552]
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 60
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5560]
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, QWORD PTR [rdi+5568]
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 59
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5576]
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, QWORD PTR [rdi+5584]
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 58
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5592]
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, QWORD PTR [rdi+5600]
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 57
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov r8, QWORD PTR [rdi+5608]
	add r8, rbp
	mov QWORD PTR [rdi+5608], r8
	mov r8, QWORD PTR [rdi+5616]
	adc r8, 0
	mov QWORD PTR [rdi+5616], r8
	mov rax, QWORD PTR [rdi+5544]
	mov QWORD PTR [rdi+5296], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 56
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5552]
	mov QWORD PTR [rdi+5304], rax
	mov rax, QWORD PTR [rdi+5560]
	mov QWORD PTR [rdi+5312], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 55
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5568]
	mov QWORD PTR [rdi+5320], rax
	mov rax, QWORD PTR [rdi+5576]
	mov QWORD PTR [rdi+5328], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 54
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5584]
	mov QWORD PTR [rdi+5336], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 53
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5592]
	mov QWORD PTR [rdi+5344], rax
	mov rax, QWORD PTR [rdi+5600]
	mov QWORD PTR [rdi+5352], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 52
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5608]
	mov QWORD PTR [rdi+5360], rax
	mov rax, QWORD PTR [rdi+5616]
	mov QWORD PTR [rdi+5368], rax
	mov r11, r10
	add r11, r9
	mov r12, r10
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r10
	shl r15, 51
	cmove r11, r10
	add r15, rbx
	cmovb r11, r12
	cmovb r9, r10
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5376]
	mov QWORD PTR [rdi+5216], rax
	mov rax, QWORD PTR [rdi+5384]
	mov QWORD PTR [rdi+5224], rax
	mov r10, r11
	add r10, r9
	mov r12, r11
	sub r12, r9
	mov r14, -2
	sub r14, rbx
	mov r15, r11
	shl r15, 50
	cmove r10, r11
	add r15, rbx
	cmovb r10, r12
	cmovb r9, r11
	cmovb rbx, r14
	add r9, r9
	sub rbx, 2
	mov rax, QWORD PTR [rdi+5392]
	mov QWORD PTR [rdi+5232], rax
	mov rax, QWORD PTR [rdi+5400]
	mov QWORD PTR [rdi+5240], rax
	movabs r14, 2305878194659524608
	add r9, r14
	add r10, r14
	mov r14, r9
	shr r14, 47
	sub r14, 16384
	shl r9, 17
	shr r9, 48
	sub r9, 16384
	mov r15, r10
	shr r15, 47
	sub r15, 16384
	shl r10, 17
	shr r10, 48
	sub r10, 16384
	mov rax, QWORD PTR [rdi+5408]
	mov QWORD PTR [rdi+5248], rax
	mov rax, QWORD PTR [rdi+5416]
	mov QWORD PTR [rdi+5256], rax
	mov rsi, QWORD PTR [rdi+5664]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5680]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5664], r11
	mov QWORD PTR [rdi+5680], rsi
	mov rsi, QWORD PTR [rdi+5672]
	mov r11, rsi
	imul r11, r9
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r14
	add r11, r12
	imul rsi, r10
	mov r12, QWORD PTR [rdi+5688]
	imul r12, r15
	add rsi, r12
	mov QWORD PTR [rdi+5672], r11
	mov QWORD PTR [rdi+5688], rsi
	mov rax, QWORD PTR [rdi+5424]
	mov QWORD PTR [rdi+5264], rax
	mov rax, QWORD PTR [rdi+5432]
	mov QWORD PTR [rdi+5272], rax
	xor rbx, -1
	mov rax, QWORD PTR [rdi+5440]
	mov QWORD PTR [rdi+5280], rax
	mov rax, QWORD PTR [rdi+5448]
	mov QWORD PTR [rdi+5288], rax
	mov rcx, QWORD PTR [rdi+5664]
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	mov rbp, QWORD PTR [rdi+5672]
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5056]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5136]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5064]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5144]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov r8, QWORD PTR [rdi+5544]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5640], rax
	mov rcx, QWORD PTR [rdi+5680]
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	mov rbp, QWORD PTR [rdi+5688]
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5056]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5136]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5064]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5144]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov r8, QWORD PTR [rdi+5544]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5648], rax
	mov rax, QWORD PTR [rdi+5664]
	movq xmm8, rax
	mov rax, QWORD PTR [rdi+5672]
	movq xmm9, rax
	mov rax, QWORD PTR [rdi+5680]
	movq xmm10, rax
	mov rax, QWORD PTR [rdi+5688]
	movq xmm11, rax
	movq rax, xmm7
	sub rax, 1
	movq xmm7, rax
	jne 20b
	movq rcx, xmm8
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	movq rbp, xmm9
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5056]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5136]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5064]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5144]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5072]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5152]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5080]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5160]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5088]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5168]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5096]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5176]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5104]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5184]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5112]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5192]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5120]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5200]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5128]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5208]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5608], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov r8, QWORD PTR [rdi+5544]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5376], rax
	mov rax, QWORD PTR [rdi+5544]
	mov r8, QWORD PTR [rdi+5552]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5384], rax
	mov rax, QWORD PTR [rdi+5552]
	mov r8, QWORD PTR [rdi+5560]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5392], rax
	mov rax, QWORD PTR [rdi+5560]
	mov r8, QWORD PTR [rdi+5568]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5400], rax
	mov rax, QWORD PTR [rdi+5568]
	mov r8, QWORD PTR [rdi+5576]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5408], rax
	mov rax, QWORD PTR [rdi+5576]
	mov r8, QWORD PTR [rdi+5584]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5416], rax
	mov rax, QWORD PTR [rdi+5584]
	mov r8, QWORD PTR [rdi+5592]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5424], rax
	mov rax, QWORD PTR [rdi+5592]
	mov r8, QWORD PTR [rdi+5600]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5432], rax
	mov rax, QWORD PTR [rdi+5600]
	mov r8, QWORD PTR [rdi+5608]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5440], rax
	mov rdx, QWORD PTR [rdi+5608]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5448], rax
	movq rcx, xmm10
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	movq rbp, xmm11
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5056]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5136]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5064]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5144]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5072]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5152]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5080]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5160]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5088]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5168]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5096]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5176]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5104]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5184]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5112]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5192]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5120]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5200]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5128]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5208]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5608], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov r8, QWORD PTR [rdi+5544]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5456], rax
	mov rax, QWORD PTR [rdi+5544]
	mov r8, QWORD PTR [rdi+5552]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5464], rax
	mov rax, QWORD PTR [rdi+5552]
	mov r8, QWORD PTR [rdi+5560]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5472], rax
	mov rax, QWORD PTR [rdi+5560]
	mov r8, QWORD PTR [rdi+5568]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5480], rax
	mov rax, QWORD PTR [rdi+5568]
	mov r8, QWORD PTR [rdi+5576]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5488], rax
	mov rax, QWORD PTR [rdi+5576]
	mov r8, QWORD PTR [rdi+5584]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5496], rax
	mov rax, QWORD PTR [rdi+5584]
	mov r8, QWORD PTR [rdi+5592]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5504], rax
	mov rax, QWORD PTR [rdi+5592]
	mov r8, QWORD PTR [rdi+5600]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5512], rax
	mov rax, QWORD PTR [rdi+5600]
	mov r8, QWORD PTR [rdi+5608]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5520], rax
	mov rdx, QWORD PTR [rdi+5608]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+5528], rax
	mov rax, QWORD PTR [rdi+5376]
	mov QWORD PTR [rdi+5056], rax
	mov rax, QWORD PTR [rdi+5384]
	mov QWORD PTR [rdi+5064], rax
	mov rax, QWORD PTR [rdi+5392]
	mov QWORD PTR [rdi+5072], rax
	mov rax, QWORD PTR [rdi+5400]
	mov QWORD PTR [rdi+5080], rax
	mov rax, QWORD PTR [rdi+5408]
	mov QWORD PTR [rdi+5088], rax
	mov rax, QWORD PTR [rdi+5416]
	mov QWORD PTR [rdi+5096], rax
	mov rax, QWORD PTR [rdi+5424]
	mov QWORD PTR [rdi+5104], rax
	mov rax, QWORD PTR [rdi+5432]
	mov QWORD PTR [rdi+5112], rax
	mov rax, QWORD PTR [rdi+5440]
	mov QWORD PTR [rdi+5120], rax
	mov rax, QWORD PTR [rdi+5448]
	mov QWORD PTR [rdi+5128], rax
	mov rax, QWORD PTR [rdi+5456]
	mov QWORD PTR [rdi+5136], rax
	mov rax, QWORD PTR [rdi+5464]
	mov QWORD PTR [rdi+5144], rax
	mov rax, QWORD PTR [rdi+5472]
	mov QWORD PTR [rdi+5152], rax
	mov rax, QWORD PTR [rdi+5480]
	mov QWORD PTR [rdi+5160], rax
	mov rax, QWORD PTR [rdi+5488]
	mov QWORD PTR [rdi+5168], rax
	mov rax, QWORD PTR [rdi+5496]
	mov QWORD PTR [rdi+5176], rax
	mov rax, QWORD PTR [rdi+5504]
	mov QWORD PTR [rdi+5184], rax
	mov rax, QWORD PTR [rdi+5512]
	mov QWORD PTR [rdi+5192], rax
	mov rax, QWORD PTR [rdi+5520]
	mov QWORD PTR [rdi+5200], rax
	mov rax, QWORD PTR [rdi+5528]
	mov QWORD PTR [rdi+5208], rax
	movq rcx, xmm8
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	movq rbp, xmm9
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5216]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5296]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5224]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5304]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5232]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5312]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5240]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5320]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5248]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5328]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5256]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5336]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5264]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5344]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5272]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5352]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5280]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5360]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5288]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5368]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5608], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov rcx, QWORD PTR [rdi+4024]
	mul rcx
	mov rcx, rax
	mov rdx, QWORD PTR [rdi+5608]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+5616], r8
	xor ebp, ebp
	mov r8, QWORD PTR [rdi+5536]
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, QWORD PTR [rdi+5544]
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, QWORD PTR [rdi+5552]
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, QWORD PTR [rdi+5560]
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, QWORD PTR [rdi+5568]
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, QWORD PTR [rdi+5576]
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, QWORD PTR [rdi+5584]
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r8, QWORD PTR [rdi+5592]
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, QWORD PTR [rdi+5600]
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r8, QWORD PTR [rdi+5608]
	add r8, rbp
	mov QWORD PTR [rdi+5608], r8
	mov r8, QWORD PTR [rdi+5616]
	adc r8, 0
	mov QWORD PTR [rdi+5616], r8
	mov rax, QWORD PTR [rdi+5544]
	mov QWORD PTR [rdi+5376], rax
	mov rax, QWORD PTR [rdi+5552]
	mov QWORD PTR [rdi+5384], rax
	mov rax, QWORD PTR [rdi+5560]
	mov QWORD PTR [rdi+5392], rax
	mov rax, QWORD PTR [rdi+5568]
	mov QWORD PTR [rdi+5400], rax
	mov rax, QWORD PTR [rdi+5576]
	mov QWORD PTR [rdi+5408], rax
	mov rax, QWORD PTR [rdi+5584]
	mov QWORD PTR [rdi+5416], rax
	mov rax, QWORD PTR [rdi+5592]
	mov QWORD PTR [rdi+5424], rax
	mov rax, QWORD PTR [rdi+5600]
	mov QWORD PTR [rdi+5432], rax
	mov rax, QWORD PTR [rdi+5608]
	mov QWORD PTR [rdi+5440], rax
	mov rax, QWORD PTR [rdi+5616]
	mov QWORD PTR [rdi+5448], rax
	movq rcx, xmm10
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, rcx
	xor rcx, rdx
	sub rcx, rdx
	movq rbp, xmm11
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, rbp
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5624]
	mov rax, rbp
	and rax, QWORD PTR [rdi+5632]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5216]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5296]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5224]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5304]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5232]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5312]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5240]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5320]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5248]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5328]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5256]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5336]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5264]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5344]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5272]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5352]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5280]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5360]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5288]
	xor rax, QWORD PTR [rdi+5624]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+5368]
	xor rax, QWORD PTR [rdi+5632]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5608], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+5536]
	mov rcx, QWORD PTR [rdi+4024]
	mul rcx
	mov rcx, rax
	mov rdx, QWORD PTR [rdi+5608]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+5616], r8
	xor ebp, ebp
	mov r8, QWORD PTR [rdi+5536]
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5536], r8
	mov r8, QWORD PTR [rdi+5544]
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5544], r8
	mov r8, QWORD PTR [rdi+5552]
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5552], r8
	mov r8, QWORD PTR [rdi+5560]
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5560], r8
	mov r8, QWORD PTR [rdi+5568]
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5568], r8
	mov r8, QWORD PTR [rdi+5576]
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5576], r8
	mov r8, QWORD PTR [rdi+5584]
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5584], r8
	mov r8, QWORD PTR [rdi+5592]
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5592], r8
	mov r8, QWORD PTR [rdi+5600]
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+5600], r8
	mov r8, QWORD PTR [rdi+5608]
	add r8, rbp
	mov QWORD PTR [rdi+5608], r8
	mov r8, QWORD PTR [rdi+5616]
	adc r8, 0
	mov QWORD PTR [rdi+5616], r8
	mov rax, QWORD PTR [rdi+5544]
	mov QWORD PTR [rdi+5296], rax
	mov rax, QWORD PTR [rdi+5552]
	mov QWORD PTR [rdi+5304], rax
	mov rax, QWORD PTR [rdi+5560]
	mov QWORD PTR [rdi+5312], rax
	mov rax, QWORD PTR [rdi+5568]
	mov QWORD PTR [rdi+5320], rax
	mov rax, QWORD PTR [rdi+5576]
	mov QWORD PTR [rdi+5328], rax
	mov rax, QWORD PTR [rdi+5584]
	mov QWORD PTR [rdi+5336], rax
	mov rax, QWORD PTR [rdi+5592]
	mov QWORD PTR [rdi+5344], rax
	mov rax, QWORD PTR [rdi+5600]
	mov QWORD PTR [rdi+5352], rax
	mov rax, QWORD PTR [rdi+5608]
	mov QWORD PTR [rdi+5360], rax
	mov rax, QWORD PTR [rdi+5616]
	mov QWORD PTR [rdi+5368], rax
	mov rax, QWORD PTR [rdi+5376]
	mov QWORD PTR [rdi+5216], rax
	mov rax, QWORD PTR [rdi+5384]
	mov QWORD PTR [rdi+5224], rax
	mov rax, QWORD PTR [rdi+5392]
	mov QWORD PTR [rdi+5232], rax
	mov rax, QWORD PTR [rdi+5400]
	mov QWORD PTR [rdi+5240], rax
	mov rax, QWORD PTR [rdi+5408]
	mov QWORD PTR [rdi+5248], rax
	mov rax, QWORD PTR [rdi+5416]
	mov QWORD PTR [rdi+5256], rax
	mov rax, QWORD PTR [rdi+5424]
	mov QWORD PTR [rdi+5264], rax
	mov rax, QWORD PTR [rdi+5432]
	mov QWORD PTR [rdi+5272], rax
	mov rax, QWORD PTR [rdi+5440]
	mov QWORD PTR [rdi+5280], rax
	mov rax, QWORD PTR [rdi+5448]
	mov QWORD PTR [rdi+5288], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+5528], r8
	mov rdx, QWORD PTR [rdi+5288]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+1288]
	and r8, r13
	mov QWORD PTR [rdi+5456], r8
	mov r8, QWORD PTR [rdi+1296]
	and r8, r13
	mov QWORD PTR [rdi+5464], r8
	mov r8, QWORD PTR [rdi+1304]
	and r8, r13
	mov QWORD PTR [rdi+5472], r8
	mov r8, QWORD PTR [rdi+1312]
	and r8, r13
	mov QWORD PTR [rdi+5480], r8
	mov r8, QWORD PTR [rdi+1320]
	and r8, r13
	mov QWORD PTR [rdi+5488], r8
	mov r8, QWORD PTR [rdi+1328]
	and r8, r13
	mov QWORD PTR [rdi+5496], r8
	mov r8, QWORD PTR [rdi+1336]
	and r8, r13
	mov QWORD PTR [rdi+5504], r8
	mov r8, QWORD PTR [rdi+1344]
	and r8, r13
	mov QWORD PTR [rdi+5512], r8
	mov r8, QWORD PTR [rdi+1352]
	and r8, r13
	mov QWORD PTR [rdi+5520], r8
	mov r8, QWORD PTR [rdi+5216]
	add r8, QWORD PTR [rdi+5456]
	mov QWORD PTR [rdi+5216], r8
	mov r8, QWORD PTR [rdi+5224]
	adc r8, QWORD PTR [rdi+5464]
	mov QWORD PTR [rdi+5224], r8
	mov r8, QWORD PTR [rdi+5232]
	adc r8, QWORD PTR [rdi+5472]
	mov QWORD PTR [rdi+5232], r8
	mov r8, QWORD PTR [rdi+5240]
	adc r8, QWORD PTR [rdi+5480]
	mov QWORD PTR [rdi+5240], r8
	mov r8, QWORD PTR [rdi+5248]
	adc r8, QWORD PTR [rdi+5488]
	mov QWORD PTR [rdi+5248], r8
	mov r8, QWORD PTR [rdi+5256]
	adc r8, QWORD PTR [rdi+5496]
	mov QWORD PTR [rdi+5256], r8
	mov r8, QWORD PTR [rdi+5264]
	adc r8, QWORD PTR [rdi+5504]
	mov QWORD PTR [rdi+5264], r8
	mov r8, QWORD PTR [rdi+5272]
	adc r8, QWORD PTR [rdi+5512]
	mov QWORD PTR [rdi+5272], r8
	mov r8, QWORD PTR [rdi+5280]
	adc r8, QWORD PTR [rdi+5520]
	mov QWORD PTR [rdi+5280], r8
	mov r8, QWORD PTR [rdi+5288]
	adc r8, QWORD PTR [rdi+5528]
	mov QWORD PTR [rdi+5288], r8
	mov r13, -1
	mov r8, QWORD PTR [rdi+1288]
	and r8, r13
	mov QWORD PTR [rdi+5456], r8
	mov r8, QWORD PTR [rdi+1296]
	and r8, r13
	mov QWORD PTR [rdi+5464], r8
	mov r8, QWORD PTR [rdi+1304]
	and r8, r13
	mov QWORD PTR [rdi+5472], r8
	mov r8, QWORD PTR [rdi+1312]
	and r8, r13
	mov QWORD PTR [rdi+5480], r8
	mov r8, QWORD PTR [rdi+1320]
	and r8, r13
	mov QWORD PTR [rdi+5488], r8
	mov r8, QWORD PTR [rdi+1328]
	and r8, r13
	mov QWORD PTR [rdi+5496], r8
	mov r8, QWORD PTR [rdi+1336]
	and r8, r13
	mov QWORD PTR [rdi+5504], r8
	mov r8, QWORD PTR [rdi+1344]
	and r8, r13
	mov QWORD PTR [rdi+5512], r8
	mov r8, QWORD PTR [rdi+1352]
	and r8, r13
	mov QWORD PTR [rdi+5520], r8
	mov r8, QWORD PTR [rdi+5216]
	sub r8, QWORD PTR [rdi+5456]
	mov QWORD PTR [rdi+5216], r8
	mov r8, QWORD PTR [rdi+5224]
	sbb r8, QWORD PTR [rdi+5464]
	mov QWORD PTR [rdi+5224], r8
	mov r8, QWORD PTR [rdi+5232]
	sbb r8, QWORD PTR [rdi+5472]
	mov QWORD PTR [rdi+5232], r8
	mov r8, QWORD PTR [rdi+5240]
	sbb r8, QWORD PTR [rdi+5480]
	mov QWORD PTR [rdi+5240], r8
	mov r8, QWORD PTR [rdi+5248]
	sbb r8, QWORD PTR [rdi+5488]
	mov QWORD PTR [rdi+5248], r8
	mov r8, QWORD PTR [rdi+5256]
	sbb r8, QWORD PTR [rdi+5496]
	mov QWORD PTR [rdi+5256], r8
	mov r8, QWORD PTR [rdi+5264]
	sbb r8, QWORD PTR [rdi+5504]
	mov QWORD PTR [rdi+5264], r8
	mov r8, QWORD PTR [rdi+5272]
	sbb r8, QWORD PTR [rdi+5512]
	mov QWORD PTR [rdi+5272], r8
	mov r8, QWORD PTR [rdi+5280]
	sbb r8, QWORD PTR [rdi+5520]
	mov QWORD PTR [rdi+5280], r8
	mov r8, QWORD PTR [rdi+5288]
	sbb r8, QWORD PTR [rdi+5528]
	mov QWORD PTR [rdi+5288], r8
	mov rdx, QWORD PTR [rdi+5288]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+1288]
	and r8, r13
	mov QWORD PTR [rdi+5456], r8
	mov r8, QWORD PTR [rdi+1296]
	and r8, r13
	mov QWORD PTR [rdi+5464], r8
	mov r8, QWORD PTR [rdi+1304]
	and r8, r13
	mov QWORD PTR [rdi+5472], r8
	mov r8, QWORD PTR [rdi+1312]
	and r8, r13
	mov QWORD PTR [rdi+5480], r8
	mov r8, QWORD PTR [rdi+1320]
	and r8, r13
	mov QWORD PTR [rdi+5488], r8
	mov r8, QWORD PTR [rdi+1328]
	and r8, r13
	mov QWORD PTR [rdi+5496], r8
	mov r8, QWORD PTR [rdi+1336]
	and r8, r13
	mov QWORD PTR [rdi+5504], r8
	mov r8, QWORD PTR [rdi+1344]
	and r8, r13
	mov QWORD PTR [rdi+5512], r8
	mov r8, QWORD PTR [rdi+1352]
	and r8, r13
	mov QWORD PTR [rdi+5520], r8
	mov r8, QWORD PTR [rdi+5216]
	add r8, QWORD PTR [rdi+5456]
	mov QWORD PTR [rdi+5216], r8
	mov r8, QWORD PTR [rdi+5224]
	adc r8, QWORD PTR [rdi+5464]
	mov QWORD PTR [rdi+5224], r8
	mov r8, QWORD PTR [rdi+5232]
	adc r8, QWORD PTR [rdi+5472]
	mov QWORD PTR [rdi+5232], r8
	mov r8, QWORD PTR [rdi+5240]
	adc r8, QWORD PTR [rdi+5480]
	mov QWORD PTR [rdi+5240], r8
	mov r8, QWORD PTR [rdi+5248]
	adc r8, QWORD PTR [rdi+5488]
	mov QWORD PTR [rdi+5248], r8
	mov r8, QWORD PTR [rdi+5256]
	adc r8, QWORD PTR [rdi+5496]
	mov QWORD PTR [rdi+5256], r8
	mov r8, QWORD PTR [rdi+5264]
	adc r8, QWORD PTR [rdi+5504]
	mov QWORD PTR [rdi+5264], r8
	mov r8, QWORD PTR [rdi+5272]
	adc r8, QWORD PTR [rdi+5512]
	mov QWORD PTR [rdi+5272], r8
	mov r8, QWORD PTR [rdi+5280]
	adc r8, QWORD PTR [rdi+5520]
	mov QWORD PTR [rdi+5280], r8
	mov r8, QWORD PTR [rdi+5288]
	adc r8, QWORD PTR [rdi+5528]
	mov QWORD PTR [rdi+5288], r8
	mov rdx, QWORD PTR [rdi+5128]
	mov rcx, rdx
	shr rcx, 63
	xor eax, eax
	sub rax, rcx
	mov rcx, rax
	mov r8, QWORD PTR [rdi+1288]
	sub r8, QWORD PTR [rdi+5216]
	mov QWORD PTR [rdi+2152], r8
	mov r8, QWORD PTR [rdi+1296]
	sbb r8, QWORD PTR [rdi+5224]
	mov QWORD PTR [rdi+2160], r8
	mov r8, QWORD PTR [rdi+1304]
	sbb r8, QWORD PTR [rdi+5232]
	mov QWORD PTR [rdi+2168], r8
	mov r8, QWORD PTR [rdi+1312]
	sbb r8, QWORD PTR [rdi+5240]
	mov QWORD PTR [rdi+2176], r8
	mov r8, QWORD PTR [rdi+1320]
	sbb r8, QWORD PTR [rdi+5248]
	mov QWORD PTR [rdi+2184], r8
	mov r8, QWORD PTR [rdi+1328]
	sbb r8, QWORD PTR [rdi+5256]
	mov QWORD PTR [rdi+2192], r8
	mov r8, QWORD PTR [rdi+1336]
	sbb r8, QWORD PTR [rdi+5264]
	mov QWORD PTR [rdi+2200], r8
	mov r8, QWORD PTR [rdi+1344]
	sbb r8, QWORD PTR [rdi+5272]
	mov QWORD PTR [rdi+2208], r8
	mov r8, QWORD PTR [rdi+1352]
	sbb r8, QWORD PTR [rdi+5280]
	mov QWORD PTR [rdi+2216], r8
	mov rax, rcx
	mov rdx, QWORD PTR [rdi+2152]
	mov r8, QWORD PTR [rdi+5216]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2152], rdx
	mov rdx, QWORD PTR [rdi+2160]
	mov r8, QWORD PTR [rdi+5224]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2160], rdx
	mov rdx, QWORD PTR [rdi+2168]
	mov r8, QWORD PTR [rdi+5232]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2168], rdx
	mov rdx, QWORD PTR [rdi+2176]
	mov r8, QWORD PTR [rdi+5240]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2176], rdx
	mov rdx, QWORD PTR [rdi+2184]
	mov r8, QWORD PTR [rdi+5248]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2184], rdx
	mov rdx, QWORD PTR [rdi+2192]
	mov r8, QWORD PTR [rdi+5256]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2192], rdx
	mov rdx, QWORD PTR [rdi+2200]
	mov r8, QWORD PTR [rdi+5264]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2200], rdx
	mov rdx, QWORD PTR [rdi+2208]
	mov r8, QWORD PTR [rdi+5272]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2208], rdx
	mov rdx, QWORD PTR [rdi+2216]
	mov r8, QWORD PTR [rdi+5280]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2216], rdx
	movq rbx, xmm0
	movq rbp, xmm1
	movq r12, xmm2
	movq r13, xmm3
	movq r14, xmm4
	movq r15, xmm5
	movq rsi, xmm6
	ret
	.p2align 6
