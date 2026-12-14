// The functions of `src/internal/vg_inv9.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv9:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	movq xmm0, rbx
	movq xmm1, rbp
	movq xmm2, r12
	movq xmm3, r13
	movq xmm4, r14
	movq xmm5, r15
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
20:
	mov rax, QWORD PTR [rdi+5056]
	mov QWORD PTR [rdi+5536], rax
	mov rax, QWORD PTR [rdi+5136]
	mov QWORD PTR [rdi+5544], rax
	xor rbx, -1
	mov r8, QWORD PTR [rdi+5536]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+5544]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 63
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 62
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 61
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 60
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 59
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 58
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 57
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 56
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 55
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 54
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 53
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 52
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 51
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 50
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 49
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, QWORD PTR [rdi+5536]
	mul r8
	mov QWORD PTR [rdi+5552], rax
	mov rax, QWORD PTR [rdi+5544]
	mul rcx
	add rax, QWORD PTR [rdi+5552]
	shr rax, 15
	mov QWORD PTR [rdi+5552], rax
	mov rax, QWORD PTR [rdi+5536]
	mul r13
	mov QWORD PTR [rdi+5536], rax
	mov rax, QWORD PTR [rdi+5544]
	mul rbp
	add rax, QWORD PTR [rdi+5536]
	shr rax, 15
	mov QWORD PTR [rdi+5544], rax
	mov rax, QWORD PTR [rdi+5552]
	mov QWORD PTR [rdi+5536], rax
	mov r9, r8
	mov r10, rcx
	mov r11, r13
	mov r12, rbp
	mov r8, QWORD PTR [rdi+5536]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+5544]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 63
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 62
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 61
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 60
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 59
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 58
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 57
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 56
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 55
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 54
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 53
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 52
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 51
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 50
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 49
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, QWORD PTR [rdi+5536]
	mul r8
	mov QWORD PTR [rdi+5552], rax
	mov rax, QWORD PTR [rdi+5544]
	mul rcx
	add rax, QWORD PTR [rdi+5552]
	shr rax, 15
	mov QWORD PTR [rdi+5552], rax
	mov rax, QWORD PTR [rdi+5536]
	mul r13
	mov QWORD PTR [rdi+5536], rax
	mov rax, QWORD PTR [rdi+5544]
	mul rbp
	add rax, QWORD PTR [rdi+5536]
	shr rax, 15
	mov QWORD PTR [rdi+5544], rax
	mov rax, QWORD PTR [rdi+5552]
	mov QWORD PTR [rdi+5536], rax
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+5552], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+5552]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+5552], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+5552]
	mov r12, rax
	mov r8, QWORD PTR [rdi+5536]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+5544]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 63
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 62
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 61
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 60
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 59
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 58
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 57
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 56
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 55
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 54
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 53
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 52
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 51
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 50
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 49
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, QWORD PTR [rdi+5536]
	mul r8
	mov QWORD PTR [rdi+5552], rax
	mov rax, QWORD PTR [rdi+5544]
	mul rcx
	add rax, QWORD PTR [rdi+5552]
	shr rax, 15
	mov QWORD PTR [rdi+5552], rax
	mov rax, QWORD PTR [rdi+5536]
	mul r13
	mov QWORD PTR [rdi+5536], rax
	mov rax, QWORD PTR [rdi+5544]
	mul rbp
	add rax, QWORD PTR [rdi+5536]
	shr rax, 15
	mov QWORD PTR [rdi+5544], rax
	mov rax, QWORD PTR [rdi+5552]
	mov QWORD PTR [rdi+5536], rax
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+5552], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+5552]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+5552], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+5552]
	mov r12, rax
	mov r8, QWORD PTR [rdi+5536]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+5544]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 63
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 62
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 61
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 60
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 59
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 58
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 57
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 56
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 55
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 54
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 53
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 52
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 51
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 50
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+5552], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+5552]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+5552], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+5552]
	mov r12, rax
	xor rbx, -1
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, r10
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
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, r12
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
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, r10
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
	mul r15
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
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5624], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5632], rdx
	mov rbp, r12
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
	mul r15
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
	sub r14, 1
	jne 20b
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
	ret
	.cfi_endproc
	.p2align 6
