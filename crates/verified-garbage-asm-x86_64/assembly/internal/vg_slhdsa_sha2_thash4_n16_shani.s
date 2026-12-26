// The functions of `src/internal/vg_slhdsa_sha2_thash4_n16_shani.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_thash4_n16_shani:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r8+1344], rbx
	mov QWORD PTR [r8+1352], r12
	mov QWORD PTR [r8+1360], r13
	mov QWORD PTR [r8+1368], r14
	mov QWORD PTR [r8+1376], r15
	mov rbx, r8
	mov r12, rdi
	mov r13, rsi
	mov r14, rdx
	mov r15, rdx
	add r15, 46
	shr r15, 6
	mov rax, QWORD PTR [rbx+1600]
	mov QWORD PTR [rbx+1280], rax
	mov rax, QWORD PTR [rbx+1608]
	mov QWORD PTR [rbx+1288], rax
	mov rax, QWORD PTR [rbx+1616]
	mov QWORD PTR [rbx+1296], rax
	mov rax, QWORD PTR [rbx+1624]
	mov QWORD PTR [rbx+1304], rax
	movzx eax, BYTE PTR [r12+19]
	mov BYTE PTR [rbx], al
	mov rax, QWORD PTR [r12+24]
	mov QWORD PTR [rbx+1], rax
	movzx eax, BYTE PTR [r12+35]
	mov BYTE PTR [rbx+9], al
	mov rax, QWORD PTR [r12+36]
	mov QWORD PTR [rbx+10], rax
	mov eax, DWORD PTR [r12+44]
	mov DWORD PTR [rbx+18], eax
	mov rdx, r14
	sub rdx, 48
	mov ecx, 0
20:
	mov rax, QWORD PTR [r12+rcx*1+48]
	mov QWORD PTR [rbx+rcx*1+22], rax
	add rcx, 8
	cmp rcx, rdx
	jne 20b
	mov eax, 128
	mov QWORD PTR [rbx+rcx*1+22], rax
	add rcx, 8
	mov rdx, r15
	shl rdx, 6
	sub rdx, 30
	mov eax, 0
	cmp rcx, rdx
	jb 21f
	jmp 22f
21:
23:
	mov QWORD PTR [rbx+rcx*1+22], rax
	add rcx, 8
	cmp rcx, rdx
	jb 23b
22:
	mov rax, r14
	add rax, 38
	shl rax, 3
	bswap rax
	mov rdx, r15
	shl rdx, 6
	mov QWORD PTR [rbx+rdx*1-8], rax
	mov rsi, r12
	add rsi, r13
	mov rax, QWORD PTR [rbx+1600]
	mov QWORD PTR [rbx+1312], rax
	mov rax, QWORD PTR [rbx+1608]
	mov QWORD PTR [rbx+1320], rax
	mov rax, QWORD PTR [rbx+1616]
	mov QWORD PTR [rbx+1328], rax
	mov rax, QWORD PTR [rbx+1624]
	mov QWORD PTR [rbx+1336], rax
	movzx eax, BYTE PTR [rsi+19]
	mov BYTE PTR [rbx+640], al
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rbx+641], rax
	movzx eax, BYTE PTR [rsi+35]
	mov BYTE PTR [rbx+649], al
	mov rax, QWORD PTR [rsi+36]
	mov QWORD PTR [rbx+650], rax
	mov eax, DWORD PTR [rsi+44]
	mov DWORD PTR [rbx+658], eax
	mov rdx, r14
	sub rdx, 48
	mov ecx, 0
24:
	mov rax, QWORD PTR [rsi+rcx*1+48]
	mov QWORD PTR [rbx+rcx*1+662], rax
	add rcx, 8
	cmp rcx, rdx
	jne 24b
	mov eax, 128
	mov QWORD PTR [rbx+rcx*1+662], rax
	add rcx, 8
	mov rdx, r15
	shl rdx, 6
	sub rdx, 30
	mov eax, 0
	cmp rcx, rdx
	jb 25f
	jmp 26f
25:
27:
	mov QWORD PTR [rbx+rcx*1+662], rax
	add rcx, 8
	cmp rcx, rdx
	jb 27b
26:
	mov rax, r14
	add rax, 38
	shl rax, 3
	bswap rax
	mov rdx, r15
	shl rdx, 6
	mov QWORD PTR [rbx+rdx*1+632], rax
	mov rdi, rbx
	add rdi, 1280
	mov rsi, rbx
	add rsi, 0
	mov rdx, r15
	mov rcx, rbx
	add rcx, 1392
	call {vg_sha256_compress_shani}
	mov rdi, rcx
	sub rdi, 80
	mov rsi, rcx
	sub rsi, 752
	mov rdx, r15
	call {vg_sha256_compress_shani}
	mov rbx, rcx
	sub rbx, 1392
	mov eax, DWORD PTR [rbx+1280]
	bswap eax
	mov DWORD PTR [r12+48], eax
	mov eax, DWORD PTR [rbx+1284]
	bswap eax
	mov DWORD PTR [r12+52], eax
	mov eax, DWORD PTR [rbx+1288]
	bswap eax
	mov DWORD PTR [r12+56], eax
	mov eax, DWORD PTR [rbx+1292]
	bswap eax
	mov DWORD PTR [r12+60], eax
	mov rsi, r12
	add rsi, r13
	mov eax, DWORD PTR [rbx+1312]
	bswap eax
	mov DWORD PTR [rsi+48], eax
	mov eax, DWORD PTR [rbx+1316]
	bswap eax
	mov DWORD PTR [rsi+52], eax
	mov eax, DWORD PTR [rbx+1320]
	bswap eax
	mov DWORD PTR [rsi+56], eax
	mov eax, DWORD PTR [rbx+1324]
	bswap eax
	mov DWORD PTR [rsi+60], eax
	add r12, r13
	add r12, r13
	mov rax, QWORD PTR [rbx+1600]
	mov QWORD PTR [rbx+1280], rax
	mov rax, QWORD PTR [rbx+1608]
	mov QWORD PTR [rbx+1288], rax
	mov rax, QWORD PTR [rbx+1616]
	mov QWORD PTR [rbx+1296], rax
	mov rax, QWORD PTR [rbx+1624]
	mov QWORD PTR [rbx+1304], rax
	movzx eax, BYTE PTR [r12+19]
	mov BYTE PTR [rbx], al
	mov rax, QWORD PTR [r12+24]
	mov QWORD PTR [rbx+1], rax
	movzx eax, BYTE PTR [r12+35]
	mov BYTE PTR [rbx+9], al
	mov rax, QWORD PTR [r12+36]
	mov QWORD PTR [rbx+10], rax
	mov eax, DWORD PTR [r12+44]
	mov DWORD PTR [rbx+18], eax
	mov rdx, r14
	sub rdx, 48
	mov ecx, 0
28:
	mov rax, QWORD PTR [r12+rcx*1+48]
	mov QWORD PTR [rbx+rcx*1+22], rax
	add rcx, 8
	cmp rcx, rdx
	jne 28b
	mov eax, 128
	mov QWORD PTR [rbx+rcx*1+22], rax
	add rcx, 8
	mov rdx, r15
	shl rdx, 6
	sub rdx, 30
	mov eax, 0
	cmp rcx, rdx
	jb 29f
	jmp 210f
29:
211:
	mov QWORD PTR [rbx+rcx*1+22], rax
	add rcx, 8
	cmp rcx, rdx
	jb 211b
210:
	mov rax, r14
	add rax, 38
	shl rax, 3
	bswap rax
	mov rdx, r15
	shl rdx, 6
	mov QWORD PTR [rbx+rdx*1-8], rax
	mov rsi, r12
	add rsi, r13
	mov rax, QWORD PTR [rbx+1600]
	mov QWORD PTR [rbx+1312], rax
	mov rax, QWORD PTR [rbx+1608]
	mov QWORD PTR [rbx+1320], rax
	mov rax, QWORD PTR [rbx+1616]
	mov QWORD PTR [rbx+1328], rax
	mov rax, QWORD PTR [rbx+1624]
	mov QWORD PTR [rbx+1336], rax
	movzx eax, BYTE PTR [rsi+19]
	mov BYTE PTR [rbx+640], al
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rbx+641], rax
	movzx eax, BYTE PTR [rsi+35]
	mov BYTE PTR [rbx+649], al
	mov rax, QWORD PTR [rsi+36]
	mov QWORD PTR [rbx+650], rax
	mov eax, DWORD PTR [rsi+44]
	mov DWORD PTR [rbx+658], eax
	mov rdx, r14
	sub rdx, 48
	mov ecx, 0
212:
	mov rax, QWORD PTR [rsi+rcx*1+48]
	mov QWORD PTR [rbx+rcx*1+662], rax
	add rcx, 8
	cmp rcx, rdx
	jne 212b
	mov eax, 128
	mov QWORD PTR [rbx+rcx*1+662], rax
	add rcx, 8
	mov rdx, r15
	shl rdx, 6
	sub rdx, 30
	mov eax, 0
	cmp rcx, rdx
	jb 213f
	jmp 214f
213:
215:
	mov QWORD PTR [rbx+rcx*1+662], rax
	add rcx, 8
	cmp rcx, rdx
	jb 215b
214:
	mov rax, r14
	add rax, 38
	shl rax, 3
	bswap rax
	mov rdx, r15
	shl rdx, 6
	mov QWORD PTR [rbx+rdx*1+632], rax
	mov rdi, rbx
	add rdi, 1280
	mov rsi, rbx
	add rsi, 0
	mov rdx, r15
	mov rcx, rbx
	add rcx, 1392
	call {vg_sha256_compress_shani}
	mov rdi, rcx
	sub rdi, 80
	mov rsi, rcx
	sub rsi, 752
	mov rdx, r15
	call {vg_sha256_compress_shani}
	mov rbx, rcx
	sub rbx, 1392
	mov eax, DWORD PTR [rbx+1280]
	bswap eax
	mov DWORD PTR [r12+48], eax
	mov eax, DWORD PTR [rbx+1284]
	bswap eax
	mov DWORD PTR [r12+52], eax
	mov eax, DWORD PTR [rbx+1288]
	bswap eax
	mov DWORD PTR [r12+56], eax
	mov eax, DWORD PTR [rbx+1292]
	bswap eax
	mov DWORD PTR [r12+60], eax
	mov rsi, r12
	add rsi, r13
	mov eax, DWORD PTR [rbx+1312]
	bswap eax
	mov DWORD PTR [rsi+48], eax
	mov eax, DWORD PTR [rbx+1316]
	bswap eax
	mov DWORD PTR [rsi+52], eax
	mov eax, DWORD PTR [rbx+1320]
	bswap eax
	mov DWORD PTR [rsi+56], eax
	mov eax, DWORD PTR [rbx+1324]
	bswap eax
	mov DWORD PTR [rsi+60], eax
	mov r15, QWORD PTR [rbx+1376]
	mov r14, QWORD PTR [rbx+1368]
	mov r13, QWORD PTR [rbx+1360]
	mov r12, QWORD PTR [rbx+1352]
	mov rbx, QWORD PTR [rbx+1344]
	ret
	.cfi_endproc
	.p2align 6
