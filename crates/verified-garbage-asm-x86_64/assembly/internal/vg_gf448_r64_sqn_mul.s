// The functions of `src/internal/vg_gf448_r64_sqn_mul.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf448_r64_sqn_mul:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r14, QWORD PTR [rdi+1440]
	mov r15, QWORD PTR [rdi+1448]
	mov rcx, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+rdx*1], r8
	mov QWORD PTR [rdi+rdx*1+8], r9
	mov QWORD PTR [rdi+rdx*1+16], r10
	mov QWORD PTR [rdi+rdx*1+24], r11
	mov QWORD PTR [rdi+rdx*1+32], r14
	mov QWORD PTR [rdi+rdx*1+40], r15
	mov QWORD PTR [rdi+rdx*1+48], rcx
	mov r8, QWORD PTR [rdi+rax*1]
	mov r9, QWORD PTR [rdi+rax*1+8]
	mov r10, QWORD PTR [rdi+rax*1+16]
	mov r11, QWORD PTR [rdi+rax*1+24]
	mov r14, QWORD PTR [rdi+rax*1+32]
	mov r15, QWORD PTR [rdi+rax*1+40]
	mov rcx, QWORD PTR [rdi+rax*1+48]
	mov QWORD PTR [rdi+1344], r8
	mov QWORD PTR [rdi+1352], r9
	mov QWORD PTR [rdi+1360], r10
	mov QWORD PTR [rdi+1368], r11
	mov QWORD PTR [rdi+1376], r14
	mov QWORD PTR [rdi+1384], r15
	mov QWORD PTR [rdi+1392], rcx
	mov QWORD PTR [rdi+1472], r12
	mov QWORD PTR [rdi+1480], r13
	movq xmm6, rbx
20:
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	mov r14, QWORD PTR [rdi+1456]
	xor r15d, r15d
	xor ecx, ecx
	xor ebx, ebx
	mov rax, r8
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1536], r15
	xor r15d, r15d
	mov rax, r8
	mul r9
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1544], rcx
	xor ecx, ecx
	mov rax, r8
	mul r10
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, r9
	mul r9
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1552], rbx
	xor ebx, ebx
	mov rax, r8
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, r9
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1560], r15
	xor r15d, r15d
	mov rax, r8
	mul r12
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, r9
	mul r11
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, r10
	mul r10
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1568], rcx
	xor ecx, ecx
	mov rax, r8
	mul r13
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, r9
	mul r12
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, r10
	mul r11
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1576], rbx
	xor ebx, ebx
	mov rax, r8
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, r9
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, r10
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, r11
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1584], r15
	xor r15d, r15d
	mov rax, r9
	mul r14
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, r10
	mul r13
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, r11
	mul r12
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1592], rcx
	xor ecx, ecx
	mov rax, r10
	mul r14
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, r11
	mul r13
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, r12
	mul r12
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1600], rbx
	xor ebx, ebx
	mov rax, r11
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, r12
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1608], r15
	xor r15d, r15d
	mov rax, r12
	mul r14
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, r13
	mul r13
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1616], rcx
	xor ecx, ecx
	mov rax, r13
	mul r14
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1624], rbx
	xor ebx, ebx
	mov rax, r14
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1632], r15
	xor r15d, r15d
	mov QWORD PTR [rdi+1640], rcx
	xor ecx, ecx
	xor r15d, r15d
	mov r8, QWORD PTR [rdi+1536]
	mov r9, QWORD PTR [rdi+1544]
	mov r10, QWORD PTR [rdi+1552]
	mov r11, QWORD PTR [rdi+1560]
	mov r12, QWORD PTR [rdi+1568]
	mov r13, QWORD PTR [rdi+1576]
	mov r14, QWORD PTR [rdi+1584]
	add r8, QWORD PTR [rdi+1592]
	adc r9, QWORD PTR [rdi+1600]
	adc r10, QWORD PTR [rdi+1608]
	adc r11, QWORD PTR [rdi+1616]
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rax, QWORD PTR [rdi+1616]
	mov edx, eax
	sub rax, rdx
	add r11, rax
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rcx, QWORD PTR [rdi+1588]
	mov edx, ecx
	sub rcx, rdx
	mov edx, DWORD PTR [rdi+1644]
	add rcx, rdx
	add r8, QWORD PTR [rdi+1620]
	adc r9, QWORD PTR [rdi+1628]
	adc r10, QWORD PTR [rdi+1636]
	adc r11, rcx
	adc r12, QWORD PTR [rdi+1596]
	adc r13, QWORD PTR [rdi+1604]
	adc r14, QWORD PTR [rdi+1612]
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r14
	movq rbx, xmm6
	sub rbx, 1
	movq xmm6, rbx
	jne 20b
	mov r8, QWORD PTR [rdi+1344]
	mov r9, QWORD PTR [rdi+1352]
	mov r10, QWORD PTR [rdi+1360]
	mov r11, QWORD PTR [rdi+1368]
	mov r12, QWORD PTR [rdi+1376]
	mov r13, QWORD PTR [rdi+1384]
	mov r14, QWORD PTR [rdi+1392]
	xor r15d, r15d
	xor ecx, ecx
	xor ebx, ebx
	mov rax, QWORD PTR [rdi+1408]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1536], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+1408]
	mul r9
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1416]
	mul r8
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1544], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+1408]
	mul r10
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1416]
	mul r9
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1424]
	mul r8
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1552], rbx
	xor ebx, ebx
	mov rax, QWORD PTR [rdi+1408]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1416]
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1424]
	mul r9
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1432]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1560], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+1408]
	mul r12
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1416]
	mul r11
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1424]
	mul r10
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1432]
	mul r9
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1440]
	mul r8
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1568], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+1408]
	mul r13
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1416]
	mul r12
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1424]
	mul r11
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1432]
	mul r10
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1440]
	mul r9
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1448]
	mul r8
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1576], rbx
	xor ebx, ebx
	mov rax, QWORD PTR [rdi+1408]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1416]
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1424]
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1432]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1440]
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1448]
	mul r9
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1456]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1584], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+1416]
	mul r14
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1424]
	mul r13
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1432]
	mul r12
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1440]
	mul r11
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1448]
	mul r10
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1456]
	mul r9
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1592], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+1424]
	mul r14
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1432]
	mul r13
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1440]
	mul r12
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1448]
	mul r11
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1456]
	mul r10
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1600], rbx
	xor ebx, ebx
	mov rax, QWORD PTR [rdi+1432]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1440]
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1448]
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rdi+1456]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1608], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+1440]
	mul r14
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1448]
	mul r13
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+1456]
	mul r12
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1616], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+1448]
	mul r14
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1456]
	mul r13
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1624], rbx
	xor ebx, ebx
	mov rax, QWORD PTR [rdi+1456]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1632], r15
	xor r15d, r15d
	mov QWORD PTR [rdi+1640], rcx
	xor ecx, ecx
	xor r15d, r15d
	mov r8, QWORD PTR [rdi+1536]
	mov r9, QWORD PTR [rdi+1544]
	mov r10, QWORD PTR [rdi+1552]
	mov r11, QWORD PTR [rdi+1560]
	mov r12, QWORD PTR [rdi+1568]
	mov r13, QWORD PTR [rdi+1576]
	mov r14, QWORD PTR [rdi+1584]
	add r8, QWORD PTR [rdi+1592]
	adc r9, QWORD PTR [rdi+1600]
	adc r10, QWORD PTR [rdi+1608]
	adc r11, QWORD PTR [rdi+1616]
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rax, QWORD PTR [rdi+1616]
	mov edx, eax
	sub rax, rdx
	add r11, rax
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rcx, QWORD PTR [rdi+1588]
	mov edx, ecx
	sub rcx, rdx
	mov edx, DWORD PTR [rdi+1644]
	add rcx, rdx
	add r8, QWORD PTR [rdi+1620]
	adc r9, QWORD PTR [rdi+1628]
	adc r10, QWORD PTR [rdi+1636]
	adc r11, rcx
	adc r12, QWORD PTR [rdi+1596]
	adc r13, QWORD PTR [rdi+1604]
	adc r14, QWORD PTR [rdi+1612]
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r14
	mov r12, QWORD PTR [rdi+1472]
	mov r13, QWORD PTR [rdi+1480]
	ret
	.cfi_endproc
	.p2align 6
