// The functions of `src/internal/vg_triple_des_transpose_64.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_transpose_64:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	movabs r13, 4294967295
	movabs r14, 281470681808895
	movabs r15, 71777214294589695
	mov rax, QWORD PTR [rcx+64]
	mov rbx, QWORD PTR [rcx+128]
	mov rdx, QWORD PTR [rcx+192]
	mov rsi, QWORD PTR [rcx+256]
	mov rdi, QWORD PTR [rcx+320]
	mov rbp, QWORD PTR [rcx+384]
	mov r8, QWORD PTR [rcx+448]
	mov r9, QWORD PTR [rcx+512]
	mov r10, rax
	shr r10, 32
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 32
	xor rax, r10
	mov r10, rbx
	shr r10, 32
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 32
	xor rbx, r10
	mov r10, rdx
	shr r10, 32
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 32
	xor rdx, r10
	mov r10, rsi
	shr r10, 32
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 32
	xor rsi, r10
	mov r10, rax
	shr r10, 16
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 48
	xor rax, r10
	mov r10, rbx
	shr r10, 16
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 48
	xor rbx, r10
	mov r10, rdi
	shr r10, 16
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 48
	xor rdi, r10
	mov r10, rbp
	shr r10, 16
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 48
	xor rbp, r10
	mov r10, rax
	shr r10, 8
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 56
	xor rax, r10
	mov r10, rdx
	shr r10, 8
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 56
	xor rdx, r10
	mov r10, rdi
	shr r10, 8
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 56
	xor rdi, r10
	mov r10, r8
	shr r10, 8
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 56
	xor r8, r10
	mov QWORD PTR [rcx+64], rax
	mov QWORD PTR [rcx+128], rbx
	mov QWORD PTR [rcx+192], rdx
	mov QWORD PTR [rcx+256], rsi
	mov QWORD PTR [rcx+320], rdi
	mov QWORD PTR [rcx+384], rbp
	mov QWORD PTR [rcx+448], r8
	mov QWORD PTR [rcx+512], r9
	mov rax, QWORD PTR [rcx+72]
	mov rbx, QWORD PTR [rcx+136]
	mov rdx, QWORD PTR [rcx+200]
	mov rsi, QWORD PTR [rcx+264]
	mov rdi, QWORD PTR [rcx+328]
	mov rbp, QWORD PTR [rcx+392]
	mov r8, QWORD PTR [rcx+456]
	mov r9, QWORD PTR [rcx+520]
	mov r10, rax
	shr r10, 32
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 32
	xor rax, r10
	mov r10, rbx
	shr r10, 32
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 32
	xor rbx, r10
	mov r10, rdx
	shr r10, 32
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 32
	xor rdx, r10
	mov r10, rsi
	shr r10, 32
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 32
	xor rsi, r10
	mov r10, rax
	shr r10, 16
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 48
	xor rax, r10
	mov r10, rbx
	shr r10, 16
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 48
	xor rbx, r10
	mov r10, rdi
	shr r10, 16
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 48
	xor rdi, r10
	mov r10, rbp
	shr r10, 16
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 48
	xor rbp, r10
	mov r10, rax
	shr r10, 8
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 56
	xor rax, r10
	mov r10, rdx
	shr r10, 8
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 56
	xor rdx, r10
	mov r10, rdi
	shr r10, 8
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 56
	xor rdi, r10
	mov r10, r8
	shr r10, 8
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 56
	xor r8, r10
	mov QWORD PTR [rcx+72], rax
	mov QWORD PTR [rcx+136], rbx
	mov QWORD PTR [rcx+200], rdx
	mov QWORD PTR [rcx+264], rsi
	mov QWORD PTR [rcx+328], rdi
	mov QWORD PTR [rcx+392], rbp
	mov QWORD PTR [rcx+456], r8
	mov QWORD PTR [rcx+520], r9
	mov rax, QWORD PTR [rcx+80]
	mov rbx, QWORD PTR [rcx+144]
	mov rdx, QWORD PTR [rcx+208]
	mov rsi, QWORD PTR [rcx+272]
	mov rdi, QWORD PTR [rcx+336]
	mov rbp, QWORD PTR [rcx+400]
	mov r8, QWORD PTR [rcx+464]
	mov r9, QWORD PTR [rcx+528]
	mov r10, rax
	shr r10, 32
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 32
	xor rax, r10
	mov r10, rbx
	shr r10, 32
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 32
	xor rbx, r10
	mov r10, rdx
	shr r10, 32
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 32
	xor rdx, r10
	mov r10, rsi
	shr r10, 32
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 32
	xor rsi, r10
	mov r10, rax
	shr r10, 16
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 48
	xor rax, r10
	mov r10, rbx
	shr r10, 16
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 48
	xor rbx, r10
	mov r10, rdi
	shr r10, 16
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 48
	xor rdi, r10
	mov r10, rbp
	shr r10, 16
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 48
	xor rbp, r10
	mov r10, rax
	shr r10, 8
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 56
	xor rax, r10
	mov r10, rdx
	shr r10, 8
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 56
	xor rdx, r10
	mov r10, rdi
	shr r10, 8
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 56
	xor rdi, r10
	mov r10, r8
	shr r10, 8
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 56
	xor r8, r10
	mov QWORD PTR [rcx+80], rax
	mov QWORD PTR [rcx+144], rbx
	mov QWORD PTR [rcx+208], rdx
	mov QWORD PTR [rcx+272], rsi
	mov QWORD PTR [rcx+336], rdi
	mov QWORD PTR [rcx+400], rbp
	mov QWORD PTR [rcx+464], r8
	mov QWORD PTR [rcx+528], r9
	mov rax, QWORD PTR [rcx+88]
	mov rbx, QWORD PTR [rcx+152]
	mov rdx, QWORD PTR [rcx+216]
	mov rsi, QWORD PTR [rcx+280]
	mov rdi, QWORD PTR [rcx+344]
	mov rbp, QWORD PTR [rcx+408]
	mov r8, QWORD PTR [rcx+472]
	mov r9, QWORD PTR [rcx+536]
	mov r10, rax
	shr r10, 32
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 32
	xor rax, r10
	mov r10, rbx
	shr r10, 32
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 32
	xor rbx, r10
	mov r10, rdx
	shr r10, 32
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 32
	xor rdx, r10
	mov r10, rsi
	shr r10, 32
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 32
	xor rsi, r10
	mov r10, rax
	shr r10, 16
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 48
	xor rax, r10
	mov r10, rbx
	shr r10, 16
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 48
	xor rbx, r10
	mov r10, rdi
	shr r10, 16
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 48
	xor rdi, r10
	mov r10, rbp
	shr r10, 16
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 48
	xor rbp, r10
	mov r10, rax
	shr r10, 8
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 56
	xor rax, r10
	mov r10, rdx
	shr r10, 8
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 56
	xor rdx, r10
	mov r10, rdi
	shr r10, 8
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 56
	xor rdi, r10
	mov r10, r8
	shr r10, 8
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 56
	xor r8, r10
	mov QWORD PTR [rcx+88], rax
	mov QWORD PTR [rcx+152], rbx
	mov QWORD PTR [rcx+216], rdx
	mov QWORD PTR [rcx+280], rsi
	mov QWORD PTR [rcx+344], rdi
	mov QWORD PTR [rcx+408], rbp
	mov QWORD PTR [rcx+472], r8
	mov QWORD PTR [rcx+536], r9
	mov rax, QWORD PTR [rcx+96]
	mov rbx, QWORD PTR [rcx+160]
	mov rdx, QWORD PTR [rcx+224]
	mov rsi, QWORD PTR [rcx+288]
	mov rdi, QWORD PTR [rcx+352]
	mov rbp, QWORD PTR [rcx+416]
	mov r8, QWORD PTR [rcx+480]
	mov r9, QWORD PTR [rcx+544]
	mov r10, rax
	shr r10, 32
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 32
	xor rax, r10
	mov r10, rbx
	shr r10, 32
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 32
	xor rbx, r10
	mov r10, rdx
	shr r10, 32
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 32
	xor rdx, r10
	mov r10, rsi
	shr r10, 32
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 32
	xor rsi, r10
	mov r10, rax
	shr r10, 16
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 48
	xor rax, r10
	mov r10, rbx
	shr r10, 16
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 48
	xor rbx, r10
	mov r10, rdi
	shr r10, 16
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 48
	xor rdi, r10
	mov r10, rbp
	shr r10, 16
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 48
	xor rbp, r10
	mov r10, rax
	shr r10, 8
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 56
	xor rax, r10
	mov r10, rdx
	shr r10, 8
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 56
	xor rdx, r10
	mov r10, rdi
	shr r10, 8
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 56
	xor rdi, r10
	mov r10, r8
	shr r10, 8
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 56
	xor r8, r10
	mov QWORD PTR [rcx+96], rax
	mov QWORD PTR [rcx+160], rbx
	mov QWORD PTR [rcx+224], rdx
	mov QWORD PTR [rcx+288], rsi
	mov QWORD PTR [rcx+352], rdi
	mov QWORD PTR [rcx+416], rbp
	mov QWORD PTR [rcx+480], r8
	mov QWORD PTR [rcx+544], r9
	mov rax, QWORD PTR [rcx+104]
	mov rbx, QWORD PTR [rcx+168]
	mov rdx, QWORD PTR [rcx+232]
	mov rsi, QWORD PTR [rcx+296]
	mov rdi, QWORD PTR [rcx+360]
	mov rbp, QWORD PTR [rcx+424]
	mov r8, QWORD PTR [rcx+488]
	mov r9, QWORD PTR [rcx+552]
	mov r10, rax
	shr r10, 32
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 32
	xor rax, r10
	mov r10, rbx
	shr r10, 32
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 32
	xor rbx, r10
	mov r10, rdx
	shr r10, 32
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 32
	xor rdx, r10
	mov r10, rsi
	shr r10, 32
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 32
	xor rsi, r10
	mov r10, rax
	shr r10, 16
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 48
	xor rax, r10
	mov r10, rbx
	shr r10, 16
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 48
	xor rbx, r10
	mov r10, rdi
	shr r10, 16
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 48
	xor rdi, r10
	mov r10, rbp
	shr r10, 16
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 48
	xor rbp, r10
	mov r10, rax
	shr r10, 8
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 56
	xor rax, r10
	mov r10, rdx
	shr r10, 8
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 56
	xor rdx, r10
	mov r10, rdi
	shr r10, 8
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 56
	xor rdi, r10
	mov r10, r8
	shr r10, 8
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 56
	xor r8, r10
	mov QWORD PTR [rcx+104], rax
	mov QWORD PTR [rcx+168], rbx
	mov QWORD PTR [rcx+232], rdx
	mov QWORD PTR [rcx+296], rsi
	mov QWORD PTR [rcx+360], rdi
	mov QWORD PTR [rcx+424], rbp
	mov QWORD PTR [rcx+488], r8
	mov QWORD PTR [rcx+552], r9
	mov rax, QWORD PTR [rcx+112]
	mov rbx, QWORD PTR [rcx+176]
	mov rdx, QWORD PTR [rcx+240]
	mov rsi, QWORD PTR [rcx+304]
	mov rdi, QWORD PTR [rcx+368]
	mov rbp, QWORD PTR [rcx+432]
	mov r8, QWORD PTR [rcx+496]
	mov r9, QWORD PTR [rcx+560]
	mov r10, rax
	shr r10, 32
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 32
	xor rax, r10
	mov r10, rbx
	shr r10, 32
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 32
	xor rbx, r10
	mov r10, rdx
	shr r10, 32
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 32
	xor rdx, r10
	mov r10, rsi
	shr r10, 32
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 32
	xor rsi, r10
	mov r10, rax
	shr r10, 16
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 48
	xor rax, r10
	mov r10, rbx
	shr r10, 16
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 48
	xor rbx, r10
	mov r10, rdi
	shr r10, 16
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 48
	xor rdi, r10
	mov r10, rbp
	shr r10, 16
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 48
	xor rbp, r10
	mov r10, rax
	shr r10, 8
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 56
	xor rax, r10
	mov r10, rdx
	shr r10, 8
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 56
	xor rdx, r10
	mov r10, rdi
	shr r10, 8
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 56
	xor rdi, r10
	mov r10, r8
	shr r10, 8
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 56
	xor r8, r10
	mov QWORD PTR [rcx+112], rax
	mov QWORD PTR [rcx+176], rbx
	mov QWORD PTR [rcx+240], rdx
	mov QWORD PTR [rcx+304], rsi
	mov QWORD PTR [rcx+368], rdi
	mov QWORD PTR [rcx+432], rbp
	mov QWORD PTR [rcx+496], r8
	mov QWORD PTR [rcx+560], r9
	mov rax, QWORD PTR [rcx+120]
	mov rbx, QWORD PTR [rcx+184]
	mov rdx, QWORD PTR [rcx+248]
	mov rsi, QWORD PTR [rcx+312]
	mov rdi, QWORD PTR [rcx+376]
	mov rbp, QWORD PTR [rcx+440]
	mov r8, QWORD PTR [rcx+504]
	mov r9, QWORD PTR [rcx+568]
	mov r10, rax
	shr r10, 32
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 32
	xor rax, r10
	mov r10, rbx
	shr r10, 32
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 32
	xor rbx, r10
	mov r10, rdx
	shr r10, 32
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 32
	xor rdx, r10
	mov r10, rsi
	shr r10, 32
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 32
	xor rsi, r10
	mov r10, rax
	shr r10, 16
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 48
	xor rax, r10
	mov r10, rbx
	shr r10, 16
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 48
	xor rbx, r10
	mov r10, rdi
	shr r10, 16
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 48
	xor rdi, r10
	mov r10, rbp
	shr r10, 16
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 48
	xor rbp, r10
	mov r10, rax
	shr r10, 8
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 56
	xor rax, r10
	mov r10, rdx
	shr r10, 8
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 56
	xor rdx, r10
	mov r10, rdi
	shr r10, 8
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 56
	xor rdi, r10
	mov r10, r8
	shr r10, 8
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 56
	xor r8, r10
	mov QWORD PTR [rcx+120], rax
	mov QWORD PTR [rcx+184], rbx
	mov QWORD PTR [rcx+248], rdx
	mov QWORD PTR [rcx+312], rsi
	mov QWORD PTR [rcx+376], rdi
	mov QWORD PTR [rcx+440], rbp
	mov QWORD PTR [rcx+504], r8
	mov QWORD PTR [rcx+568], r9
	movabs r13, 1085102592571150095
	movabs r14, 3689348814741910323
	movabs r15, 6148914691236517205
	mov rax, QWORD PTR [rcx+64]
	mov rbx, QWORD PTR [rcx+72]
	mov rdx, QWORD PTR [rcx+80]
	mov rsi, QWORD PTR [rcx+88]
	mov rdi, QWORD PTR [rcx+96]
	mov rbp, QWORD PTR [rcx+104]
	mov r8, QWORD PTR [rcx+112]
	mov r9, QWORD PTR [rcx+120]
	mov r10, rax
	shr r10, 4
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 60
	xor rax, r10
	mov r10, rbx
	shr r10, 4
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 60
	xor rbx, r10
	mov r10, rdx
	shr r10, 4
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 60
	xor rdx, r10
	mov r10, rsi
	shr r10, 4
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 60
	xor rsi, r10
	mov r10, rax
	shr r10, 2
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 62
	xor rax, r10
	mov r10, rbx
	shr r10, 2
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 62
	xor rbx, r10
	mov r10, rdi
	shr r10, 2
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 62
	xor rdi, r10
	mov r10, rbp
	shr r10, 2
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 62
	xor rbp, r10
	mov r10, rax
	shr r10, 1
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 63
	xor rax, r10
	mov r10, rdx
	shr r10, 1
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 63
	xor rdx, r10
	mov r10, rdi
	shr r10, 1
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 63
	xor rdi, r10
	mov r10, r8
	shr r10, 1
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 63
	xor r8, r10
	mov QWORD PTR [rcx+64], rax
	mov QWORD PTR [rcx+72], rbx
	mov QWORD PTR [rcx+80], rdx
	mov QWORD PTR [rcx+88], rsi
	mov QWORD PTR [rcx+96], rdi
	mov QWORD PTR [rcx+104], rbp
	mov QWORD PTR [rcx+112], r8
	mov QWORD PTR [rcx+120], r9
	mov rax, QWORD PTR [rcx+128]
	mov rbx, QWORD PTR [rcx+136]
	mov rdx, QWORD PTR [rcx+144]
	mov rsi, QWORD PTR [rcx+152]
	mov rdi, QWORD PTR [rcx+160]
	mov rbp, QWORD PTR [rcx+168]
	mov r8, QWORD PTR [rcx+176]
	mov r9, QWORD PTR [rcx+184]
	mov r10, rax
	shr r10, 4
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 60
	xor rax, r10
	mov r10, rbx
	shr r10, 4
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 60
	xor rbx, r10
	mov r10, rdx
	shr r10, 4
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 60
	xor rdx, r10
	mov r10, rsi
	shr r10, 4
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 60
	xor rsi, r10
	mov r10, rax
	shr r10, 2
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 62
	xor rax, r10
	mov r10, rbx
	shr r10, 2
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 62
	xor rbx, r10
	mov r10, rdi
	shr r10, 2
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 62
	xor rdi, r10
	mov r10, rbp
	shr r10, 2
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 62
	xor rbp, r10
	mov r10, rax
	shr r10, 1
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 63
	xor rax, r10
	mov r10, rdx
	shr r10, 1
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 63
	xor rdx, r10
	mov r10, rdi
	shr r10, 1
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 63
	xor rdi, r10
	mov r10, r8
	shr r10, 1
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 63
	xor r8, r10
	mov QWORD PTR [rcx+128], rax
	mov QWORD PTR [rcx+136], rbx
	mov QWORD PTR [rcx+144], rdx
	mov QWORD PTR [rcx+152], rsi
	mov QWORD PTR [rcx+160], rdi
	mov QWORD PTR [rcx+168], rbp
	mov QWORD PTR [rcx+176], r8
	mov QWORD PTR [rcx+184], r9
	mov rax, QWORD PTR [rcx+192]
	mov rbx, QWORD PTR [rcx+200]
	mov rdx, QWORD PTR [rcx+208]
	mov rsi, QWORD PTR [rcx+216]
	mov rdi, QWORD PTR [rcx+224]
	mov rbp, QWORD PTR [rcx+232]
	mov r8, QWORD PTR [rcx+240]
	mov r9, QWORD PTR [rcx+248]
	mov r10, rax
	shr r10, 4
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 60
	xor rax, r10
	mov r10, rbx
	shr r10, 4
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 60
	xor rbx, r10
	mov r10, rdx
	shr r10, 4
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 60
	xor rdx, r10
	mov r10, rsi
	shr r10, 4
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 60
	xor rsi, r10
	mov r10, rax
	shr r10, 2
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 62
	xor rax, r10
	mov r10, rbx
	shr r10, 2
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 62
	xor rbx, r10
	mov r10, rdi
	shr r10, 2
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 62
	xor rdi, r10
	mov r10, rbp
	shr r10, 2
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 62
	xor rbp, r10
	mov r10, rax
	shr r10, 1
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 63
	xor rax, r10
	mov r10, rdx
	shr r10, 1
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 63
	xor rdx, r10
	mov r10, rdi
	shr r10, 1
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 63
	xor rdi, r10
	mov r10, r8
	shr r10, 1
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 63
	xor r8, r10
	mov QWORD PTR [rcx+192], rax
	mov QWORD PTR [rcx+200], rbx
	mov QWORD PTR [rcx+208], rdx
	mov QWORD PTR [rcx+216], rsi
	mov QWORD PTR [rcx+224], rdi
	mov QWORD PTR [rcx+232], rbp
	mov QWORD PTR [rcx+240], r8
	mov QWORD PTR [rcx+248], r9
	mov rax, QWORD PTR [rcx+256]
	mov rbx, QWORD PTR [rcx+264]
	mov rdx, QWORD PTR [rcx+272]
	mov rsi, QWORD PTR [rcx+280]
	mov rdi, QWORD PTR [rcx+288]
	mov rbp, QWORD PTR [rcx+296]
	mov r8, QWORD PTR [rcx+304]
	mov r9, QWORD PTR [rcx+312]
	mov r10, rax
	shr r10, 4
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 60
	xor rax, r10
	mov r10, rbx
	shr r10, 4
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 60
	xor rbx, r10
	mov r10, rdx
	shr r10, 4
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 60
	xor rdx, r10
	mov r10, rsi
	shr r10, 4
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 60
	xor rsi, r10
	mov r10, rax
	shr r10, 2
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 62
	xor rax, r10
	mov r10, rbx
	shr r10, 2
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 62
	xor rbx, r10
	mov r10, rdi
	shr r10, 2
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 62
	xor rdi, r10
	mov r10, rbp
	shr r10, 2
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 62
	xor rbp, r10
	mov r10, rax
	shr r10, 1
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 63
	xor rax, r10
	mov r10, rdx
	shr r10, 1
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 63
	xor rdx, r10
	mov r10, rdi
	shr r10, 1
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 63
	xor rdi, r10
	mov r10, r8
	shr r10, 1
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 63
	xor r8, r10
	mov QWORD PTR [rcx+256], rax
	mov QWORD PTR [rcx+264], rbx
	mov QWORD PTR [rcx+272], rdx
	mov QWORD PTR [rcx+280], rsi
	mov QWORD PTR [rcx+288], rdi
	mov QWORD PTR [rcx+296], rbp
	mov QWORD PTR [rcx+304], r8
	mov QWORD PTR [rcx+312], r9
	mov rax, QWORD PTR [rcx+320]
	mov rbx, QWORD PTR [rcx+328]
	mov rdx, QWORD PTR [rcx+336]
	mov rsi, QWORD PTR [rcx+344]
	mov rdi, QWORD PTR [rcx+352]
	mov rbp, QWORD PTR [rcx+360]
	mov r8, QWORD PTR [rcx+368]
	mov r9, QWORD PTR [rcx+376]
	mov r10, rax
	shr r10, 4
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 60
	xor rax, r10
	mov r10, rbx
	shr r10, 4
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 60
	xor rbx, r10
	mov r10, rdx
	shr r10, 4
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 60
	xor rdx, r10
	mov r10, rsi
	shr r10, 4
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 60
	xor rsi, r10
	mov r10, rax
	shr r10, 2
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 62
	xor rax, r10
	mov r10, rbx
	shr r10, 2
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 62
	xor rbx, r10
	mov r10, rdi
	shr r10, 2
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 62
	xor rdi, r10
	mov r10, rbp
	shr r10, 2
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 62
	xor rbp, r10
	mov r10, rax
	shr r10, 1
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 63
	xor rax, r10
	mov r10, rdx
	shr r10, 1
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 63
	xor rdx, r10
	mov r10, rdi
	shr r10, 1
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 63
	xor rdi, r10
	mov r10, r8
	shr r10, 1
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 63
	xor r8, r10
	mov QWORD PTR [rcx+320], rax
	mov QWORD PTR [rcx+328], rbx
	mov QWORD PTR [rcx+336], rdx
	mov QWORD PTR [rcx+344], rsi
	mov QWORD PTR [rcx+352], rdi
	mov QWORD PTR [rcx+360], rbp
	mov QWORD PTR [rcx+368], r8
	mov QWORD PTR [rcx+376], r9
	mov rax, QWORD PTR [rcx+384]
	mov rbx, QWORD PTR [rcx+392]
	mov rdx, QWORD PTR [rcx+400]
	mov rsi, QWORD PTR [rcx+408]
	mov rdi, QWORD PTR [rcx+416]
	mov rbp, QWORD PTR [rcx+424]
	mov r8, QWORD PTR [rcx+432]
	mov r9, QWORD PTR [rcx+440]
	mov r10, rax
	shr r10, 4
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 60
	xor rax, r10
	mov r10, rbx
	shr r10, 4
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 60
	xor rbx, r10
	mov r10, rdx
	shr r10, 4
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 60
	xor rdx, r10
	mov r10, rsi
	shr r10, 4
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 60
	xor rsi, r10
	mov r10, rax
	shr r10, 2
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 62
	xor rax, r10
	mov r10, rbx
	shr r10, 2
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 62
	xor rbx, r10
	mov r10, rdi
	shr r10, 2
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 62
	xor rdi, r10
	mov r10, rbp
	shr r10, 2
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 62
	xor rbp, r10
	mov r10, rax
	shr r10, 1
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 63
	xor rax, r10
	mov r10, rdx
	shr r10, 1
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 63
	xor rdx, r10
	mov r10, rdi
	shr r10, 1
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 63
	xor rdi, r10
	mov r10, r8
	shr r10, 1
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 63
	xor r8, r10
	mov QWORD PTR [rcx+384], rax
	mov QWORD PTR [rcx+392], rbx
	mov QWORD PTR [rcx+400], rdx
	mov QWORD PTR [rcx+408], rsi
	mov QWORD PTR [rcx+416], rdi
	mov QWORD PTR [rcx+424], rbp
	mov QWORD PTR [rcx+432], r8
	mov QWORD PTR [rcx+440], r9
	mov rax, QWORD PTR [rcx+448]
	mov rbx, QWORD PTR [rcx+456]
	mov rdx, QWORD PTR [rcx+464]
	mov rsi, QWORD PTR [rcx+472]
	mov rdi, QWORD PTR [rcx+480]
	mov rbp, QWORD PTR [rcx+488]
	mov r8, QWORD PTR [rcx+496]
	mov r9, QWORD PTR [rcx+504]
	mov r10, rax
	shr r10, 4
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 60
	xor rax, r10
	mov r10, rbx
	shr r10, 4
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 60
	xor rbx, r10
	mov r10, rdx
	shr r10, 4
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 60
	xor rdx, r10
	mov r10, rsi
	shr r10, 4
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 60
	xor rsi, r10
	mov r10, rax
	shr r10, 2
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 62
	xor rax, r10
	mov r10, rbx
	shr r10, 2
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 62
	xor rbx, r10
	mov r10, rdi
	shr r10, 2
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 62
	xor rdi, r10
	mov r10, rbp
	shr r10, 2
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 62
	xor rbp, r10
	mov r10, rax
	shr r10, 1
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 63
	xor rax, r10
	mov r10, rdx
	shr r10, 1
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 63
	xor rdx, r10
	mov r10, rdi
	shr r10, 1
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 63
	xor rdi, r10
	mov r10, r8
	shr r10, 1
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 63
	xor r8, r10
	mov QWORD PTR [rcx+448], rax
	mov QWORD PTR [rcx+456], rbx
	mov QWORD PTR [rcx+464], rdx
	mov QWORD PTR [rcx+472], rsi
	mov QWORD PTR [rcx+480], rdi
	mov QWORD PTR [rcx+488], rbp
	mov QWORD PTR [rcx+496], r8
	mov QWORD PTR [rcx+504], r9
	mov rax, QWORD PTR [rcx+512]
	mov rbx, QWORD PTR [rcx+520]
	mov rdx, QWORD PTR [rcx+528]
	mov rsi, QWORD PTR [rcx+536]
	mov rdi, QWORD PTR [rcx+544]
	mov rbp, QWORD PTR [rcx+552]
	mov r8, QWORD PTR [rcx+560]
	mov r9, QWORD PTR [rcx+568]
	mov r10, rax
	shr r10, 4
	xor r10, rdi
	and r10, r13
	xor rdi, r10
	ror r10, 60
	xor rax, r10
	mov r10, rbx
	shr r10, 4
	xor r10, rbp
	and r10, r13
	xor rbp, r10
	ror r10, 60
	xor rbx, r10
	mov r10, rdx
	shr r10, 4
	xor r10, r8
	and r10, r13
	xor r8, r10
	ror r10, 60
	xor rdx, r10
	mov r10, rsi
	shr r10, 4
	xor r10, r9
	and r10, r13
	xor r9, r10
	ror r10, 60
	xor rsi, r10
	mov r10, rax
	shr r10, 2
	xor r10, rdx
	and r10, r14
	xor rdx, r10
	ror r10, 62
	xor rax, r10
	mov r10, rbx
	shr r10, 2
	xor r10, rsi
	and r10, r14
	xor rsi, r10
	ror r10, 62
	xor rbx, r10
	mov r10, rdi
	shr r10, 2
	xor r10, r8
	and r10, r14
	xor r8, r10
	ror r10, 62
	xor rdi, r10
	mov r10, rbp
	shr r10, 2
	xor r10, r9
	and r10, r14
	xor r9, r10
	ror r10, 62
	xor rbp, r10
	mov r10, rax
	shr r10, 1
	xor r10, rbx
	and r10, r15
	xor rbx, r10
	ror r10, 63
	xor rax, r10
	mov r10, rdx
	shr r10, 1
	xor r10, rsi
	and r10, r15
	xor rsi, r10
	ror r10, 63
	xor rdx, r10
	mov r10, rdi
	shr r10, 1
	xor r10, rbp
	and r10, r15
	xor rbp, r10
	ror r10, 63
	xor rdi, r10
	mov r10, r8
	shr r10, 1
	xor r10, r9
	and r10, r15
	xor r9, r10
	ror r10, 63
	xor r8, r10
	mov QWORD PTR [rcx+512], rax
	mov QWORD PTR [rcx+520], rbx
	mov QWORD PTR [rcx+528], rdx
	mov QWORD PTR [rcx+536], rsi
	mov QWORD PTR [rcx+544], rdi
	mov QWORD PTR [rcx+552], rbp
	mov QWORD PTR [rcx+560], r8
	mov QWORD PTR [rcx+568], r9
	ret
	.cfi_endproc
	.p2align 6
