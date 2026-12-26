// The functions of `src/internal/vg_triple_des_rounds_64.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_rounds_64:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
20:
	mov rax, QWORD PTR [rcx+656]
	mov r15, QWORD PTR [rax]
	mov rdx, QWORD PTR [rcx+664]
	add rax, rdx
	mov QWORD PTR [rcx+656], rax
	ror r15, 48
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+72]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+568]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+504]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+440]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+376]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+312]
	movq xmm0, r15
	mov r8, rbx
	xor r8, -1
	and r8, r14
	mov r9, rdx
	xor r9, r8
	mov r10, rsi
	or r10, rax
	mov r11, r14
	xor r11, rsi
	mov r12, r10
	and r12, r11
	mov r13, rdx
	xor r13, r12
	mov r15, r9
	xor r15, -1
	and r15, r13
	mov QWORD PTR [rcx], rdi
	mov rdi, rbx
	xor rdi, rax
	mov QWORD PTR [rcx+8], r10
	mov r10, rsi
	xor r10, rdi
	xor r10, -1
	and r10, r9
	or r12, rax
	xor r10, r12
	mov r12, r15
	xor r12, -1
	and r12, r10
	or rax, r14
	mov QWORD PTR [rcx+16], r12
	mov r12, r10
	or r12, rax
	xor r13, -1
	and r13, rbx
	mov QWORD PTR [rcx+24], rbx
	mov rbx, r12
	xor rbx, r13
	xor rax, -1
	and rax, rdx
	xor rax, r13
	xor r11, -1
	and r11, rdi
	or rax, r11
	xor r8, -1
	and r8, rsi
	mov rsi, r9
	xor rsi, r12
	xor r8, -1
	and r8, rsi
	mov rsi, r8
	xor rsi, -1
	and r10, QWORD PTR [rcx+8]
	xor rsi, r10
	or rbx, QWORD PTR [rcx]
	xor rbx, QWORD PTR [rcx]
	xor rbx, rsi
	xor r8, rdi
	or r13, r8
	xor r13, QWORD PTR [rcx+8]
	xor r14, r13
	xor rsi, r14
	or r15, QWORD PTR [rcx]
	xor r15, rsi
	xor r12, QWORD PTR [rcx+8]
	or r12, rax
	xor r12, r14
	or rdi, rsi
	xor rdi, r12
	mov rsi, QWORD PTR [rcx+16]
	or rsi, QWORD PTR [rcx]
	xor rsi, rdi
	or r9, QWORD PTR [rcx+24]
	xor r12, -1
	and r12, r9
	and r14, QWORD PTR [rcx+16]
	xor r12, r14
	or r12, QWORD PTR [rcx]
	xor r12, rax
	mov rax, r12
	mov rdx, rsi
	mov rsi, r15
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+128]
	mov QWORD PTR [rcx+128], rax
	xor rbx, QWORD PTR [rcx+144]
	mov QWORD PTR [rcx+144], rbx
	xor rdx, QWORD PTR [rcx+528]
	mov QWORD PTR [rcx+528], rdx
	xor rsi, QWORD PTR [rcx+544]
	mov QWORD PTR [rcx+544], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+376]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+312]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+248]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+184]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+120]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+552]
	movq xmm0, r15
	mov r8, rdi
	xor r8, rbx
	mov r9, rax
	xor r9, -1
	and r9, r14
	xor r9, -1
	and r9, rbx
	mov r10, rdi
	or r10, r9
	mov r11, rax
	xor r11, -1
	and r11, r8
	mov r12, r14
	and r12, r8
	xor rbx, r12
	mov r12, r11
	xor r12, -1
	and r12, rbx
	mov r13, rsi
	and r13, rax
	xor r9, r11
	and r9, r10
	mov r11, r13
	xor r11, -1
	and r11, r9
	mov r15, rsi
	and r15, r9
	xor r14, -1
	xor r14, r15
	xor rax, r8
	mov QWORD PTR [rcx], r12
	mov r12, r13
	xor r12, -1
	and r12, rax
	mov QWORD PTR [rcx+8], r8
	mov r8, r14
	xor r8, r12
	xor r11, -1
	and r11, rdx
	xor r11, r8
	xor r12, -1
	and r12, rdi
	xor rbx, r12
	or r14, rbx
	xor r14, rbx
	xor rsi, rax
	xor r14, rsi
	mov rdi, rdx
	xor rdi, -1
	and rdi, r10
	xor rdi, r14
	xor r15, r12
	or rsi, r15
	xor r10, r8
	or r13, r10
	mov r15, rsi
	xor r15, r13
	xor r9, r8
	xor r14, r9
	and r13, r14
	and rsi, QWORD PTR [rcx+8]
	xor r13, rsi
	mov rsi, r13
	or rsi, rdx
	xor rsi, r15
	xor rbx, -1
	and rbx, r13
	or rax, r10
	xor rbx, rax
	or rdx, QWORD PTR [rcx]
	xor rdx, rbx
	mov rax, rdx
	mov rbx, rsi
	mov rdx, r11
	mov rsi, rdi
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+464]
	mov QWORD PTR [rcx+464], rax
	xor rbx, QWORD PTR [rcx+496]
	mov QWORD PTR [rcx+496], rbx
	xor rdx, QWORD PTR [rcx+320]
	mov QWORD PTR [rcx+320], rdx
	xor rsi, QWORD PTR [rcx+288]
	mov QWORD PTR [rcx+288], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+120]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+552]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+488]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+424]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+360]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+296]
	movq xmm0, r15
	mov r8, rdi
	xor r8, -1
	and r8, r14
	mov r9, rsi
	xor r9, rax
	mov r10, r8
	or r10, r9
	mov r11, rdx
	xor r11, rax
	mov r12, r14
	xor r12, -1
	and r12, r11
	mov r13, r10
	xor r13, r12
	mov r15, rdi
	xor r15, r9
	mov QWORD PTR [rcx], r8
	mov r8, rax
	xor r8, -1
	and r8, r15
	xor r10, r8
	mov r8, r10
	xor r8, -1
	and r8, r13
	mov QWORD PTR [rcx+8], r8
	mov r8, rax
	and r8, r13
	or r8, rdx
	and r8, r14
	xor r8, r15
	mov QWORD PTR [rcx+16], r15
	mov r15, rbx
	xor r15, -1
	and r15, r13
	xor r15, r8
	and r9, r11
	mov r11, r14
	xor r11, rdx
	mov QWORD PTR [rcx+24], r15
	mov r15, r10
	xor r15, r11
	or r15, rsi
	xor r9, -1
	and r9, r15
	or r12, r11
	mov r11, r12
	xor r11, -1
	and r11, r8
	and rax, rdx
	mov r15, rdi
	xor r15, -1
	and r15, rax
	xor r11, r15
	and r10, r11
	or rax, QWORD PTR [rcx+16]
	xor r10, -1
	and r10, rax
	xor r14, r10
	and r9, rbx
	xor r9, r14
	xor r13, -1
	or rdi, r13
	or rsi, rdi
	xor rsi, QWORD PTR [rcx+16]
	xor r12, rsi
	mov rdi, QWORD PTR [rcx+8]
	xor rdi, -1
	and rdi, rbx
	xor rdi, r12
	and rdx, r13
	xor r8, rdx
	or rsi, r8
	xor r14, QWORD PTR [rcx]
	xor rsi, r14
	or r11, rbx
	xor r11, rsi
	mov rax, QWORD PTR [rcx+24]
	mov rbx, r11
	mov rdx, r9
	mov rsi, rdi
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+240]
	mov QWORD PTR [rcx+240], rax
	xor rbx, QWORD PTR [rcx+192]
	mov QWORD PTR [rcx+192], rbx
	xor rdx, QWORD PTR [rcx+96]
	mov QWORD PTR [rcx+96], rdx
	xor rsi, QWORD PTR [rcx+80]
	mov QWORD PTR [rcx+80], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+360]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+296]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+232]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+168]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+104]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+536]
	movq xmm0, r15
	xor r14, rsi
	xor rsi, rbx
	mov r8, rdi
	or r8, rdx
	xor r8, rbx
	xor r8, -1
	and r8, rsi
	mov r9, rdi
	xor r9, -1
	and r9, rsi
	mov r10, rdx
	xor r10, r9
	mov r11, r14
	or r11, r10
	or r11, r8
	xor r11, r8
	mov r12, rdi
	xor r12, r11
	and r10, r12
	or rsi, r10
	xor rsi, r10
	xor r14, r12
	xor rsi, -1
	and rsi, r14
	xor r8, rsi
	xor rdi, rdx
	or rbx, r9
	xor r14, rbx
	mov rbx, rdi
	xor rbx, -1
	and rbx, r14
	xor r11, rbx
	mov rbx, r8
	xor rbx, -1
	and rbx, rax
	xor rbx, r11
	xor r11, -1
	mov r9, rax
	xor r9, -1
	and r9, r8
	xor r9, r11
	xor r8, r11
	xor rdi, -1
	and rdi, r8
	or r10, rdi
	xor r14, r10
	mov r10, r12
	or r10, rax
	xor r10, r14
	and rax, r12
	xor rax, r14
	mov QWORD PTR [rcx], rbx
	mov rbx, r10
	mov rdx, r9
	mov rsi, QWORD PTR [rcx]
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+560]
	mov QWORD PTR [rcx+560], rax
	xor rbx, QWORD PTR [rcx+480]
	mov QWORD PTR [rcx+480], rbx
	xor rdx, QWORD PTR [rcx+336]
	mov QWORD PTR [rcx+336], rdx
	xor rsi, QWORD PTR [rcx+448]
	mov QWORD PTR [rcx+448], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+104]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+536]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+472]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+408]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+344]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+280]
	movq xmm0, r15
	mov r8, r14
	or r8, rsi
	mov r9, rax
	xor r9, -1
	and r9, r8
	mov r10, r14
	xor r10, r9
	mov r11, rsi
	xor r11, r10
	mov r12, rdx
	or r12, r11
	or r9, rdx
	xor r9, rdx
	xor rsi, r9
	mov r9, rbx
	and r9, rsi
	or r11, r14
	xor r9, r11
	xor r9, rdx
	xor rax, r9
	mov r13, r10
	or r13, rax
	mov r15, rbx
	and r15, r13
	mov QWORD PTR [rcx], r8
	mov r8, r10
	xor r8, r15
	mov QWORD PTR [rcx+8], r10
	mov r10, rdx
	and r10, r11
	xor r8, r10
	or r13, r14
	xor r13, r14
	mov r10, rsi
	xor r10, r13
	xor rbx, r12
	xor r10, -1
	and r10, rbx
	xor r10, -1
	or r10, rdi
	xor r10, rdi
	xor r10, r9
	mov r9, r15
	xor r9, -1
	and r9, rsi
	xor r13, rbx
	or r13, r8
	xor r9, -1
	and r9, r13
	mov r13, r9
	xor r13, -1
	and r13, r12
	and rax, r9
	xor rbx, rax
	and r11, rsi
	or r11, rbx
	xor r15, r11
	and r15, rdi
	xor r15, r8
	xor r14, QWORD PTR [rcx]
	xor r9, r14
	and rdx, rbx
	xor r9, rdx
	or r13, rdi
	xor r13, r9
	xor rsi, r12
	xor r9, -1
	and r9, rsi
	xor rbx, QWORD PTR [rcx+8]
	xor r9, rbx
	and r12, rdi
	xor r12, r9
	mov rax, r15
	mov rbx, r10
	mov rdx, r12
	mov rsi, r13
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+432]
	mov QWORD PTR [rcx+432], rax
	xor rbx, QWORD PTR [rcx+512]
	mov QWORD PTR [rcx+512], rbx
	xor rdx, QWORD PTR [rcx+224]
	mov QWORD PTR [rcx+224], rdx
	xor rsi, QWORD PTR [rcx+112]
	mov QWORD PTR [rcx+112], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+344]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+280]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+216]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+152]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+88]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+520]
	movq xmm0, r15
	mov r8, rdi
	xor r8, rbx
	mov r9, rdi
	or r9, rax
	and r9, r14
	xor r8, r9
	mov r10, rax
	xor r10, r8
	mov r11, r10
	xor r11, -1
	and r11, rbx
	and r10, r14
	mov r12, rdi
	xor r12, r10
	mov r13, r14
	xor r13, rsi
	mov r15, r12
	or r15, r13
	mov QWORD PTR [rcx], r10
	mov r10, r8
	xor r10, r15
	mov QWORD PTR [rcx+8], r8
	mov r8, rsi
	and r8, r10
	mov QWORD PTR [rcx+16], r14
	mov r14, rax
	xor r14, -1
	and r14, r8
	or r12, r11
	mov QWORD PTR [rcx+24], r11
	mov r11, r14
	xor r11, r12
	mov QWORD PTR [rcx+32], r14
	mov r14, r11
	and r14, rdx
	xor r14, r10
	xor r15, rdi
	mov QWORD PTR [rcx+40], r14
	mov r14, r15
	xor r14, -1
	and r14, rax
	xor rsi, r14
	mov r14, r8
	xor r14, -1
	and r14, rbx
	or r14, rsi
	or rdi, r13
	xor r11, rdi
	or r9, r14
	xor r11, r9
	or r10, QWORD PTR [rcx+16]
	and r12, r10
	xor r12, rsi
	mov r10, QWORD PTR [rcx+32]
	xor r10, -1
	and r10, r12
	mov r9, QWORD PTR [rcx+24]
	or r9, rdx
	xor r9, r10
	xor r12, QWORD PTR [rcx+8]
	xor r12, -1
	and r12, rbx
	xor rdi, -1
	xor r15, rdi
	xor r12, r15
	or r12, rdx
	xor r12, rdx
	xor r12, r11
	xor rax, QWORD PTR [rcx]
	xor rsi, QWORD PTR [rcx+16]
	and rax, rsi
	xor r8, r15
	xor rax, r8
	xor rdx, -1
	and rdx, r14
	xor rdx, rax
	mov rax, QWORD PTR [rcx+40]
	mov rbx, r9
	mov QWORD PTR [rcx+16], rdx
	mov rdx, r12
	mov rsi, QWORD PTR [rcx+16]
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+400]
	mov QWORD PTR [rcx+400], rax
	xor rbx, QWORD PTR [rcx+416]
	mov QWORD PTR [rcx+416], rbx
	xor rdx, QWORD PTR [rcx+256]
	mov QWORD PTR [rcx+256], rdx
	xor rsi, QWORD PTR [rcx+368]
	mov QWORD PTR [rcx+368], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+88]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+520]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+456]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+392]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+328]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+264]
	movq xmm0, r15
	mov r8, rdx
	xor r8, rbx
	mov r9, rsi
	xor r9, r8
	mov r10, rax
	and r10, r9
	mov r11, rdx
	and r11, r8
	mov r12, rdi
	xor r12, r11
	mov r13, r10
	and r13, r12
	mov r15, rax
	and r15, r11
	mov QWORD PTR [rcx], r11
	mov r11, rsi
	xor r11, r15
	mov QWORD PTR [rcx+8], rsi
	mov rsi, r12
	or rsi, r11
	xor r8, rax
	mov QWORD PTR [rcx+16], rax
	mov rax, rsi
	xor rax, r8
	mov QWORD PTR [rcx+24], rsi
	mov rsi, r13
	xor rsi, -1
	and rsi, r14
	xor rsi, rax
	xor r9, -1
	and r9, rbx
	mov rax, r12
	or rax, r9
	xor r11, r10
	xor rax, r11
	xor r10, r8
	or rdx, r10
	xor rdx, r10
	mov r8, rdx
	xor r8, -1
	and r8, r12
	xor rbx, r11
	xor r8, rbx
	xor r15, -1
	and r15, r10
	or rdx, r15
	mov r10, rdi
	xor r10, QWORD PTR [rcx+24]
	and r10, r8
	xor r10, rdx
	mov rbx, r10
	and rbx, r14
	xor rbx, r8
	or r12, QWORD PTR [rcx+8]
	xor r12, QWORD PTR [rcx+8]
	or r15, r12
	or r8, QWORD PTR [rcx]
	and r15, r8
	xor r10, r15
	xor r9, rdx
	and r9, QWORD PTR [rcx+16]
	or r13, r9
	xor r15, r13
	mov r9, r14
	xor r9, -1
	and r9, r15
	xor r9, rax
	and rdi, r13
	xor rax, -1
	xor rdi, rax
	xor r15, rdi
	or r10, r14
	xor r10, r15
	mov rax, rsi
	mov rdx, r10
	mov rsi, r9
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+176]
	mov QWORD PTR [rcx+176], rax
	xor rbx, QWORD PTR [rcx+208]
	mov QWORD PTR [rcx+208], rbx
	xor rdx, QWORD PTR [rcx+352]
	mov QWORD PTR [rcx+352], rdx
	xor rsi, QWORD PTR [rcx+64]
	mov QWORD PTR [rcx+64], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+328]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+264]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+200]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+136]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+72]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+568]
	movq xmm0, r15
	mov r8, rdi
	xor r8, -1
	and r8, rsi
	mov r9, rsi
	xor r9, -1
	and r9, rbx
	xor r9, rdx
	mov r10, r14
	and r10, r9
	mov r11, r8
	xor r11, -1
	and r11, r10
	mov r12, r9
	xor r12, -1
	and r12, rdi
	mov r13, r14
	or r13, r12
	mov r15, rsi
	xor r15, -1
	and r15, rdi
	xor r15, rbx
	mov QWORD PTR [rcx], rdx
	mov rdx, r13
	and rdx, r15
	or r10, rdx
	xor r9, -1
	xor rdx, r9
	xor r13, -1
	and r13, rsi
	xor rdx, r13
	xor r8, rdx
	mov r13, r11
	or r13, rax
	xor r13, r8
	xor r8, r14
	mov rsi, rbx
	and rsi, r8
	xor rdx, rdi
	xor rsi, rdx
	xor r12, rsi
	xor rsi, r10
	or rdi, rsi
	xor rbx, r8
	xor rdi, rbx
	and r10, rax
	xor r10, rdi
	xor r15, r12
	or rdx, QWORD PTR [rcx]
	xor rdx, r15
	xor r14, rdx
	and r14, rax
	xor r14, r12
	or r15, QWORD PTR [rcx]
	xor r15, QWORD PTR [rcx]
	and rdi, r15
	xor r11, rdx
	xor rdi, r11
	or rdi, rax
	xor rdi, r12
	mov rax, r14
	mov rbx, r10
	mov rdx, r13
	mov rsi, rdi
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+272]
	mov QWORD PTR [rcx+272], rax
	xor rbx, QWORD PTR [rcx+160]
	mov QWORD PTR [rcx+160], rbx
	xor rdx, QWORD PTR [rcx+384]
	mov QWORD PTR [rcx+384], rdx
	xor rsi, QWORD PTR [rcx+304]
	mov QWORD PTR [rcx+304], rsi
	mov rax, QWORD PTR [rcx+656]
	mov r15, QWORD PTR [rax]
	mov rdx, QWORD PTR [rcx+664]
	add rax, rdx
	mov QWORD PTR [rcx+656], rax
	ror r15, 48
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+64]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+560]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+496]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+432]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+368]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+304]
	movq xmm0, r15
	mov r8, rbx
	xor r8, -1
	and r8, r14
	mov r9, rdx
	xor r9, r8
	mov r10, rsi
	or r10, rax
	mov r11, r14
	xor r11, rsi
	mov r12, r10
	and r12, r11
	mov r13, rdx
	xor r13, r12
	mov r15, r9
	xor r15, -1
	and r15, r13
	mov QWORD PTR [rcx], rdi
	mov rdi, rbx
	xor rdi, rax
	mov QWORD PTR [rcx+8], r10
	mov r10, rsi
	xor r10, rdi
	xor r10, -1
	and r10, r9
	or r12, rax
	xor r10, r12
	mov r12, r15
	xor r12, -1
	and r12, r10
	or rax, r14
	mov QWORD PTR [rcx+16], r12
	mov r12, r10
	or r12, rax
	xor r13, -1
	and r13, rbx
	mov QWORD PTR [rcx+24], rbx
	mov rbx, r12
	xor rbx, r13
	xor rax, -1
	and rax, rdx
	xor rax, r13
	xor r11, -1
	and r11, rdi
	or rax, r11
	xor r8, -1
	and r8, rsi
	mov rsi, r9
	xor rsi, r12
	xor r8, -1
	and r8, rsi
	mov rsi, r8
	xor rsi, -1
	and r10, QWORD PTR [rcx+8]
	xor rsi, r10
	or rbx, QWORD PTR [rcx]
	xor rbx, QWORD PTR [rcx]
	xor rbx, rsi
	xor r8, rdi
	or r13, r8
	xor r13, QWORD PTR [rcx+8]
	xor r14, r13
	xor rsi, r14
	or r15, QWORD PTR [rcx]
	xor r15, rsi
	xor r12, QWORD PTR [rcx+8]
	or r12, rax
	xor r12, r14
	or rdi, rsi
	xor rdi, r12
	mov rsi, QWORD PTR [rcx+16]
	or rsi, QWORD PTR [rcx]
	xor rsi, rdi
	or r9, QWORD PTR [rcx+24]
	xor r12, -1
	and r12, r9
	and r14, QWORD PTR [rcx+16]
	xor r12, r14
	or r12, QWORD PTR [rcx]
	xor r12, rax
	mov rax, r12
	mov rdx, rsi
	mov rsi, r15
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+136]
	mov QWORD PTR [rcx+136], rax
	xor rbx, QWORD PTR [rcx+152]
	mov QWORD PTR [rcx+152], rbx
	xor rdx, QWORD PTR [rcx+536]
	mov QWORD PTR [rcx+536], rdx
	xor rsi, QWORD PTR [rcx+552]
	mov QWORD PTR [rcx+552], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+368]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+304]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+240]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+176]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+112]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+544]
	movq xmm0, r15
	mov r8, rdi
	xor r8, rbx
	mov r9, rax
	xor r9, -1
	and r9, r14
	xor r9, -1
	and r9, rbx
	mov r10, rdi
	or r10, r9
	mov r11, rax
	xor r11, -1
	and r11, r8
	mov r12, r14
	and r12, r8
	xor rbx, r12
	mov r12, r11
	xor r12, -1
	and r12, rbx
	mov r13, rsi
	and r13, rax
	xor r9, r11
	and r9, r10
	mov r11, r13
	xor r11, -1
	and r11, r9
	mov r15, rsi
	and r15, r9
	xor r14, -1
	xor r14, r15
	xor rax, r8
	mov QWORD PTR [rcx], r12
	mov r12, r13
	xor r12, -1
	and r12, rax
	mov QWORD PTR [rcx+8], r8
	mov r8, r14
	xor r8, r12
	xor r11, -1
	and r11, rdx
	xor r11, r8
	xor r12, -1
	and r12, rdi
	xor rbx, r12
	or r14, rbx
	xor r14, rbx
	xor rsi, rax
	xor r14, rsi
	mov rdi, rdx
	xor rdi, -1
	and rdi, r10
	xor rdi, r14
	xor r15, r12
	or rsi, r15
	xor r10, r8
	or r13, r10
	mov r15, rsi
	xor r15, r13
	xor r9, r8
	xor r14, r9
	and r13, r14
	and rsi, QWORD PTR [rcx+8]
	xor r13, rsi
	mov rsi, r13
	or rsi, rdx
	xor rsi, r15
	xor rbx, -1
	and rbx, r13
	or rax, r10
	xor rbx, rax
	or rdx, QWORD PTR [rcx]
	xor rdx, rbx
	mov rax, rdx
	mov rbx, rsi
	mov rdx, r11
	mov rsi, rdi
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+472]
	mov QWORD PTR [rcx+472], rax
	xor rbx, QWORD PTR [rcx+504]
	mov QWORD PTR [rcx+504], rbx
	xor rdx, QWORD PTR [rcx+328]
	mov QWORD PTR [rcx+328], rdx
	xor rsi, QWORD PTR [rcx+296]
	mov QWORD PTR [rcx+296], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+112]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+544]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+480]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+416]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+352]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+288]
	movq xmm0, r15
	mov r8, rdi
	xor r8, -1
	and r8, r14
	mov r9, rsi
	xor r9, rax
	mov r10, r8
	or r10, r9
	mov r11, rdx
	xor r11, rax
	mov r12, r14
	xor r12, -1
	and r12, r11
	mov r13, r10
	xor r13, r12
	mov r15, rdi
	xor r15, r9
	mov QWORD PTR [rcx], r8
	mov r8, rax
	xor r8, -1
	and r8, r15
	xor r10, r8
	mov r8, r10
	xor r8, -1
	and r8, r13
	mov QWORD PTR [rcx+8], r8
	mov r8, rax
	and r8, r13
	or r8, rdx
	and r8, r14
	xor r8, r15
	mov QWORD PTR [rcx+16], r15
	mov r15, rbx
	xor r15, -1
	and r15, r13
	xor r15, r8
	and r9, r11
	mov r11, r14
	xor r11, rdx
	mov QWORD PTR [rcx+24], r15
	mov r15, r10
	xor r15, r11
	or r15, rsi
	xor r9, -1
	and r9, r15
	or r12, r11
	mov r11, r12
	xor r11, -1
	and r11, r8
	and rax, rdx
	mov r15, rdi
	xor r15, -1
	and r15, rax
	xor r11, r15
	and r10, r11
	or rax, QWORD PTR [rcx+16]
	xor r10, -1
	and r10, rax
	xor r14, r10
	and r9, rbx
	xor r9, r14
	xor r13, -1
	or rdi, r13
	or rsi, rdi
	xor rsi, QWORD PTR [rcx+16]
	xor r12, rsi
	mov rdi, QWORD PTR [rcx+8]
	xor rdi, -1
	and rdi, rbx
	xor rdi, r12
	and rdx, r13
	xor r8, rdx
	or rsi, r8
	xor r14, QWORD PTR [rcx]
	xor rsi, r14
	or r11, rbx
	xor r11, rsi
	mov rax, QWORD PTR [rcx+24]
	mov rbx, r11
	mov rdx, r9
	mov rsi, rdi
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+248]
	mov QWORD PTR [rcx+248], rax
	xor rbx, QWORD PTR [rcx+200]
	mov QWORD PTR [rcx+200], rbx
	xor rdx, QWORD PTR [rcx+104]
	mov QWORD PTR [rcx+104], rdx
	xor rsi, QWORD PTR [rcx+88]
	mov QWORD PTR [rcx+88], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+352]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+288]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+224]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+160]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+96]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+528]
	movq xmm0, r15
	xor r14, rsi
	xor rsi, rbx
	mov r8, rdi
	or r8, rdx
	xor r8, rbx
	xor r8, -1
	and r8, rsi
	mov r9, rdi
	xor r9, -1
	and r9, rsi
	mov r10, rdx
	xor r10, r9
	mov r11, r14
	or r11, r10
	or r11, r8
	xor r11, r8
	mov r12, rdi
	xor r12, r11
	and r10, r12
	or rsi, r10
	xor rsi, r10
	xor r14, r12
	xor rsi, -1
	and rsi, r14
	xor r8, rsi
	xor rdi, rdx
	or rbx, r9
	xor r14, rbx
	mov rbx, rdi
	xor rbx, -1
	and rbx, r14
	xor r11, rbx
	mov rbx, r8
	xor rbx, -1
	and rbx, rax
	xor rbx, r11
	xor r11, -1
	mov r9, rax
	xor r9, -1
	and r9, r8
	xor r9, r11
	xor r8, r11
	xor rdi, -1
	and rdi, r8
	or r10, rdi
	xor r14, r10
	mov r10, r12
	or r10, rax
	xor r10, r14
	and rax, r12
	xor rax, r14
	mov QWORD PTR [rcx], rbx
	mov rbx, r10
	mov rdx, r9
	mov rsi, QWORD PTR [rcx]
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+568]
	mov QWORD PTR [rcx+568], rax
	xor rbx, QWORD PTR [rcx+488]
	mov QWORD PTR [rcx+488], rbx
	xor rdx, QWORD PTR [rcx+344]
	mov QWORD PTR [rcx+344], rdx
	xor rsi, QWORD PTR [rcx+456]
	mov QWORD PTR [rcx+456], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+96]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+528]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+464]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+400]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+336]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+272]
	movq xmm0, r15
	mov r8, r14
	or r8, rsi
	mov r9, rax
	xor r9, -1
	and r9, r8
	mov r10, r14
	xor r10, r9
	mov r11, rsi
	xor r11, r10
	mov r12, rdx
	or r12, r11
	or r9, rdx
	xor r9, rdx
	xor rsi, r9
	mov r9, rbx
	and r9, rsi
	or r11, r14
	xor r9, r11
	xor r9, rdx
	xor rax, r9
	mov r13, r10
	or r13, rax
	mov r15, rbx
	and r15, r13
	mov QWORD PTR [rcx], r8
	mov r8, r10
	xor r8, r15
	mov QWORD PTR [rcx+8], r10
	mov r10, rdx
	and r10, r11
	xor r8, r10
	or r13, r14
	xor r13, r14
	mov r10, rsi
	xor r10, r13
	xor rbx, r12
	xor r10, -1
	and r10, rbx
	xor r10, -1
	or r10, rdi
	xor r10, rdi
	xor r10, r9
	mov r9, r15
	xor r9, -1
	and r9, rsi
	xor r13, rbx
	or r13, r8
	xor r9, -1
	and r9, r13
	mov r13, r9
	xor r13, -1
	and r13, r12
	and rax, r9
	xor rbx, rax
	and r11, rsi
	or r11, rbx
	xor r15, r11
	and r15, rdi
	xor r15, r8
	xor r14, QWORD PTR [rcx]
	xor r9, r14
	and rdx, rbx
	xor r9, rdx
	or r13, rdi
	xor r13, r9
	xor rsi, r12
	xor r9, -1
	and r9, rsi
	xor rbx, QWORD PTR [rcx+8]
	xor r9, rbx
	and r12, rdi
	xor r12, r9
	mov rax, r15
	mov rbx, r10
	mov rdx, r12
	mov rsi, r13
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+440]
	mov QWORD PTR [rcx+440], rax
	xor rbx, QWORD PTR [rcx+520]
	mov QWORD PTR [rcx+520], rbx
	xor rdx, QWORD PTR [rcx+232]
	mov QWORD PTR [rcx+232], rdx
	xor rsi, QWORD PTR [rcx+120]
	mov QWORD PTR [rcx+120], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+336]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+272]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+208]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+144]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+80]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+512]
	movq xmm0, r15
	mov r8, rdi
	xor r8, rbx
	mov r9, rdi
	or r9, rax
	and r9, r14
	xor r8, r9
	mov r10, rax
	xor r10, r8
	mov r11, r10
	xor r11, -1
	and r11, rbx
	and r10, r14
	mov r12, rdi
	xor r12, r10
	mov r13, r14
	xor r13, rsi
	mov r15, r12
	or r15, r13
	mov QWORD PTR [rcx], r10
	mov r10, r8
	xor r10, r15
	mov QWORD PTR [rcx+8], r8
	mov r8, rsi
	and r8, r10
	mov QWORD PTR [rcx+16], r14
	mov r14, rax
	xor r14, -1
	and r14, r8
	or r12, r11
	mov QWORD PTR [rcx+24], r11
	mov r11, r14
	xor r11, r12
	mov QWORD PTR [rcx+32], r14
	mov r14, r11
	and r14, rdx
	xor r14, r10
	xor r15, rdi
	mov QWORD PTR [rcx+40], r14
	mov r14, r15
	xor r14, -1
	and r14, rax
	xor rsi, r14
	mov r14, r8
	xor r14, -1
	and r14, rbx
	or r14, rsi
	or rdi, r13
	xor r11, rdi
	or r9, r14
	xor r11, r9
	or r10, QWORD PTR [rcx+16]
	and r12, r10
	xor r12, rsi
	mov r10, QWORD PTR [rcx+32]
	xor r10, -1
	and r10, r12
	mov r9, QWORD PTR [rcx+24]
	or r9, rdx
	xor r9, r10
	xor r12, QWORD PTR [rcx+8]
	xor r12, -1
	and r12, rbx
	xor rdi, -1
	xor r15, rdi
	xor r12, r15
	or r12, rdx
	xor r12, rdx
	xor r12, r11
	xor rax, QWORD PTR [rcx]
	xor rsi, QWORD PTR [rcx+16]
	and rax, rsi
	xor r8, r15
	xor rax, r8
	xor rdx, -1
	and rdx, r14
	xor rdx, rax
	mov rax, QWORD PTR [rcx+40]
	mov rbx, r9
	mov QWORD PTR [rcx+16], rdx
	mov rdx, r12
	mov rsi, QWORD PTR [rcx+16]
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+408]
	mov QWORD PTR [rcx+408], rax
	xor rbx, QWORD PTR [rcx+424]
	mov QWORD PTR [rcx+424], rbx
	xor rdx, QWORD PTR [rcx+264]
	mov QWORD PTR [rcx+264], rdx
	xor rsi, QWORD PTR [rcx+376]
	mov QWORD PTR [rcx+376], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+80]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+512]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+448]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+384]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+320]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+256]
	movq xmm0, r15
	mov r8, rdx
	xor r8, rbx
	mov r9, rsi
	xor r9, r8
	mov r10, rax
	and r10, r9
	mov r11, rdx
	and r11, r8
	mov r12, rdi
	xor r12, r11
	mov r13, r10
	and r13, r12
	mov r15, rax
	and r15, r11
	mov QWORD PTR [rcx], r11
	mov r11, rsi
	xor r11, r15
	mov QWORD PTR [rcx+8], rsi
	mov rsi, r12
	or rsi, r11
	xor r8, rax
	mov QWORD PTR [rcx+16], rax
	mov rax, rsi
	xor rax, r8
	mov QWORD PTR [rcx+24], rsi
	mov rsi, r13
	xor rsi, -1
	and rsi, r14
	xor rsi, rax
	xor r9, -1
	and r9, rbx
	mov rax, r12
	or rax, r9
	xor r11, r10
	xor rax, r11
	xor r10, r8
	or rdx, r10
	xor rdx, r10
	mov r8, rdx
	xor r8, -1
	and r8, r12
	xor rbx, r11
	xor r8, rbx
	xor r15, -1
	and r15, r10
	or rdx, r15
	mov r10, rdi
	xor r10, QWORD PTR [rcx+24]
	and r10, r8
	xor r10, rdx
	mov rbx, r10
	and rbx, r14
	xor rbx, r8
	or r12, QWORD PTR [rcx+8]
	xor r12, QWORD PTR [rcx+8]
	or r15, r12
	or r8, QWORD PTR [rcx]
	and r15, r8
	xor r10, r15
	xor r9, rdx
	and r9, QWORD PTR [rcx+16]
	or r13, r9
	xor r15, r13
	mov r9, r14
	xor r9, -1
	and r9, r15
	xor r9, rax
	and rdi, r13
	xor rax, -1
	xor rdi, rax
	xor r15, rdi
	or r10, r14
	xor r10, r15
	mov rax, rsi
	mov rdx, r10
	mov rsi, r9
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+184]
	mov QWORD PTR [rcx+184], rax
	xor rbx, QWORD PTR [rcx+216]
	mov QWORD PTR [rcx+216], rbx
	xor rdx, QWORD PTR [rcx+360]
	mov QWORD PTR [rcx+360], rdx
	xor rsi, QWORD PTR [rcx+72]
	mov QWORD PTR [rcx+72], rsi
	add r15, r15
	sbb r14, r14
	xor r14, QWORD PTR [rcx+320]
	add r15, r15
	sbb rdi, rdi
	xor rdi, QWORD PTR [rcx+256]
	add r15, r15
	sbb rsi, rsi
	xor rsi, QWORD PTR [rcx+192]
	add r15, r15
	sbb rdx, rdx
	xor rdx, QWORD PTR [rcx+128]
	add r15, r15
	sbb rbx, rbx
	xor rbx, QWORD PTR [rcx+64]
	add r15, r15
	sbb rax, rax
	xor rax, QWORD PTR [rcx+560]
	movq xmm0, r15
	mov r8, rdi
	xor r8, -1
	and r8, rsi
	mov r9, rsi
	xor r9, -1
	and r9, rbx
	xor r9, rdx
	mov r10, r14
	and r10, r9
	mov r11, r8
	xor r11, -1
	and r11, r10
	mov r12, r9
	xor r12, -1
	and r12, rdi
	mov r13, r14
	or r13, r12
	mov r15, rsi
	xor r15, -1
	and r15, rdi
	xor r15, rbx
	mov QWORD PTR [rcx], rdx
	mov rdx, r13
	and rdx, r15
	or r10, rdx
	xor r9, -1
	xor rdx, r9
	xor r13, -1
	and r13, rsi
	xor rdx, r13
	xor r8, rdx
	mov r13, r11
	or r13, rax
	xor r13, r8
	xor r8, r14
	mov rsi, rbx
	and rsi, r8
	xor rdx, rdi
	xor rsi, rdx
	xor r12, rsi
	xor rsi, r10
	or rdi, rsi
	xor rbx, r8
	xor rdi, rbx
	and r10, rax
	xor r10, rdi
	xor r15, r12
	or rdx, QWORD PTR [rcx]
	xor rdx, r15
	xor r14, rdx
	and r14, rax
	xor r14, r12
	or r15, QWORD PTR [rcx]
	xor r15, QWORD PTR [rcx]
	and rdi, r15
	xor r11, rdx
	xor rdi, r11
	or rdi, rax
	xor rdi, r12
	mov rax, r14
	mov rbx, r10
	mov rdx, r13
	mov rsi, rdi
	movq r15, xmm0
	xor rax, QWORD PTR [rcx+280]
	mov QWORD PTR [rcx+280], rax
	xor rbx, QWORD PTR [rcx+168]
	mov QWORD PTR [rcx+168], rbx
	xor rdx, QWORD PTR [rcx+392]
	mov QWORD PTR [rcx+392], rdx
	xor rsi, QWORD PTR [rcx+312]
	mov QWORD PTR [rcx+312], rsi
	mov rax, QWORD PTR [rcx+672]
	sub rax, 1
	mov QWORD PTR [rcx+672], rax
	jne 20b
	mov rax, QWORD PTR [rcx+64]
	mov rdx, QWORD PTR [rcx+72]
	mov QWORD PTR [rcx+64], rdx
	mov QWORD PTR [rcx+72], rax
	mov rax, QWORD PTR [rcx+128]
	mov rdx, QWORD PTR [rcx+136]
	mov QWORD PTR [rcx+128], rdx
	mov QWORD PTR [rcx+136], rax
	mov rax, QWORD PTR [rcx+192]
	mov rdx, QWORD PTR [rcx+200]
	mov QWORD PTR [rcx+192], rdx
	mov QWORD PTR [rcx+200], rax
	mov rax, QWORD PTR [rcx+256]
	mov rdx, QWORD PTR [rcx+264]
	mov QWORD PTR [rcx+256], rdx
	mov QWORD PTR [rcx+264], rax
	mov rax, QWORD PTR [rcx+320]
	mov rdx, QWORD PTR [rcx+328]
	mov QWORD PTR [rcx+320], rdx
	mov QWORD PTR [rcx+328], rax
	mov rax, QWORD PTR [rcx+384]
	mov rdx, QWORD PTR [rcx+392]
	mov QWORD PTR [rcx+384], rdx
	mov QWORD PTR [rcx+392], rax
	mov rax, QWORD PTR [rcx+448]
	mov rdx, QWORD PTR [rcx+456]
	mov QWORD PTR [rcx+448], rdx
	mov QWORD PTR [rcx+456], rax
	mov rax, QWORD PTR [rcx+512]
	mov rdx, QWORD PTR [rcx+520]
	mov QWORD PTR [rcx+512], rdx
	mov QWORD PTR [rcx+520], rax
	mov rax, QWORD PTR [rcx+80]
	mov rdx, QWORD PTR [rcx+88]
	mov QWORD PTR [rcx+80], rdx
	mov QWORD PTR [rcx+88], rax
	mov rax, QWORD PTR [rcx+144]
	mov rdx, QWORD PTR [rcx+152]
	mov QWORD PTR [rcx+144], rdx
	mov QWORD PTR [rcx+152], rax
	mov rax, QWORD PTR [rcx+208]
	mov rdx, QWORD PTR [rcx+216]
	mov QWORD PTR [rcx+208], rdx
	mov QWORD PTR [rcx+216], rax
	mov rax, QWORD PTR [rcx+272]
	mov rdx, QWORD PTR [rcx+280]
	mov QWORD PTR [rcx+272], rdx
	mov QWORD PTR [rcx+280], rax
	mov rax, QWORD PTR [rcx+336]
	mov rdx, QWORD PTR [rcx+344]
	mov QWORD PTR [rcx+336], rdx
	mov QWORD PTR [rcx+344], rax
	mov rax, QWORD PTR [rcx+400]
	mov rdx, QWORD PTR [rcx+408]
	mov QWORD PTR [rcx+400], rdx
	mov QWORD PTR [rcx+408], rax
	mov rax, QWORD PTR [rcx+464]
	mov rdx, QWORD PTR [rcx+472]
	mov QWORD PTR [rcx+464], rdx
	mov QWORD PTR [rcx+472], rax
	mov rax, QWORD PTR [rcx+528]
	mov rdx, QWORD PTR [rcx+536]
	mov QWORD PTR [rcx+528], rdx
	mov QWORD PTR [rcx+536], rax
	mov rax, QWORD PTR [rcx+96]
	mov rdx, QWORD PTR [rcx+104]
	mov QWORD PTR [rcx+96], rdx
	mov QWORD PTR [rcx+104], rax
	mov rax, QWORD PTR [rcx+160]
	mov rdx, QWORD PTR [rcx+168]
	mov QWORD PTR [rcx+160], rdx
	mov QWORD PTR [rcx+168], rax
	mov rax, QWORD PTR [rcx+224]
	mov rdx, QWORD PTR [rcx+232]
	mov QWORD PTR [rcx+224], rdx
	mov QWORD PTR [rcx+232], rax
	mov rax, QWORD PTR [rcx+288]
	mov rdx, QWORD PTR [rcx+296]
	mov QWORD PTR [rcx+288], rdx
	mov QWORD PTR [rcx+296], rax
	mov rax, QWORD PTR [rcx+352]
	mov rdx, QWORD PTR [rcx+360]
	mov QWORD PTR [rcx+352], rdx
	mov QWORD PTR [rcx+360], rax
	mov rax, QWORD PTR [rcx+416]
	mov rdx, QWORD PTR [rcx+424]
	mov QWORD PTR [rcx+416], rdx
	mov QWORD PTR [rcx+424], rax
	mov rax, QWORD PTR [rcx+480]
	mov rdx, QWORD PTR [rcx+488]
	mov QWORD PTR [rcx+480], rdx
	mov QWORD PTR [rcx+488], rax
	mov rax, QWORD PTR [rcx+544]
	mov rdx, QWORD PTR [rcx+552]
	mov QWORD PTR [rcx+544], rdx
	mov QWORD PTR [rcx+552], rax
	mov rax, QWORD PTR [rcx+112]
	mov rdx, QWORD PTR [rcx+120]
	mov QWORD PTR [rcx+112], rdx
	mov QWORD PTR [rcx+120], rax
	mov rax, QWORD PTR [rcx+176]
	mov rdx, QWORD PTR [rcx+184]
	mov QWORD PTR [rcx+176], rdx
	mov QWORD PTR [rcx+184], rax
	mov rax, QWORD PTR [rcx+240]
	mov rdx, QWORD PTR [rcx+248]
	mov QWORD PTR [rcx+240], rdx
	mov QWORD PTR [rcx+248], rax
	mov rax, QWORD PTR [rcx+304]
	mov rdx, QWORD PTR [rcx+312]
	mov QWORD PTR [rcx+304], rdx
	mov QWORD PTR [rcx+312], rax
	mov rax, QWORD PTR [rcx+368]
	mov rdx, QWORD PTR [rcx+376]
	mov QWORD PTR [rcx+368], rdx
	mov QWORD PTR [rcx+376], rax
	mov rax, QWORD PTR [rcx+432]
	mov rdx, QWORD PTR [rcx+440]
	mov QWORD PTR [rcx+432], rdx
	mov QWORD PTR [rcx+440], rax
	mov rax, QWORD PTR [rcx+496]
	mov rdx, QWORD PTR [rcx+504]
	mov QWORD PTR [rcx+496], rdx
	mov QWORD PTR [rcx+504], rax
	mov rax, QWORD PTR [rcx+560]
	mov rdx, QWORD PTR [rcx+568]
	mov QWORD PTR [rcx+560], rdx
	mov QWORD PTR [rcx+568], rax
	mov rax, QWORD PTR [rcx+680]
	sub rax, 1
	mov QWORD PTR [rcx+680], rax
	ret
	.cfi_endproc
	.p2align 6
