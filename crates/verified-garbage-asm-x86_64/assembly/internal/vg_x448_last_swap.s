// The functions of `src/internal/vg_x448_last_swap.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x448_last_swap:
	mov rdx, QWORD PTR [rdi+48]
	xor ecx, ecx
	sub rcx, rdx
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+256]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+256], rdx
	mov rax, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+264]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+264], rdx
	mov rax, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+272]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+272], rdx
	mov rax, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+280]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+280], rdx
	mov rax, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+288]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+288], rdx
	mov rax, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+296]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+296], rdx
	mov rax, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+304]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+304], rdx
	mov rax, QWORD PTR [rdi+192]
	mov rdx, QWORD PTR [rdi+320]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+192], rax
	mov QWORD PTR [rdi+320], rdx
	mov rax, QWORD PTR [rdi+200]
	mov rdx, QWORD PTR [rdi+328]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+200], rax
	mov QWORD PTR [rdi+328], rdx
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+336]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+208], rax
	mov QWORD PTR [rdi+336], rdx
	mov rax, QWORD PTR [rdi+216]
	mov rdx, QWORD PTR [rdi+344]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+216], rax
	mov QWORD PTR [rdi+344], rdx
	mov rax, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+352]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+224], rax
	mov QWORD PTR [rdi+352], rdx
	mov rax, QWORD PTR [rdi+232]
	mov rdx, QWORD PTR [rdi+360]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+232], rax
	mov QWORD PTR [rdi+360], rdx
	mov rax, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+368]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+240], rax
	mov QWORD PTR [rdi+368], rdx
	ret
	.p2align 6
