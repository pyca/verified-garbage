// The functions of `src/internal/vg_p192_peer.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_peer:
	.cfi_startproc
	mov eax, 2
	mov QWORD PTR [rdi+1312], rax
	mov eax, 3
	mov QWORD PTR [rdi+1320], rax
	mov eax, 2
	mov QWORD PTR [rdi+1328], rax
	xor eax, eax
	mov QWORD PTR [rdi+1336], rax
	movabs rax, 8343180841052057905
	mov QWORD PTR [rdi+1344], rax
	movabs rax, -2980588229773497399
	mov QWORD PTR [rdi+1352], rax
	movabs rax, 8251102157127248610
	mov QWORD PTR [rdi+1360], rax
	xor eax, eax
	mov QWORD PTR [rdi+1368], rax
	mov rdx, r9
	add rdx, 25
	mov rax, QWORD PTR [rdx+16]
	bswap rax
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdx+8]
	bswap rax
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdx]
	bswap rax
	mov QWORD PTR [rdi+1232], rax
	xor eax, eax
	mov QWORD PTR [rdi+1240], rax
	movzx edx, BYTE PTR [r9]
	xor rdx, 4
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	ret
	.cfi_endproc
	.p2align 6
