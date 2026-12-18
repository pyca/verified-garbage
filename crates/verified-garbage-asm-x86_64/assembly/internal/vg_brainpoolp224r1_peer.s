// The functions of `src/internal/vg_brainpoolp224r1_peer.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_peer:
	.cfi_startproc
	movabs rax, 4322270091367241983
	mov QWORD PTR [rdi+1312], rax
	movabs rax, 8573145354228322565
	mov QWORD PTR [rdi+1320], rax
	movabs rax, 9125796412035160036
	mov QWORD PTR [rdi+1328], rax
	mov eax, 725434589
	mov QWORD PTR [rdi+1336], rax
	movabs rax, -6243780417227668176
	mov QWORD PTR [rdi+1344], rax
	movabs rax, -515471797857472208
	mov QWORD PTR [rdi+1352], rax
	movabs rax, 5337275805443760797
	mov QWORD PTR [rdi+1360], rax
	mov eax, 1351590214
	mov QWORD PTR [rdi+1368], rax
	mov rdx, r9
	add rdx, 29
	mov rax, QWORD PTR [rdx+20]
	bswap rax
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdx+12]
	bswap rax
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdx+4]
	bswap rax
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdx]
	bswap rax
	shr rax, 32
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
