// The functions of `src/internal/vg_p224_peer.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p224_peer:
	.cfi_startproc
	movabs rax, -4294967295
	mov QWORD PTR [rdi+1312], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+1320], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+1328], rax
	mov eax, -1
	mov QWORD PTR [rdi+1336], rax
	movabs rax, -1771939995251090995
	mov QWORD PTR [rdi+1344], rax
	movabs rax, 1187475804136674064
	mov QWORD PTR [rdi+1352], rax
	movabs rax, 4453702246874644817
	mov QWORD PTR [rdi+1360], rax
	mov eax, 2143301523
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
