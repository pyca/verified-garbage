// The functions of `src/internal/vg_brainpoolp384r1_peer.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_peer:
	.cfi_startproc
	movabs rax, 611627528996932574
	mov QWORD PTR [rdi+1936], rax
	movabs rax, 6004005513631619429
	mov QWORD PTR [rdi+1944], rax
	movabs rax, -8203032269463222119
	mov QWORD PTR [rdi+1952], rax
	movabs rax, 7067275440101578159
	mov QWORD PTR [rdi+1960], rax
	movabs rax, -3042481458783582932
	mov QWORD PTR [rdi+1968], rax
	movabs rax, 3944986710845028418
	mov QWORD PTR [rdi+1976], rax
	movabs rax, 2235471971536658797
	mov QWORD PTR [rdi+1984], rax
	movabs rax, 3904330365885091811
	mov QWORD PTR [rdi+1992], rax
	movabs rax, -3624176400461631782
	mov QWORD PTR [rdi+2000], rax
	movabs rax, 1675682280782692056
	mov QWORD PTR [rdi+2008], rax
	movabs rax, 3112926883013797213
	mov QWORD PTR [rdi+2016], rax
	movabs rax, 4989371539230459562
	mov QWORD PTR [rdi+2024], rax
	mov rdx, r9
	add rdx, 49
	mov rax, QWORD PTR [rdx+40]
	bswap rax
	mov QWORD PTR [rdi+1792], rax
	mov rax, QWORD PTR [rdx+32]
	bswap rax
	mov QWORD PTR [rdi+1800], rax
	mov rax, QWORD PTR [rdx+24]
	bswap rax
	mov QWORD PTR [rdi+1808], rax
	mov rax, QWORD PTR [rdx+16]
	bswap rax
	mov QWORD PTR [rdi+1816], rax
	mov rax, QWORD PTR [rdx+8]
	bswap rax
	mov QWORD PTR [rdi+1824], rax
	mov rax, QWORD PTR [rdx]
	bswap rax
	mov QWORD PTR [rdi+1832], rax
	movzx edx, BYTE PTR [r9]
	xor rdx, 4
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	ret
	.cfi_endproc
	.p2align 6
