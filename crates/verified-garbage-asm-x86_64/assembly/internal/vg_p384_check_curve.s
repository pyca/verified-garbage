// The functions of `src/internal/vg_p384_check_curve.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_check_curve:
	mov rdx, QWORD PTR [rdi+2032]
	or rdx, QWORD PTR [rdi+2040]
	or rdx, QWORD PTR [rdi+2048]
	or rdx, QWORD PTR [rdi+2056]
	or rdx, QWORD PTR [rdi+2064]
	or rdx, QWORD PTR [rdi+2072]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rcx, QWORD PTR [rdi+2176]
	mov rax, QWORD PTR [rdi+448]
	mov rdx, QWORD PTR [rdi+1696]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1888], rax
	mov rax, QWORD PTR [rdi+456]
	mov rdx, QWORD PTR [rdi+1704]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1896], rax
	mov rax, QWORD PTR [rdi+464]
	mov rdx, QWORD PTR [rdi+1712]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1904], rax
	mov rax, QWORD PTR [rdi+472]
	mov rdx, QWORD PTR [rdi+1720]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1912], rax
	mov rax, QWORD PTR [rdi+480]
	mov rdx, QWORD PTR [rdi+1728]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1920], rax
	mov rax, QWORD PTR [rdi+488]
	mov rdx, QWORD PTR [rdi+1736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1928], rax
	mov rax, QWORD PTR [rdi+496]
	mov rdx, QWORD PTR [rdi+1744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2128], rax
	mov rax, QWORD PTR [rdi+504]
	mov rdx, QWORD PTR [rdi+1752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2136], rax
	mov rax, QWORD PTR [rdi+512]
	mov rdx, QWORD PTR [rdi+1760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2144], rax
	mov rax, QWORD PTR [rdi+520]
	mov rdx, QWORD PTR [rdi+1768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2152], rax
	mov rax, QWORD PTR [rdi+528]
	mov rdx, QWORD PTR [rdi+1776]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2160], rax
	mov rax, QWORD PTR [rdi+536]
	mov rdx, QWORD PTR [rdi+1784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2168], rax
	ret
	.p2align 6
