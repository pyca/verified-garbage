// The functions of `src/internal/vg_sha256_state_digest.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha256_state_digest:
	.cfi_startproc
	.cfi_undefined rbx
	mov r8, rbx
	mov rbx, rdi
	mov r11, rsi
	mov eax, DWORD PTR [rbx]
	bswap eax
	mov DWORD PTR [r11], eax
	mov eax, DWORD PTR [rbx+4]
	bswap eax
	mov DWORD PTR [r11+4], eax
	mov eax, DWORD PTR [rbx+8]
	bswap eax
	mov DWORD PTR [r11+8], eax
	mov eax, DWORD PTR [rbx+12]
	bswap eax
	mov DWORD PTR [r11+12], eax
	mov eax, DWORD PTR [rbx+16]
	bswap eax
	mov DWORD PTR [r11+16], eax
	mov eax, DWORD PTR [rbx+20]
	bswap eax
	mov DWORD PTR [r11+20], eax
	mov eax, DWORD PTR [rbx+24]
	bswap eax
	mov DWORD PTR [r11+24], eax
	mov eax, DWORD PTR [rbx+28]
	bswap eax
	mov DWORD PTR [r11+28], eax
	mov rbx, r8
	ret
	.cfi_endproc
	.p2align 6
