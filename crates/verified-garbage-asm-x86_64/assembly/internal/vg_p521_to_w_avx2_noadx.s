// The functions of `src/internal/vg_p521_to_w_avx2_noadx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_to_w_avx2_noadx:
	call {vg_p521_words_avx2}
	mov eax, 1072
	mov ecx, 1992
	mov edx, 1072
	call {vg_p521_add_mod_p}
	mov eax, 1144
	mov ecx, 2064
	mov edx, 1144
	call {vg_p521_add_mod_p}
	mov eax, 1216
	mov ecx, 1288
	mov edx, 1216
	call {vg_p521_add_mod_p}
	mov esi, 1072
	mov edx, 1072
	mov ecx, 2224
	call {vg_p521_mul_mod_p}
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p}
	ret
	.p2align 6
