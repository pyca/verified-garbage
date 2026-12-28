// The functions of `src/internal/vg_p384_check_point_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_check_point_adx:
	call {vg_p384_check_x}
	call {vg_p384_check_y}
	mov esi, 1696
	mov edx, 1648
	mov ecx, 1936
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1744
	mov edx, 1792
	mov ecx, 1936
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1840
	mov edx, 1744
	mov ecx, 1744
	call {vg_p384_mul_mod_p_adx}
	mov esi, 2032
	mov edx, 1696
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov esi, 2080
	mov edx, 2032
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov esi, 2032
	mov edx, 352
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1888
	mov edx, 2080
	mov ecx, 2032
	call {vg_p384_add}
	mov esi, 2080
	mov edx, 1888
	mov ecx, 1984
	call {vg_p384_add}
	mov esi, 2032
	mov edx, 1840
	mov ecx, 2080
	call {vg_p384_sub}
	call {vg_p384_check_curve}
	ret
	.p2align 6
