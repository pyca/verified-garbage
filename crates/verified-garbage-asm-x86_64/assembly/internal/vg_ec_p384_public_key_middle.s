// The functions of `src/internal/vg_ec_p384_public_key_middle.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p384_public_key_middle:
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov esi, 1888
	mov edx, 784
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov esi, 2128
	mov edx, 1888
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	call {vg_ec_p384_public_key_finish}
	ret
	.p2align 6
