// The functions of `src/internal/vg_p521_rcb3_tail.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_rcb3_tail:
	mov esi, 1288
	mov edx, 1288
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov eax, 1720
	mov ecx, 1864
	mov edx, 1360
	call {vg_p521_add_mod_p}
	mov eax, 1288
	mov ecx, 1360
	mov edx, 1360
	call {vg_p521_sub_mod_p}
	mov esi, 1432
	mov edx, 2944
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	mov eax, 1360
	mov ecx, 1432
	mov edx, 1288
	call {vg_p521_sub_mod_p}
	mov eax, 1288
	mov ecx, 1432
	call {vg_p521_double_mod_p}
	mov eax, 1288
	mov ecx, 1432
	mov edx, 1288
	call {vg_p521_add_mod_p}
	mov eax, 1792
	mov ecx, 1288
	mov edx, 1432
	call {vg_p521_sub_mod_p}
	mov eax, 1792
	mov ecx, 1288
	mov edx, 1288
	call {vg_p521_add_mod_p}
	mov esi, 1360
	mov edx, 2944
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov eax, 1864
	mov ecx, 1792
	call {vg_p521_double_mod_p}
	mov eax, 1792
	mov ecx, 1864
	mov edx, 1864
	call {vg_p521_add_mod_p}
	mov eax, 1360
	mov ecx, 1864
	mov edx, 1360
	call {vg_p521_sub_mod_p}
	mov eax, 1360
	mov ecx, 1720
	mov edx, 1360
	call {vg_p521_sub_mod_p}
	mov eax, 1360
	mov ecx, 1792
	call {vg_p521_double_mod_p}
	mov eax, 1792
	mov ecx, 1360
	mov edx, 1360
	call {vg_p521_add_mod_p}
	mov eax, 1720
	mov ecx, 1792
	call {vg_p521_double_mod_p}
	mov eax, 1792
	mov ecx, 1720
	mov edx, 1720
	call {vg_p521_add_mod_p}
	mov eax, 1720
	mov ecx, 1864
	mov edx, 1720
	call {vg_p521_sub_mod_p}
	mov esi, 1792
	mov edx, 2008
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov esi, 1864
	mov edx, 1720
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov esi, 1360
	mov edx, 1288
	mov ecx, 1432
	call {vg_p521_mul_mod_p}
	mov eax, 1360
	mov ecx, 1864
	mov edx, 1360
	call {vg_p521_add_mod_p}
	mov esi, 1288
	mov edx, 1936
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov eax, 1288
	mov ecx, 1792
	mov edx, 1288
	call {vg_p521_sub_mod_p}
	mov esi, 1432
	mov edx, 2008
	mov ecx, 1432
	call {vg_p521_mul_mod_p}
	mov esi, 1792
	mov edx, 1936
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov eax, 1432
	mov ecx, 1792
	mov edx, 1432
	call {vg_p521_add_mod_p}
	ret
	.p2align 6
