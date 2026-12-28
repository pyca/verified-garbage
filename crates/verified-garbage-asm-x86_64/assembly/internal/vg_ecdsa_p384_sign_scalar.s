// The functions of `src/internal/vg_ecdsa_p384_sign_scalar.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_sign_scalar:
	mov esi, 1888
	mov edx, 1792
	mov ecx, 544
	call {vg_p384_mul_mod_n}
	mov esi, 1936
	mov edx, 1600
	mov ecx, 544
	call {vg_p384_mul_mod_n}
	mov esi, 1984
	mov edx, 1648
	mov ecx, 544
	call {vg_p384_mul_mod_n}
	mov esi, 2032
	mov edx, 1888
	mov ecx, 1936
	call {vg_p384_mul_mod_n}
	mov r8, QWORD PTR [rdi+2032]
	mov r9, QWORD PTR [rdi+2040]
	mov r10, QWORD PTR [rdi+2048]
	mov r11, QWORD PTR [rdi+2056]
	mov r12, QWORD PTR [rdi+2064]
	mov r13, QWORD PTR [rdi+2072]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1984]
	adc r9, QWORD PTR [rdi+1992]
	adc r10, QWORD PTR [rdi+2000]
	adc r11, QWORD PTR [rdi+2008]
	adc r12, QWORD PTR [rdi+2016]
	adc r13, QWORD PTR [rdi+2024]
	adc r14, 0
	mov QWORD PTR [rdi+4048], r8
	mov QWORD PTR [rdi+4056], r9
	mov QWORD PTR [rdi+4064], r10
	mov QWORD PTR [rdi+4072], r11
	mov QWORD PTR [rdi+4080], r12
	mov QWORD PTR [rdi+4088], r13
	sub r8, QWORD PTR [rdi+112]
	sbb r9, QWORD PTR [rdi+120]
	sbb r10, QWORD PTR [rdi+128]
	sbb r11, QWORD PTR [rdi+136]
	sbb r12, QWORD PTR [rdi+144]
	sbb r13, QWORD PTR [rdi+152]
	sbb r14, 0
	cmovb r8, QWORD PTR [rdi+4048]
	cmovb r9, QWORD PTR [rdi+4056]
	cmovb r10, QWORD PTR [rdi+4064]
	cmovb r11, QWORD PTR [rdi+4072]
	cmovb r12, QWORD PTR [rdi+4080]
	cmovb r13, QWORD PTR [rdi+4088]
	mov QWORD PTR [rdi+2032], r8
	mov QWORD PTR [rdi+2040], r9
	mov QWORD PTR [rdi+2048], r10
	mov QWORD PTR [rdi+2056], r11
	mov QWORD PTR [rdi+2064], r12
	mov QWORD PTR [rdi+2072], r13
	mov esi, 2080
	mov edx, 1456
	mov ecx, 2032
	call {vg_p384_mul_mod_n}
	mov esi, 2128
	mov edx, 2080
	mov ecx, 256
	call {vg_p384_mul_mod_n}
	call {vg_ecdsa_p384_sign_finish}
	ret
	.p2align 6
