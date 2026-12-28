// The functions of `src/internal/vg_p384_jac_add_tail.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_jac_add_tail:
	mov rdx, QWORD PTR [rdi+1312]
	or rdx, QWORD PTR [rdi+1320]
	or rdx, QWORD PTR [rdi+1328]
	or rdx, QWORD PTR [rdi+1336]
	or rdx, QWORD PTR [rdi+1344]
	or rdx, QWORD PTR [rdi+1352]
	test rdx, rdx
	je 20f
	mov esi, 1168
	mov edx, 1312
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov esi, 1216
	mov edx, 1168
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov esi, 1264
	mov edx, 1264
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 880
	mov edx, 1408
	mov ecx, 1408
	call {vg_p384_mul_mod_p}
	mov esi, 880
	mov edx, 880
	mov ecx, 1216
	call {vg_p384_sub}
	mov esi, 880
	mov edx, 880
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 880
	mov edx, 880
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 928
	mov edx, 1264
	mov ecx, 880
	call {vg_p384_sub}
	mov esi, 928
	mov edx, 1408
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 928
	mov edx, 928
	mov ecx, 1360
	call {vg_p384_sub}
	mov esi, 976
	mov edx, 976
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	jmp 21f
20:
	mov rdx, QWORD PTR [rdi+1408]
	or rdx, QWORD PTR [rdi+1416]
	or rdx, QWORD PTR [rdi+1424]
	or rdx, QWORD PTR [rdi+1432]
	or rdx, QWORD PTR [rdi+1440]
	or rdx, QWORD PTR [rdi+1448]
	test rdx, rdx
	je 22f
	xor eax, eax
	mov QWORD PTR [rdi+880], rax
	mov QWORD PTR [rdi+888], rax
	mov QWORD PTR [rdi+896], rax
	mov QWORD PTR [rdi+904], rax
	mov QWORD PTR [rdi+912], rax
	mov QWORD PTR [rdi+920], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+928], rax
	mov eax, -1
	mov QWORD PTR [rdi+936], rax
	mov eax, 1
	mov QWORD PTR [rdi+944], rax
	xor eax, eax
	mov QWORD PTR [rdi+952], rax
	mov QWORD PTR [rdi+960], rax
	mov QWORD PTR [rdi+968], rax
	xor eax, eax
	mov QWORD PTR [rdi+976], rax
	mov QWORD PTR [rdi+984], rax
	mov QWORD PTR [rdi+992], rax
	mov QWORD PTR [rdi+1000], rax
	mov QWORD PTR [rdi+1008], rax
	mov QWORD PTR [rdi+1016], rax
	jmp 23f
22:
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 1216
	mov edx, 784
	mov ecx, 784
	call {vg_p384_mul_mod_p}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_add}
	mov esi, 1264
	mov edx, 736
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 736
	mov ecx, 1168
	call {vg_p384_sub}
	mov esi, 880
	mov edx, 736
	mov ecx, 1168
	call {vg_p384_add}
	mov esi, 1312
	mov edx, 1312
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov esi, 880
	mov edx, 1312
	mov ecx, 1312
	call {vg_p384_add}
	mov esi, 1312
	mov edx, 880
	mov ecx, 1312
	call {vg_p384_add}
	mov esi, 1264
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 976
	mov edx, 784
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 976
	mov edx, 976
	mov ecx, 976
	call {vg_p384_add}
	mov esi, 880
	mov edx, 1312
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov esi, 880
	mov edx, 880
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 880
	mov edx, 880
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 928
	mov edx, 1264
	mov ecx, 880
	call {vg_p384_sub}
	mov esi, 928
	mov edx, 1312
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_add}
	mov esi, 928
	mov edx, 928
	mov ecx, 1216
	call {vg_p384_sub}
23:
21:
	ret
	.p2align 6
