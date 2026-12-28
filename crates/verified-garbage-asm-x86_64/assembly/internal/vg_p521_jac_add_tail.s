// The functions of `src/internal/vg_p521_jac_add_tail.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_jac_add_tail:
	mov rdx, QWORD PTR [rdi+1936]
	or rdx, QWORD PTR [rdi+1944]
	or rdx, QWORD PTR [rdi+1952]
	or rdx, QWORD PTR [rdi+1960]
	or rdx, QWORD PTR [rdi+1968]
	or rdx, QWORD PTR [rdi+1976]
	or rdx, QWORD PTR [rdi+1984]
	or rdx, QWORD PTR [rdi+1992]
	or rdx, QWORD PTR [rdi+2000]
	test rdx, rdx
	je 20f
	mov esi, 1720
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov esi, 1792
	mov edx, 1720
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov esi, 1864
	mov edx, 1864
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov esi, 1288
	mov edx, 2080
	mov ecx, 2080
	call {vg_p521_mul_mod_p}
	mov eax, 1288
	mov ecx, 1792
	mov edx, 1288
	call {vg_p521_sub_mod_p}
	mov eax, 1288
	mov ecx, 1864
	mov edx, 1288
	call {vg_p521_sub_mod_p}
	mov eax, 1288
	mov ecx, 1864
	mov edx, 1288
	call {vg_p521_sub_mod_p}
	mov eax, 1864
	mov ecx, 1288
	mov edx, 1360
	call {vg_p521_sub_mod_p}
	mov esi, 1360
	mov edx, 2080
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov eax, 1360
	mov ecx, 2008
	mov edx, 1360
	call {vg_p521_sub_mod_p}
	mov esi, 1432
	mov edx, 1432
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	jmp 21f
20:
	mov rdx, QWORD PTR [rdi+2080]
	or rdx, QWORD PTR [rdi+2088]
	or rdx, QWORD PTR [rdi+2096]
	or rdx, QWORD PTR [rdi+2104]
	or rdx, QWORD PTR [rdi+2112]
	or rdx, QWORD PTR [rdi+2120]
	or rdx, QWORD PTR [rdi+2128]
	or rdx, QWORD PTR [rdi+2136]
	or rdx, QWORD PTR [rdi+2144]
	test rdx, rdx
	je 22f
	xor eax, eax
	mov QWORD PTR [rdi+1288], rax
	mov QWORD PTR [rdi+1296], rax
	mov QWORD PTR [rdi+1304], rax
	mov QWORD PTR [rdi+1312], rax
	mov QWORD PTR [rdi+1320], rax
	mov QWORD PTR [rdi+1328], rax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov QWORD PTR [rdi+1352], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+1360], rax
	xor eax, eax
	mov QWORD PTR [rdi+1368], rax
	mov QWORD PTR [rdi+1376], rax
	mov QWORD PTR [rdi+1384], rax
	mov QWORD PTR [rdi+1392], rax
	mov QWORD PTR [rdi+1400], rax
	mov QWORD PTR [rdi+1408], rax
	mov QWORD PTR [rdi+1416], rax
	mov QWORD PTR [rdi+1424], rax
	xor eax, eax
	mov QWORD PTR [rdi+1432], rax
	mov QWORD PTR [rdi+1440], rax
	mov QWORD PTR [rdi+1448], rax
	mov QWORD PTR [rdi+1456], rax
	mov QWORD PTR [rdi+1464], rax
	mov QWORD PTR [rdi+1472], rax
	mov QWORD PTR [rdi+1480], rax
	mov QWORD PTR [rdi+1488], rax
	mov QWORD PTR [rdi+1496], rax
	jmp 23f
22:
	call {vg_p521_jac_double_core}
23:
21:
	ret
	.p2align 6
