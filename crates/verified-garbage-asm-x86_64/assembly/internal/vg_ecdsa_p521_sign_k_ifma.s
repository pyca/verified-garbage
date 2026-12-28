// The functions of `src/internal/vg_ecdsa_p521_sign_k_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p521_sign_k_ifma:
	call {vg_p521_setup}
	mov rax, QWORD PTR [rdi+2440]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+2448]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+2440], rax
	mov rax, QWORD PTR [rdi+2448]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+2456]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+2448], rax
	mov rax, QWORD PTR [rdi+2456]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+2464]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+2456], rax
	mov rax, QWORD PTR [rdi+2464]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+2472]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+2464], rax
	mov rax, QWORD PTR [rdi+2472]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+2480]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+2472], rax
	mov rax, QWORD PTR [rdi+2480]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+2488]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+2480], rax
	mov rax, QWORD PTR [rdi+2488]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+2496]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+2488], rax
	mov rax, QWORD PTR [rdi+2496]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+2504]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+2496], rax
	mov rax, QWORD PTR [rdi+2504]
	shr rax, 7
	mov QWORD PTR [rdi+2504], rax
	call {vg_p521_mul_base_ifma}
	mov esi, 1288
	mov edx, 64
	call {vg_p521_copy}
	mov esi, 1360
	mov edx, 1216
	call {vg_p521_copy}
	mov eax, 1
	mov QWORD PTR [rdi+4024], rax
	xor eax, eax
	mov QWORD PTR [rdi+2224], rax
	xor eax, eax
	mov QWORD PTR [rdi+2232], rax
	movabs rax, 70368744177664
	mov QWORD PTR [rdi+2240], rax
	xor eax, eax
	mov QWORD PTR [rdi+2248], rax
	xor eax, eax
	mov QWORD PTR [rdi+2256], rax
	xor eax, eax
	mov QWORD PTR [rdi+2264], rax
	xor eax, eax
	mov QWORD PTR [rdi+2272], rax
	xor eax, eax
	mov QWORD PTR [rdi+2280], rax
	xor eax, eax
	mov QWORD PTR [rdi+2288], rax
	call {vg_inv9_ifma}
	mov esi, 2512
	mov edx, 1072
	mov ecx, 2152
	call {vg_p521_mul_mod_p_adx}
	mov esi, 2584
	mov edx, 2512
	mov ecx, 352
	call {vg_p521_mul_mod_p_adx}
	call {vg_ecdsa_p521_sign_r}
	call {vg_ecdsa_p521_sign_scalar_ifma}
	ret
	.p2align 6
