// The functions of `src/internal/vg_p384_jac_add_cached.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_jac_add_cached:
	movq xmm9, r12
	movq xmm10, r13
	movq xmm11, r14
	movq xmm12, r15
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	test rdx, rdx
	je 20f
	mov rdx, QWORD PTR [rdi+1120]
	or rdx, QWORD PTR [rdi+1128]
	or rdx, QWORD PTR [rdi+1136]
	or rdx, QWORD PTR [rdi+1144]
	or rdx, QWORD PTR [rdi+1152]
	or rdx, QWORD PTR [rdi+1160]
	test rdx, rdx
	je 22f
	mov esi, 976
	mov edx, 832
	mov ecx, 1120
	call {vg_p384_mul_mod_p}
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 1264
	mov edx, 736
	mov ecx, 6160
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1024
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 1360
	mov edx, 784
	mov ecx, 6208
	call {vg_p384_mul_mod_p}
	mov esi, 1408
	mov edx, 1072
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 1408
	mov edx, 1408
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1312
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 1408
	mov edx, 1408
	mov ecx, 1360
	call {vg_p384_sub}
	call {vg_p384_jac_add_tail}
	jmp 23f
22:
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+1016], rax
23:
	jmp 21f
20:
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+1016], rax
21:
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+984]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [rdi+872], rax
	movq r12, xmm9
	movq r13, xmm10
	movq r14, xmm11
	movq r15, xmm12
	ret
	.p2align 6
