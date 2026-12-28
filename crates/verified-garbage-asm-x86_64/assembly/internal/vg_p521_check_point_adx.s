// The functions of `src/internal/vg_p521_check_point_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_check_point_adx:
	mov rdx, QWORD PTR [rdi+2440]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+2448]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+2456]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+2464]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+2472]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+2480]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+2488]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+2496]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+2504]
	sbb rdx, QWORD PTR [rdi+128]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov rdx, QWORD PTR [rdi+2656]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+2664]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+2672]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+2680]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+2688]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+2696]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+2704]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+2712]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+2720]
	sbb rdx, QWORD PTR [rdi+128]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov esi, 2512
	mov edx, 2440
	mov ecx, 2872
	call {vg_p521_mul_mod_p_adx}
	mov esi, 2584
	mov edx, 2656
	mov ecx, 2872
	call {vg_p521_mul_mod_p_adx}
	mov esi, 2728
	mov edx, 2584
	mov ecx, 2584
	call {vg_p521_mul_mod_p_adx}
	mov esi, 3016
	mov edx, 2512
	mov ecx, 2512
	call {vg_p521_mul_mod_p_adx}
	mov esi, 3088
	mov edx, 3016
	mov ecx, 2512
	call {vg_p521_mul_mod_p_adx}
	mov esi, 3016
	mov edx, 496
	mov ecx, 2512
	call {vg_p521_mul_mod_p_adx}
	mov eax, 3088
	mov ecx, 3016
	mov edx, 2800
	call {vg_p521_add_mod_p}
	mov eax, 2800
	mov ecx, 2944
	mov edx, 3088
	call {vg_p521_add_mod_p}
	mov eax, 2728
	mov ecx, 3088
	mov edx, 3016
	call {vg_p521_sub_mod_p}
	mov rdx, QWORD PTR [rdi+3016]
	or rdx, QWORD PTR [rdi+3024]
	or rdx, QWORD PTR [rdi+3032]
	or rdx, QWORD PTR [rdi+3040]
	or rdx, QWORD PTR [rdi+3048]
	or rdx, QWORD PTR [rdi+3056]
	or rdx, QWORD PTR [rdi+3064]
	or rdx, QWORD PTR [rdi+3072]
	or rdx, QWORD PTR [rdi+3080]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov rcx, QWORD PTR [rdi+3232]
	mov rax, QWORD PTR [rdi+640]
	mov rdx, QWORD PTR [rdi+2512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2800], rax
	mov rax, QWORD PTR [rdi+648]
	mov rdx, QWORD PTR [rdi+2520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2808], rax
	mov rax, QWORD PTR [rdi+656]
	mov rdx, QWORD PTR [rdi+2528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2816], rax
	mov rax, QWORD PTR [rdi+664]
	mov rdx, QWORD PTR [rdi+2536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2824], rax
	mov rax, QWORD PTR [rdi+672]
	mov rdx, QWORD PTR [rdi+2544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2832], rax
	mov rax, QWORD PTR [rdi+680]
	mov rdx, QWORD PTR [rdi+2552]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2840], rax
	mov rax, QWORD PTR [rdi+688]
	mov rdx, QWORD PTR [rdi+2560]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2848], rax
	mov rax, QWORD PTR [rdi+696]
	mov rdx, QWORD PTR [rdi+2568]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2856], rax
	mov rax, QWORD PTR [rdi+704]
	mov rdx, QWORD PTR [rdi+2576]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2864], rax
	mov rax, QWORD PTR [rdi+712]
	mov rdx, QWORD PTR [rdi+2584]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3160], rax
	mov rax, QWORD PTR [rdi+720]
	mov rdx, QWORD PTR [rdi+2592]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3168], rax
	mov rax, QWORD PTR [rdi+728]
	mov rdx, QWORD PTR [rdi+2600]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3176], rax
	mov rax, QWORD PTR [rdi+736]
	mov rdx, QWORD PTR [rdi+2608]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3184], rax
	mov rax, QWORD PTR [rdi+744]
	mov rdx, QWORD PTR [rdi+2616]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3192], rax
	mov rax, QWORD PTR [rdi+752]
	mov rdx, QWORD PTR [rdi+2624]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3200], rax
	mov rax, QWORD PTR [rdi+760]
	mov rdx, QWORD PTR [rdi+2632]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3208], rax
	mov rax, QWORD PTR [rdi+768]
	mov rdx, QWORD PTR [rdi+2640]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3216], rax
	mov rax, QWORD PTR [rdi+776]
	mov rdx, QWORD PTR [rdi+2648]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3224], rax
	ret
	.p2align 6
