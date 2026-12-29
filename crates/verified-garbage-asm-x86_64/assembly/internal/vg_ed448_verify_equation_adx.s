// The functions of `src/internal/vg_ed448_verify_equation_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_verify_equation_adx:
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov r8, rdi
	mov r9, rsi
	mov rdi, rcx
	mov rsi, rdx
	xor ebx, ebx
20:
	call {vg_ed448_r64_challenge_bits}
	jne 20b
	xor edx, edx
	mov BYTE PTR [rdi+2559], dl
	mov BYTE PTR [rdi+3016], dl
	mov BYTE PTR [rdi+3017], dl
	mov BYTE PTR [rdi+3018], dl
	mov BYTE PTR [rdi+3019], dl
	mov rsi, r9
	add rsi, 57
	xor ebx, ebx
21:
	call {vg_ed448_r64_scalar_bits}
	jne 21b
	xor edx, edx
	mov BYTE PTR [rdi+2047], dl
	mov BYTE PTR [rdi+2504], dl
	mov BYTE PTR [rdi+2505], dl
	mov BYTE PTR [rdi+2506], dl
	mov BYTE PTR [rdi+2507], dl
	call {vg_ed448_r64_verify_start}
	mov rsi, QWORD PTR [rdi+1672]
	mov QWORD PTR [rdi+1880], rsi
	mov ebx, 2
	mov QWORD PTR [rdi+1888], rbx
22:
	movabs rdx, -1727693407050006080
	call {vg_gf448_r64_copy_at}
	movabs rdx, 2307813334050669056
	call {vg_gf448_r64_copy_at}
	call {vg_ed448_r64_constants}
	mov rsi, QWORD PTR [rdi+1880]
	call {vg_ed448_r64_decode_y}
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 512
	call {vg_gf448_r64_sqr_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	mov ecx, 704
	movabs rdx, -9222527611924643008
	call {vg_gf448_r64_sub_at}
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 768
	mov rbx, rdi
	add rbx, 832
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	movq rbx, xmm6
	movq rsi, xmm7
	mov ecx, 704
	movabs rdx, 281474976710912
	call {vg_gf448_r64_sub_at}
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 896
	mov rbx, rdi
	add rbx, 256
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+320], r8
	mov QWORD PTR [rdi+328], r9
	mov QWORD PTR [rdi+336], r10
	mov QWORD PTR [rdi+344], r11
	mov QWORD PTR [rdi+352], r12
	mov QWORD PTR [rdi+360], r13
	mov QWORD PTR [rdi+368], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 320
	call {vg_gf448_r64_sqr_adx}
	mov QWORD PTR [rdi+320], r8
	mov QWORD PTR [rdi+328], r9
	mov QWORD PTR [rdi+336], r10
	mov QWORD PTR [rdi+344], r11
	mov QWORD PTR [rdi+352], r12
	mov QWORD PTR [rdi+360], r13
	mov QWORD PTR [rdi+368], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 896
	call {vg_gf448_r64_sqr_adx}
	mov QWORD PTR [rdi+384], r8
	mov QWORD PTR [rdi+392], r9
	mov QWORD PTR [rdi+400], r10
	mov QWORD PTR [rdi+408], r11
	mov QWORD PTR [rdi+416], r12
	mov QWORD PTR [rdi+424], r13
	mov QWORD PTR [rdi+432], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 384
	mov rbx, rdi
	add rbx, 896
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+384], r8
	mov QWORD PTR [rdi+392], r9
	mov QWORD PTR [rdi+400], r10
	mov QWORD PTR [rdi+408], r11
	mov QWORD PTR [rdi+416], r12
	mov QWORD PTR [rdi+424], r13
	mov QWORD PTR [rdi+432], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 384
	mov rbx, rdi
	add rbx, 256
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+448], r8
	mov QWORD PTR [rdi+456], r9
	mov QWORD PTR [rdi+464], r10
	mov QWORD PTR [rdi+472], r11
	mov QWORD PTR [rdi+480], r12
	mov QWORD PTR [rdi+488], r13
	mov QWORD PTR [rdi+496], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 448
	mov rbx, rdi
	add rbx, 320
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movabs rdx, -9221964661971221696
	call {vg_gf448_r64_copy_at}
	mov r12, QWORD PTR [rdi+1664]
	mov r13, QWORD PTR [rdi+1888]
	mov ebx, 1
	mov eax, 832
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 2
	mov eax, 1024
	mov edx, 1024
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 4
	mov eax, 1088
	mov edx, 1088
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 8
	mov eax, 1152
	mov edx, 1152
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 16
	mov eax, 1216
	mov edx, 1216
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 32
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 64
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 64
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 16
	mov eax, 1216
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 8
	mov eax, 1152
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 4
	mov eax, 1088
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 2
	mov eax, 1024
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 1
	mov eax, 832
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 223
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov QWORD PTR [rdi+1664], r12
	mov QWORD PTR [rdi+1888], r13
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 448
	mov rbx, rdi
	add rbx, 1408
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+448], r8
	mov QWORD PTR [rdi+456], r9
	mov QWORD PTR [rdi+464], r10
	mov QWORD PTR [rdi+472], r11
	mov QWORD PTR [rdi+480], r12
	mov QWORD PTR [rdi+488], r13
	mov QWORD PTR [rdi+496], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 448
	call {vg_gf448_r64_sqr_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 256
	mov rbx, rdi
	add rbx, 832
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	call {vg_ed448_r64_check_equal}
	call {vg_ed448_r64_decode_sign}
	mov ecx, 448
	movabs rdx, 4612530443357520320
	call {vg_gf448_r64_sub_at}
	mov ecx, 448
	movabs rdx, 4612530443357520704
	call {vg_gf448_r64_sub_at}
	mov rcx, QWORD PTR [rdi+1704]
	mov rax, QWORD PTR [rdi+448]
	mov rdx, QWORD PTR [rdi+832]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+448], rax
	mov QWORD PTR [rdi+832], rdx
	mov rax, QWORD PTR [rdi+456]
	mov rdx, QWORD PTR [rdi+840]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+456], rax
	mov QWORD PTR [rdi+840], rdx
	mov rax, QWORD PTR [rdi+464]
	mov rdx, QWORD PTR [rdi+848]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+464], rax
	mov QWORD PTR [rdi+848], rdx
	mov rax, QWORD PTR [rdi+472]
	mov rdx, QWORD PTR [rdi+856]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+472], rax
	mov QWORD PTR [rdi+856], rdx
	mov rax, QWORD PTR [rdi+480]
	mov rdx, QWORD PTR [rdi+864]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+480], rax
	mov QWORD PTR [rdi+864], rdx
	mov rax, QWORD PTR [rdi+488]
	mov rdx, QWORD PTR [rdi+872]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+488], rax
	mov QWORD PTR [rdi+872], rdx
	mov rax, QWORD PTR [rdi+496]
	mov rdx, QWORD PTR [rdi+880]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+496], rax
	mov QWORD PTR [rdi+880], rdx
	mov rsi, QWORD PTR [rdi+1664]
	mov QWORD PTR [rdi+1880], rsi
	mov rbx, QWORD PTR [rdi+1888]
	sub rbx, 1
	mov QWORD PTR [rdi+1888], rbx
	jne 22b
	call {vg_ed448_r64_constants}
	mov ecx, 448
	movabs rdx, -4611404543450677184
	call {vg_gf448_r64_sub_at}
	movabs rdx, 4612248968380809664
	call {vg_gf448_r64_copy_at}
	movabs rdx, -9222809086901353984
	call {vg_gf448_r64_copy_at}
	mov edx, 0
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 192
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 384
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 576
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 768
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 960
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 1152
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 1344
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 1536
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 1728
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 1920
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 2112
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 2304
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 2496
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 2688
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 2880
	call {vg_ed448_r64_table_store}
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
	mov edx, 3072
	call {vg_ed448_r64_table_store}
	xor ebx, ebx
	mov ecx, 16
23:
	movzx eax, BYTE PTR [rdi+rbx*1+2052]
	movzx edx, BYTE PTR [rdi+rbx*1+2051]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2050]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2049]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2048]
	add rax, rax
	add rax, rdx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	cmp rbx, 456
	jne 23b
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3072], r15b
	add rbx, 1
	xor ebx, ebx
	mov ecx, 16
24:
	movzx eax, BYTE PTR [rdi+rbx*1+2564]
	movzx edx, BYTE PTR [rdi+rbx*1+2563]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2562]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2561]
	add rax, rax
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2560]
	add rax, rax
	add rax, rdx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	cmp rbx, 456
	jne 24b
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	xor eax, eax
	xor edx, edx
	add rax, rcx
	add rax, 16
	and rax, 31
	mov r15, rax
	sub r15, 32
	cmp rax, 16
	cmovb r15, rax
	test rax, 1
	mov eax, 0
	cmove r15, rax
	add rcx, rdx
	add rcx, 16
	sub rcx, r15
	shr rcx, 1
	mov BYTE PTR [rdi+rbx*1+3536], r15b
	add rbx, 1
	mov r8, 0
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+64], r8
	mov QWORD PTR [rdi+72], r9
	mov QWORD PTR [rdi+80], r10
	mov QWORD PTR [rdi+88], r11
	mov QWORD PTR [rdi+96], r12
	mov QWORD PTR [rdi+104], r13
	mov QWORD PTR [rdi+112], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov esi, 461
25:
	sub rsi, 1
	call {vg_ed448_r64_point_double_adx}
	movzx r15d, BYTE PTR [rdi+rsi*1+3072]
	test r15, r15
	jne 26f
	jmp 27f
26:
	mov eax, 256
	sub rax, r15
	cmp r15, 128
	cmovae r15, rax
	call {vg_ed448_r64_base_select}
	call {vg_ed448_r64_zero}
	mov ecx, 576
	movabs rdx, 281474976710912
	call {vg_gf448_r64_sub_at}
	mov r8, QWORD PTR [rdi+576]
	mov r9, QWORD PTR [rdi+584]
	mov r10, QWORD PTR [rdi+592]
	mov r11, QWORD PTR [rdi+600]
	mov r12, QWORD PTR [rdi+608]
	mov r13, QWORD PTR [rdi+616]
	mov r14, QWORD PTR [rdi+624]
	movzx eax, BYTE PTR [rdi+rsi*1+3072]
	and rax, 128
	cmp rax, 128
	cmove r8, QWORD PTR [rdi+256]
	cmove r9, QWORD PTR [rdi+264]
	cmove r10, QWORD PTR [rdi+272]
	cmove r11, QWORD PTR [rdi+280]
	cmove r12, QWORD PTR [rdi+288]
	cmove r13, QWORD PTR [rdi+296]
	cmove r14, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
27:
	movzx r15d, BYTE PTR [rdi+rsi*1+3536]
	test r15, r15
	jne 28f
	jmp 29f
28:
	call {vg_ed448_r64_key_select}
	call {vg_ed448_r64_zero}
	mov ecx, 576
	movabs rdx, 281474976710912
	call {vg_gf448_r64_sub_at}
	mov r8, QWORD PTR [rdi+576]
	mov r9, QWORD PTR [rdi+584]
	mov r10, QWORD PTR [rdi+592]
	mov r11, QWORD PTR [rdi+600]
	mov r12, QWORD PTR [rdi+608]
	mov r13, QWORD PTR [rdi+616]
	mov r14, QWORD PTR [rdi+624]
	movzx eax, BYTE PTR [rdi+rsi*1+3536]
	and rax, 128
	cmp rax, 128
	cmove r8, QWORD PTR [rdi+256]
	cmove r9, QWORD PTR [rdi+264]
	cmove r10, QWORD PTR [rdi+272]
	cmove r11, QWORD PTR [rdi+280]
	cmove r12, QWORD PTR [rdi+288]
	cmove r13, QWORD PTR [rdi+296]
	cmove r14, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 192
	mov rbx, rdi
	add rbx, 704
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	movq rbx, xmm6
	movq rsi, xmm7
	call {vg_ed448_r64_point_add_affine_adx}
	call {vg_ed448_r64_point_accept}
29:
	test rsi, rsi
	jne 25b
	mov esi, 2
210:
	call {vg_ed448_r64_point_double_adx}
	sub rsi, 1
	jne 210b
	movabs rdx, 281474976710720
	call {vg_gf448_r64_copy_at}
	movabs rdx, 4611967493404098688
	call {vg_gf448_r64_copy_at}
	movabs rdx, -9223090561878064960
	call {vg_gf448_r64_copy_at}
	movabs rdx, 4611686018427389672
	call {vg_gf448_r64_copy_at}
	movabs rdx, -9223372036854773984
	call {vg_gf448_r64_copy_at}
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov esi, 2
211:
	call {vg_ed448_r64_point_double_adx}
	sub rsi, 1
	jne 211b
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 256
	mov rbx, rdi
	add rbx, 192
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 64
	mov rbx, rdi
	add rbx, 384
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+896], r8
	mov QWORD PTR [rdi+904], r9
	mov QWORD PTR [rdi+912], r10
	mov QWORD PTR [rdi+920], r11
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r14
	movq rbx, xmm6
	movq rsi, xmm7
	call {vg_ed448_r64_check_equal}
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 320
	mov rbx, rdi
	add rbx, 192
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	movq rbx, xmm6
	movq rsi, xmm7
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 128
	mov rbx, rdi
	add rbx, 384
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+896], r8
	mov QWORD PTR [rdi+904], r9
	mov QWORD PTR [rdi+912], r10
	mov QWORD PTR [rdi+920], r11
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r14
	movq rbx, xmm6
	movq rsi, xmm7
	call {vg_ed448_r64_check_equal}
	mov rdx, QWORD PTR [rdi+1688]
	cmp rdx, 1
	mov edx, 0
	adc rdx, 0
	mov rax, rdx
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.p2align 6
