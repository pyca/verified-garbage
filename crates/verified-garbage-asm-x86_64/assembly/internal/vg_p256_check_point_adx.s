// The functions of `src/internal/vg_p256_check_point_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_check_point_adx:
	mov rdx, QWORD PTR [rdi+1120]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1128]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1136]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1144]
	sbb rdx, QWORD PTR [rdi+88]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rdx, QWORD PTR [rdi+1216]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1224]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1232]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1240]
	sbb rdx, QWORD PTR [rdi+88]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	movabs r15, 4810363372832
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+1152], r12
	mov QWORD PTR [rdi+1160], r13
	mov QWORD PTR [rdi+1168], r14
	mov QWORD PTR [rdi+1176], r15
	movabs r15, 5222680233248
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	mov r15d, 1184
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov r15d, 1152
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+1376], r12
	mov QWORD PTR [rdi+1384], r13
	mov QWORD PTR [rdi+1392], r14
	mov QWORD PTR [rdi+1400], r15
	movabs r15, 5909875000448
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+1408], r12
	mov QWORD PTR [rdi+1416], r13
	mov QWORD PTR [rdi+1424], r14
	mov QWORD PTR [rdi+1432], r15
	movabs r15, 1099511628928
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+1376], r12
	mov QWORD PTR [rdi+1384], r13
	mov QWORD PTR [rdi+1392], r14
	mov QWORD PTR [rdi+1400], r15
	mov r14d, 1408
	mov r15d, 1376
	mov r13d, 1280
	call {vg_p256_add_at}
	mov r14d, 1280
	mov r15d, 1344
	mov r13d, 1408
	call {vg_p256_add_at}
	mov r14d, 1248
	mov r15d, 1408
	mov r13d, 1376
	call {vg_p256_sub_at_adx}
	mov rdx, QWORD PTR [rdi+1376]
	or rdx, QWORD PTR [rdi+1384]
	or rdx, QWORD PTR [rdi+1392]
	or rdx, QWORD PTR [rdi+1400]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rcx, QWORD PTR [rdi+1472]
	mov r13d, 1280
	mov r14d, 320
	mov r15d, 1152
	call {vg_p256_select}
	mov r13d, 1440
	mov r14d, 352
	mov r15d, 1184
	call {vg_p256_select}
	ret
	.p2align 6
