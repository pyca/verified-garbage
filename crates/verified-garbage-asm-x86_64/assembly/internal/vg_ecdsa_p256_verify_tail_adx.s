// The functions of `src/internal/vg_ecdsa_p256_verify_tail_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p256_verify_tail_adx:
	mov r15d, 576
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+576], r12
	mov QWORD PTR [rdi+584], r13
	mov QWORD PTR [rdi+592], r14
	mov QWORD PTR [rdi+600], r15
	mov eax, 3
	mov QWORD PTR [rdi+1152], rax
	movabs rax, -17179869185
	mov QWORD PTR [rdi+1160], rax
	mov rax, -2
	mov QWORD PTR [rdi+1168], rax
	movabs rax, 21474836477
	mov QWORD PTR [rdi+1176], rax
	movabs rax, -7290930562918386328
	mov QWORD PTR [rdi+992], rax
	movabs rax, -8525026828342093519
	mov QWORD PTR [rdi+1000], rax
	movabs rax, -7205364892169234761
	mov QWORD PTR [rdi+1008], rax
	movabs rax, -7465688212940058645
	mov QWORD PTR [rdi+1016], rax
	movabs rax, 884452912994769582
	mov QWORD PTR [rdi+96], rax
	movabs rax, 4834901530490986875
	mov QWORD PTR [rdi+104], rax
	xor eax, eax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	movabs r15, 4535485465728
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+1152], r12
	mov QWORD PTR [rdi+1160], r13
	mov QWORD PTR [rdi+1168], r14
	mov QWORD PTR [rdi+1176], r15
	movabs r15, 4947802325568
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	mov r14d, 512
	mov r15d, 1184
	mov r13d, 1344
	call {vg_p256_sub_at_adx}
	mov r14d, 1152
	mov r15d, 992
	mov r13d, 1152
	call {vg_p256_add_at}
	movabs r15, 4947802325568
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	mov r14d, 512
	mov r15d, 1184
	mov r13d, 1280
	call {vg_p256_sub_at_adx}
	mov rdx, QWORD PTR [rdi+1344]
	or rdx, QWORD PTR [rdi+1352]
	or rdx, QWORD PTR [rdi+1360]
	or rdx, QWORD PTR [rdi+1368]
	cmp rdx, 1
	sbb rdx, rdx
	mov rcx, rdx
	mov rdx, QWORD PTR [rdi+1056]
	sub rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1064]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1072]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1080]
	sbb rdx, QWORD PTR [rdi+120]
	sbb rax, rax
	mov r12, rax
	mov rdx, QWORD PTR [rdi+1280]
	or rdx, QWORD PTR [rdi+1288]
	or rdx, QWORD PTR [rdi+1296]
	or rdx, QWORD PTR [rdi+1304]
	cmp rdx, 1
	sbb rdx, rdx
	and rdx, r12
	or rdx, rcx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rdx, QWORD PTR [rdi+576]
	or rdx, QWORD PTR [rdi+584]
	or rdx, QWORD PTR [rdi+592]
	or rdx, QWORD PTR [rdi+600]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1472]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.p2align 6
