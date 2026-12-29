// The functions of `src/internal/vg_p256_check_point.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_check_point:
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
	mov r14d, 1120
	movabs r15, -9222246136947931872
	call {vg_p256_mul_at}
	mov r14d, 1216
	movabs r15, -6916403127734237920
	call {vg_p256_mul_at}
	mov r14d, 1184
	movabs r15, -2304717109306850144
	call {vg_p256_mul_at}
	mov r14d, 1152
	movabs r15, 6918936402524636288
	call {vg_p256_mul_at}
	mov r14d, 1376
	movabs r15, -9221964661971221376
	call {vg_p256_mul_at}
	mov r14d, 256
	movabs r15, 6918936402524636288
	call {vg_p256_mul_at}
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
	call {vg_p256_sub_at}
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
