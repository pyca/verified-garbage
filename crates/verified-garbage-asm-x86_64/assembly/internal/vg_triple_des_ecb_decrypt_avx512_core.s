// The functions of `src/internal/vg_triple_des_ecb_decrypt_avx512_core.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_ecb_decrypt_avx512_core:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 1032
	.cfi_def_cfa_offset 1040
	test byte ptr [rsp], 0
	mov rcx, rsp
	add rcx, 8
	cmp rdx, 512
	jb 20f
	mov QWORD PTR [rcx+1016], rbx
	mov QWORD PTR [rcx+1008], r12
	mov QWORD PTR [rcx+1000], r13
21:
	call {vg_triple_des_transpose_512}
	mov r11, 3
22:
	cmp r11, 3
	je 23f
	cmp r11, 2
	je 25f
	mov r8, rdi
	add r8, 120
	mov r9, -8
	jmp 26f
25:
	mov r8, rdi
	add r8, 128
	mov r9, 8
26:
	jmp 24f
23:
	mov r8, rdi
	add r8, 376
	mov r9, -8
24:
	mov r10, 16
	mov r12, rsi
	add r12, 64
	mov r13, rsi
	call {vg_triple_des_rounds_512}
	jne 22b
	call {vg_triple_des_transpose_512}
	add rsi, 4096
	sub rdx, 512
	cmp rdx, 512
	jae 21b
	mov rbx, QWORD PTR [rcx+1016]
	mov r12, QWORD PTR [rcx+1008]
	mov r13, QWORD PTR [rcx+1000]
	vzeroupper
20:
	cmp rdx, 256
	jb 27f
	mov QWORD PTR [rcx+1016], rbx
	mov QWORD PTR [rcx+1008], r12
	mov QWORD PTR [rcx+1000], r13
28:
	call {vg_triple_des_transpose_256}
	mov rbx, -1
	vmovq xmm15, rbx
	vpbroadcastq ymm15, xmm15
	mov r11, 3
29:
	cmp r11, 3
	je 210f
	cmp r11, 2
	je 212f
	mov r8, rdi
	add r8, 120
	mov r9, -8
	jmp 213f
212:
	mov r8, rdi
	add r8, 128
	mov r9, 8
213:
	jmp 211f
210:
	mov r8, rdi
	add r8, 376
	mov r9, -8
211:
	mov r10, 16
	mov r12, rsi
	add r12, 32
	mov r13, rsi
	call {vg_triple_des_rounds_256}
	jne 29b
	call {vg_triple_des_transpose_256}
	add rsi, 2048
	sub rdx, 256
	cmp rdx, 256
	jae 28b
	mov rbx, QWORD PTR [rcx+1016]
	mov r12, QWORD PTR [rcx+1008]
	mov r13, QWORD PTR [rcx+1000]
	vzeroupper
27:
	call {vg_triple_des_ecb_decrypt_scratch}
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	add rsp, 1032
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
