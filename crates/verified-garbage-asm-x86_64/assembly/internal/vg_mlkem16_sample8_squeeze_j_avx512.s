// The functions of `src/internal/vg_mlkem16_sample8_squeeze_j_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_sample8_squeeze_j_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r11, rdx
	mov r8, rdi
	add r8, 2368
	mov r9, rsi
	add r9, 2368
	mov r10d, 3
	mov rax, QWORD PTR [r11]
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [r11+8]
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [rsi+88], rax
	mov rax, QWORD PTR [r11+24]
	mov QWORD PTR [rsi+120], rax
	mov rax, QWORD PTR [r11+32]
	mov QWORD PTR [rsi+152], rax
	mov rax, QWORD PTR [r11+40]
	mov QWORD PTR [rsi+184], rax
	mov rax, QWORD PTR [r11+48]
	mov QWORD PTR [rsi+216], rax
	mov rax, QWORD PTR [r11+56]
	mov QWORD PTR [rsi+248], rax
	mov rax, QWORD PTR [r11+64]
	mov QWORD PTR [rsi+280], rax
	mov rax, QWORD PTR [r11+72]
	mov QWORD PTR [rsi+312], rax
	mov rax, QWORD PTR [r11+80]
	mov QWORD PTR [rsi+344], rax
	mov rax, QWORD PTR [r11+88]
	mov QWORD PTR [rsi+376], rax
	mov rax, QWORD PTR [r11+96]
	mov QWORD PTR [rsi+408], rax
	mov rax, QWORD PTR [r11+104]
	mov QWORD PTR [rsi+440], rax
	mov rax, QWORD PTR [r11+112]
	mov QWORD PTR [rsi+472], rax
	mov rax, QWORD PTR [r11+120]
	mov QWORD PTR [rsi+504], rax
	mov rax, QWORD PTR [r11+128]
	mov QWORD PTR [rsi+536], rax
	mov rax, QWORD PTR [r11+136]
	mov QWORD PTR [rsi+568], rax
	mov rax, QWORD PTR [r11+144]
	mov QWORD PTR [rsi+600], rax
	mov rax, QWORD PTR [r11+152]
	mov QWORD PTR [rsi+632], rax
	mov rax, QWORD PTR [r11+160]
	mov QWORD PTR [rsi+664], rax
	mov rax, QWORD PTR [r11+168]
	mov QWORD PTR [rsi+696], rax
	mov rax, QWORD PTR [r11+176]
	mov QWORD PTR [rsi+728], rax
	mov rax, QWORD PTR [r11+184]
	mov QWORD PTR [rsi+760], rax
	mov rax, QWORD PTR [r11+192]
	mov QWORD PTR [rsi+792], rax
20:
	mov rax, QWORD PTR [r11+200]
	xor rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [r11+208]
	xor rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [r11+216]
	xor rax, QWORD PTR [rsi+88]
	mov QWORD PTR [rsi+88], rax
	mov rax, QWORD PTR [r11+224]
	xor rax, QWORD PTR [rsi+120]
	mov QWORD PTR [rsi+120], rax
	mov rax, QWORD PTR [r11+232]
	xor rax, QWORD PTR [rsi+152]
	mov QWORD PTR [rsi+152], rax
	mov rax, QWORD PTR [r11+240]
	xor rax, QWORD PTR [rsi+184]
	mov QWORD PTR [rsi+184], rax
	mov rax, QWORD PTR [r11+248]
	xor rax, QWORD PTR [rsi+216]
	mov QWORD PTR [rsi+216], rax
	mov rax, QWORD PTR [r11+256]
	xor rax, QWORD PTR [rsi+248]
	mov QWORD PTR [rsi+248], rax
	mov rax, QWORD PTR [r11+264]
	xor rax, QWORD PTR [rsi+280]
	mov QWORD PTR [rsi+280], rax
	mov rax, QWORD PTR [r11+272]
	xor rax, QWORD PTR [rsi+312]
	mov QWORD PTR [rsi+312], rax
	mov rax, QWORD PTR [r11+280]
	xor rax, QWORD PTR [rsi+344]
	mov QWORD PTR [rsi+344], rax
	mov rax, QWORD PTR [r11+288]
	xor rax, QWORD PTR [rsi+376]
	mov QWORD PTR [rsi+376], rax
	mov rax, QWORD PTR [r11+296]
	xor rax, QWORD PTR [rsi+408]
	mov QWORD PTR [rsi+408], rax
	mov rax, QWORD PTR [r11+304]
	xor rax, QWORD PTR [rsi+440]
	mov QWORD PTR [rsi+440], rax
	mov rax, QWORD PTR [r11+312]
	xor rax, QWORD PTR [rsi+472]
	mov QWORD PTR [rsi+472], rax
	mov rax, QWORD PTR [r11+320]
	xor rax, QWORD PTR [rsi+504]
	mov QWORD PTR [rsi+504], rax
	mov rax, QWORD PTR [r11+328]
	xor rax, QWORD PTR [rsi+536]
	mov QWORD PTR [rsi+536], rax
	add r11, 136
	call {vg_mlkem16_sample8_step_avx512}
	sub r10, 1
	jne 20b
	sub r11, 408
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [r11], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [r11+8], rax
	mov rax, QWORD PTR [rsi+88]
	mov QWORD PTR [r11+16], rax
	mov rax, QWORD PTR [rsi+120]
	mov QWORD PTR [r11+24], rax
	mov rax, QWORD PTR [rsi+152]
	mov QWORD PTR [r11+32], rax
	mov rax, QWORD PTR [rsi+184]
	mov QWORD PTR [r11+40], rax
	mov rax, QWORD PTR [rsi+216]
	mov QWORD PTR [r11+48], rax
	mov rax, QWORD PTR [rsi+248]
	mov QWORD PTR [r11+56], rax
	mov rax, QWORD PTR [rsi+280]
	mov QWORD PTR [r11+64], rax
	mov rax, QWORD PTR [rsi+312]
	mov QWORD PTR [r11+72], rax
	mov rax, QWORD PTR [rsi+344]
	mov QWORD PTR [r11+80], rax
	mov rax, QWORD PTR [rsi+376]
	mov QWORD PTR [r11+88], rax
	mov rax, QWORD PTR [rsi+408]
	mov QWORD PTR [r11+96], rax
	mov rax, QWORD PTR [rsi+440]
	mov QWORD PTR [r11+104], rax
	mov rax, QWORD PTR [rsi+472]
	mov QWORD PTR [r11+112], rax
	mov rax, QWORD PTR [rsi+504]
	mov QWORD PTR [r11+120], rax
	mov rax, QWORD PTR [rsi+536]
	mov QWORD PTR [r11+128], rax
	mov rax, QWORD PTR [rsi+568]
	mov QWORD PTR [r11+136], rax
	mov rax, QWORD PTR [rsi+600]
	mov QWORD PTR [r11+144], rax
	mov rax, QWORD PTR [rsi+632]
	mov QWORD PTR [r11+152], rax
	mov rax, QWORD PTR [rsi+664]
	mov QWORD PTR [r11+160], rax
	mov rax, QWORD PTR [rsi+696]
	mov QWORD PTR [r11+168], rax
	mov rax, QWORD PTR [rsi+728]
	mov QWORD PTR [r11+176], rax
	mov rax, QWORD PTR [rsi+760]
	mov QWORD PTR [r11+184], rax
	mov rax, QWORD PTR [rsi+792]
	mov QWORD PTR [r11+192], rax
	ret
	.cfi_endproc
	.p2align 6
