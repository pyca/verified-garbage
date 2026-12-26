// The functions of `src/internal/vg_ifma_to52_4096.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ifma_to52_4096:
	.cfi_startproc
	.cfi_undefined r12
	mov rax, QWORD PTR [rsi]
	and rax, r12
	mov QWORD PTR [r11], rax
	mov rax, QWORD PTR [rsi]
	shr rax, 52
	mov rcx, QWORD PTR [rsi+8]
	shl rcx, 12
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+32], rax
	mov rax, QWORD PTR [rsi+8]
	shr rax, 40
	mov rcx, QWORD PTR [rsi+16]
	shl rcx, 24
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+64], rax
	mov rax, QWORD PTR [rsi+16]
	shr rax, 28
	mov rcx, QWORD PTR [rsi+24]
	shl rcx, 36
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+96], rax
	mov rax, QWORD PTR [rsi+24]
	shr rax, 16
	mov rcx, QWORD PTR [rsi+32]
	shl rcx, 48
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+128], rax
	mov rax, QWORD PTR [rsi+32]
	shr rax, 4
	and rax, r12
	mov QWORD PTR [r11+160], rax
	mov rax, QWORD PTR [rsi+32]
	shr rax, 56
	mov rcx, QWORD PTR [rsi+40]
	shl rcx, 8
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+192], rax
	mov rax, QWORD PTR [rsi+40]
	shr rax, 44
	mov rcx, QWORD PTR [rsi+48]
	shl rcx, 20
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+224], rax
	mov rax, QWORD PTR [rsi+48]
	shr rax, 32
	mov rcx, QWORD PTR [rsi+56]
	shl rcx, 32
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+256], rax
	mov rax, QWORD PTR [rsi+56]
	shr rax, 20
	mov rcx, QWORD PTR [rsi+64]
	shl rcx, 44
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+288], rax
	mov rax, QWORD PTR [rsi+64]
	shr rax, 8
	and rax, r12
	mov QWORD PTR [r11+320], rax
	mov rax, QWORD PTR [rsi+64]
	shr rax, 60
	mov rcx, QWORD PTR [rsi+72]
	shl rcx, 4
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+352], rax
	mov rax, QWORD PTR [rsi+72]
	shr rax, 48
	mov rcx, QWORD PTR [rsi+80]
	shl rcx, 16
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+384], rax
	mov rax, QWORD PTR [rsi+80]
	shr rax, 36
	mov rcx, QWORD PTR [rsi+88]
	shl rcx, 28
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+416], rax
	mov rax, QWORD PTR [rsi+88]
	shr rax, 24
	mov rcx, QWORD PTR [rsi+96]
	shl rcx, 40
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+448], rax
	mov rax, QWORD PTR [rsi+96]
	shr rax, 12
	and rax, r12
	mov QWORD PTR [r11+480], rax
	mov rax, QWORD PTR [rsi+104]
	and rax, r12
	mov QWORD PTR [r11+512], rax
	mov rax, QWORD PTR [rsi+104]
	shr rax, 52
	mov rcx, QWORD PTR [rsi+112]
	shl rcx, 12
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+544], rax
	mov rax, QWORD PTR [rsi+112]
	shr rax, 40
	mov rcx, QWORD PTR [rsi+120]
	shl rcx, 24
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+576], rax
	mov rax, QWORD PTR [rsi+120]
	shr rax, 28
	mov rcx, QWORD PTR [rsi+128]
	shl rcx, 36
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+608], rax
	mov rax, QWORD PTR [rsi+128]
	shr rax, 16
	mov rcx, QWORD PTR [rsi+136]
	shl rcx, 48
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+8], rax
	mov rax, QWORD PTR [rsi+136]
	shr rax, 4
	and rax, r12
	mov QWORD PTR [r11+40], rax
	mov rax, QWORD PTR [rsi+136]
	shr rax, 56
	mov rcx, QWORD PTR [rsi+144]
	shl rcx, 8
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+72], rax
	mov rax, QWORD PTR [rsi+144]
	shr rax, 44
	mov rcx, QWORD PTR [rsi+152]
	shl rcx, 20
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+104], rax
	mov rax, QWORD PTR [rsi+152]
	shr rax, 32
	mov rcx, QWORD PTR [rsi+160]
	shl rcx, 32
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+136], rax
	mov rax, QWORD PTR [rsi+160]
	shr rax, 20
	mov rcx, QWORD PTR [rsi+168]
	shl rcx, 44
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+168], rax
	mov rax, QWORD PTR [rsi+168]
	shr rax, 8
	and rax, r12
	mov QWORD PTR [r11+200], rax
	mov rax, QWORD PTR [rsi+168]
	shr rax, 60
	mov rcx, QWORD PTR [rsi+176]
	shl rcx, 4
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+232], rax
	mov rax, QWORD PTR [rsi+176]
	shr rax, 48
	mov rcx, QWORD PTR [rsi+184]
	shl rcx, 16
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+264], rax
	mov rax, QWORD PTR [rsi+184]
	shr rax, 36
	mov rcx, QWORD PTR [rsi+192]
	shl rcx, 28
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+296], rax
	mov rax, QWORD PTR [rsi+192]
	shr rax, 24
	mov rcx, QWORD PTR [rsi+200]
	shl rcx, 40
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+328], rax
	mov rax, QWORD PTR [rsi+200]
	shr rax, 12
	and rax, r12
	mov QWORD PTR [r11+360], rax
	mov rax, QWORD PTR [rsi+208]
	and rax, r12
	mov QWORD PTR [r11+392], rax
	mov rax, QWORD PTR [rsi+208]
	shr rax, 52
	mov rcx, QWORD PTR [rsi+216]
	shl rcx, 12
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+424], rax
	mov rax, QWORD PTR [rsi+216]
	shr rax, 40
	mov rcx, QWORD PTR [rsi+224]
	shl rcx, 24
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+456], rax
	mov rax, QWORD PTR [rsi+224]
	shr rax, 28
	mov rcx, QWORD PTR [rsi+232]
	shl rcx, 36
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+488], rax
	mov rax, QWORD PTR [rsi+232]
	shr rax, 16
	mov rcx, QWORD PTR [rsi+240]
	shl rcx, 48
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+520], rax
	mov rax, QWORD PTR [rsi+240]
	shr rax, 4
	and rax, r12
	mov QWORD PTR [r11+552], rax
	mov rax, QWORD PTR [rsi+240]
	shr rax, 56
	mov rcx, QWORD PTR [rsi+248]
	shl rcx, 8
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+584], rax
	mov rax, QWORD PTR [rsi+248]
	shr rax, 44
	mov rcx, QWORD PTR [rsi+256]
	shl rcx, 20
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+616], rax
	mov rax, QWORD PTR [rsi+256]
	shr rax, 32
	mov rcx, QWORD PTR [rsi+264]
	shl rcx, 32
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+16], rax
	mov rax, QWORD PTR [rsi+264]
	shr rax, 20
	mov rcx, QWORD PTR [rsi+272]
	shl rcx, 44
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+48], rax
	mov rax, QWORD PTR [rsi+272]
	shr rax, 8
	and rax, r12
	mov QWORD PTR [r11+80], rax
	mov rax, QWORD PTR [rsi+272]
	shr rax, 60
	mov rcx, QWORD PTR [rsi+280]
	shl rcx, 4
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+112], rax
	mov rax, QWORD PTR [rsi+280]
	shr rax, 48
	mov rcx, QWORD PTR [rsi+288]
	shl rcx, 16
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+144], rax
	mov rax, QWORD PTR [rsi+288]
	shr rax, 36
	mov rcx, QWORD PTR [rsi+296]
	shl rcx, 28
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+176], rax
	mov rax, QWORD PTR [rsi+296]
	shr rax, 24
	mov rcx, QWORD PTR [rsi+304]
	shl rcx, 40
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+208], rax
	mov rax, QWORD PTR [rsi+304]
	shr rax, 12
	and rax, r12
	mov QWORD PTR [r11+240], rax
	mov rax, QWORD PTR [rsi+312]
	and rax, r12
	mov QWORD PTR [r11+272], rax
	mov rax, QWORD PTR [rsi+312]
	shr rax, 52
	mov rcx, QWORD PTR [rsi+320]
	shl rcx, 12
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+304], rax
	mov rax, QWORD PTR [rsi+320]
	shr rax, 40
	mov rcx, QWORD PTR [rsi+328]
	shl rcx, 24
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+336], rax
	mov rax, QWORD PTR [rsi+328]
	shr rax, 28
	mov rcx, QWORD PTR [rsi+336]
	shl rcx, 36
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+368], rax
	mov rax, QWORD PTR [rsi+336]
	shr rax, 16
	mov rcx, QWORD PTR [rsi+344]
	shl rcx, 48
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+400], rax
	mov rax, QWORD PTR [rsi+344]
	shr rax, 4
	and rax, r12
	mov QWORD PTR [r11+432], rax
	mov rax, QWORD PTR [rsi+344]
	shr rax, 56
	mov rcx, QWORD PTR [rsi+352]
	shl rcx, 8
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+464], rax
	mov rax, QWORD PTR [rsi+352]
	shr rax, 44
	mov rcx, QWORD PTR [rsi+360]
	shl rcx, 20
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+496], rax
	mov rax, QWORD PTR [rsi+360]
	shr rax, 32
	mov rcx, QWORD PTR [rsi+368]
	shl rcx, 32
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+528], rax
	mov rax, QWORD PTR [rsi+368]
	shr rax, 20
	mov rcx, QWORD PTR [rsi+376]
	shl rcx, 44
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+560], rax
	mov rax, QWORD PTR [rsi+376]
	shr rax, 8
	and rax, r12
	mov QWORD PTR [r11+592], rax
	mov rax, QWORD PTR [rsi+376]
	shr rax, 60
	mov rcx, QWORD PTR [rsi+384]
	shl rcx, 4
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+624], rax
	mov rax, QWORD PTR [rsi+384]
	shr rax, 48
	mov rcx, QWORD PTR [rsi+392]
	shl rcx, 16
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+24], rax
	mov rax, QWORD PTR [rsi+392]
	shr rax, 36
	mov rcx, QWORD PTR [rsi+400]
	shl rcx, 28
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+56], rax
	mov rax, QWORD PTR [rsi+400]
	shr rax, 24
	mov rcx, QWORD PTR [rsi+408]
	shl rcx, 40
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+88], rax
	mov rax, QWORD PTR [rsi+408]
	shr rax, 12
	and rax, r12
	mov QWORD PTR [r11+120], rax
	mov rax, QWORD PTR [rsi+416]
	and rax, r12
	mov QWORD PTR [r11+152], rax
	mov rax, QWORD PTR [rsi+416]
	shr rax, 52
	mov rcx, QWORD PTR [rsi+424]
	shl rcx, 12
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+184], rax
	mov rax, QWORD PTR [rsi+424]
	shr rax, 40
	mov rcx, QWORD PTR [rsi+432]
	shl rcx, 24
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+216], rax
	mov rax, QWORD PTR [rsi+432]
	shr rax, 28
	mov rcx, QWORD PTR [rsi+440]
	shl rcx, 36
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+248], rax
	mov rax, QWORD PTR [rsi+440]
	shr rax, 16
	mov rcx, QWORD PTR [rsi+448]
	shl rcx, 48
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+280], rax
	mov rax, QWORD PTR [rsi+448]
	shr rax, 4
	and rax, r12
	mov QWORD PTR [r11+312], rax
	mov rax, QWORD PTR [rsi+448]
	shr rax, 56
	mov rcx, QWORD PTR [rsi+456]
	shl rcx, 8
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+344], rax
	mov rax, QWORD PTR [rsi+456]
	shr rax, 44
	mov rcx, QWORD PTR [rsi+464]
	shl rcx, 20
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+376], rax
	mov rax, QWORD PTR [rsi+464]
	shr rax, 32
	mov rcx, QWORD PTR [rsi+472]
	shl rcx, 32
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+408], rax
	mov rax, QWORD PTR [rsi+472]
	shr rax, 20
	mov rcx, QWORD PTR [rsi+480]
	shl rcx, 44
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+440], rax
	mov rax, QWORD PTR [rsi+480]
	shr rax, 8
	and rax, r12
	mov QWORD PTR [r11+472], rax
	mov rax, QWORD PTR [rsi+480]
	shr rax, 60
	mov rcx, QWORD PTR [rsi+488]
	shl rcx, 4
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+504], rax
	mov rax, QWORD PTR [rsi+488]
	shr rax, 48
	mov rcx, QWORD PTR [rsi+496]
	shl rcx, 16
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+536], rax
	mov rax, QWORD PTR [rsi+496]
	shr rax, 36
	mov rcx, QWORD PTR [rsi+504]
	shl rcx, 28
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+568], rax
	mov rax, QWORD PTR [rsi+504]
	shr rax, 24
	and rax, r12
	mov QWORD PTR [r11+600], rax
	xor eax, eax
	mov QWORD PTR [r11+632], rax
	ret
	.cfi_endproc
	.p2align 6
