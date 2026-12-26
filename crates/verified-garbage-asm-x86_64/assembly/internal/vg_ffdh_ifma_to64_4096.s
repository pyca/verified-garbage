// The functions of `src/internal/vg_ffdh_ifma_to64_4096.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_ifma_to64_4096:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	mov r11, QWORD PTR [rdi+232]
	add r11, 672
	mov r8, QWORD PTR [rdi+80]
	xor eax, eax
	mov rcx, QWORD PTR [r11]
	or rax, rcx
	mov rcx, QWORD PTR [r11+32]
	shl rcx, 52
	or rax, rcx
	mov QWORD PTR [r8], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+32]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+64]
	shl rcx, 40
	or rax, rcx
	mov QWORD PTR [r8+8], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+64]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+96]
	shl rcx, 28
	or rax, rcx
	mov QWORD PTR [r8+16], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+96]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+128]
	shl rcx, 16
	or rax, rcx
	mov QWORD PTR [r8+24], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+128]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+160]
	shl rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+192]
	shl rcx, 56
	or rax, rcx
	mov QWORD PTR [r8+32], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+192]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+224]
	shl rcx, 44
	or rax, rcx
	mov QWORD PTR [r8+40], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+224]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+256]
	shl rcx, 32
	or rax, rcx
	mov QWORD PTR [r8+48], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+256]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+288]
	shl rcx, 20
	or rax, rcx
	mov QWORD PTR [r8+56], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+288]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+320]
	shl rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+352]
	shl rcx, 60
	or rax, rcx
	mov QWORD PTR [r8+64], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+352]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+384]
	shl rcx, 48
	or rax, rcx
	mov QWORD PTR [r8+72], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+384]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+416]
	shl rcx, 36
	or rax, rcx
	mov QWORD PTR [r8+80], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+416]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+448]
	shl rcx, 24
	or rax, rcx
	mov QWORD PTR [r8+88], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+448]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+480]
	shl rcx, 12
	or rax, rcx
	mov QWORD PTR [r8+96], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+512]
	or rax, rcx
	mov rcx, QWORD PTR [r11+544]
	shl rcx, 52
	or rax, rcx
	mov QWORD PTR [r8+104], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+544]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+576]
	shl rcx, 40
	or rax, rcx
	mov QWORD PTR [r8+112], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+576]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+608]
	shl rcx, 28
	or rax, rcx
	mov QWORD PTR [r8+120], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+608]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+8]
	shl rcx, 16
	or rax, rcx
	mov QWORD PTR [r8+128], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+8]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+40]
	shl rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+72]
	shl rcx, 56
	or rax, rcx
	mov QWORD PTR [r8+136], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+72]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+104]
	shl rcx, 44
	or rax, rcx
	mov QWORD PTR [r8+144], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+104]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+136]
	shl rcx, 32
	or rax, rcx
	mov QWORD PTR [r8+152], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+136]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+168]
	shl rcx, 20
	or rax, rcx
	mov QWORD PTR [r8+160], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+168]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+200]
	shl rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+232]
	shl rcx, 60
	or rax, rcx
	mov QWORD PTR [r8+168], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+232]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+264]
	shl rcx, 48
	or rax, rcx
	mov QWORD PTR [r8+176], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+264]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+296]
	shl rcx, 36
	or rax, rcx
	mov QWORD PTR [r8+184], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+296]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+328]
	shl rcx, 24
	or rax, rcx
	mov QWORD PTR [r8+192], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+328]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+360]
	shl rcx, 12
	or rax, rcx
	mov QWORD PTR [r8+200], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+392]
	or rax, rcx
	mov rcx, QWORD PTR [r11+424]
	shl rcx, 52
	or rax, rcx
	mov QWORD PTR [r8+208], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+424]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+456]
	shl rcx, 40
	or rax, rcx
	mov QWORD PTR [r8+216], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+456]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+488]
	shl rcx, 28
	or rax, rcx
	mov QWORD PTR [r8+224], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+488]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+520]
	shl rcx, 16
	or rax, rcx
	mov QWORD PTR [r8+232], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+520]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+552]
	shl rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+584]
	shl rcx, 56
	or rax, rcx
	mov QWORD PTR [r8+240], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+584]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+616]
	shl rcx, 44
	or rax, rcx
	mov QWORD PTR [r8+248], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+616]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+16]
	shl rcx, 32
	or rax, rcx
	mov QWORD PTR [r8+256], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+16]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+48]
	shl rcx, 20
	or rax, rcx
	mov QWORD PTR [r8+264], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+48]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+80]
	shl rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+112]
	shl rcx, 60
	or rax, rcx
	mov QWORD PTR [r8+272], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+112]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+144]
	shl rcx, 48
	or rax, rcx
	mov QWORD PTR [r8+280], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+144]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+176]
	shl rcx, 36
	or rax, rcx
	mov QWORD PTR [r8+288], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+176]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+208]
	shl rcx, 24
	or rax, rcx
	mov QWORD PTR [r8+296], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+208]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+240]
	shl rcx, 12
	or rax, rcx
	mov QWORD PTR [r8+304], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+272]
	or rax, rcx
	mov rcx, QWORD PTR [r11+304]
	shl rcx, 52
	or rax, rcx
	mov QWORD PTR [r8+312], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+304]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+336]
	shl rcx, 40
	or rax, rcx
	mov QWORD PTR [r8+320], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+336]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+368]
	shl rcx, 28
	or rax, rcx
	mov QWORD PTR [r8+328], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+368]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+400]
	shl rcx, 16
	or rax, rcx
	mov QWORD PTR [r8+336], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+400]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+432]
	shl rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+464]
	shl rcx, 56
	or rax, rcx
	mov QWORD PTR [r8+344], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+464]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+496]
	shl rcx, 44
	or rax, rcx
	mov QWORD PTR [r8+352], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+496]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+528]
	shl rcx, 32
	or rax, rcx
	mov QWORD PTR [r8+360], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+528]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+560]
	shl rcx, 20
	or rax, rcx
	mov QWORD PTR [r8+368], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+560]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+592]
	shl rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+624]
	shl rcx, 60
	or rax, rcx
	mov QWORD PTR [r8+376], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+624]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+24]
	shl rcx, 48
	or rax, rcx
	mov QWORD PTR [r8+384], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+24]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+56]
	shl rcx, 36
	or rax, rcx
	mov QWORD PTR [r8+392], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+56]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+88]
	shl rcx, 24
	or rax, rcx
	mov QWORD PTR [r8+400], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+88]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+120]
	shl rcx, 12
	or rax, rcx
	mov QWORD PTR [r8+408], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+152]
	or rax, rcx
	mov rcx, QWORD PTR [r11+184]
	shl rcx, 52
	or rax, rcx
	mov QWORD PTR [r8+416], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+184]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+216]
	shl rcx, 40
	or rax, rcx
	mov QWORD PTR [r8+424], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+216]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+248]
	shl rcx, 28
	or rax, rcx
	mov QWORD PTR [r8+432], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+248]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+280]
	shl rcx, 16
	or rax, rcx
	mov QWORD PTR [r8+440], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+280]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+312]
	shl rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+344]
	shl rcx, 56
	or rax, rcx
	mov QWORD PTR [r8+448], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+344]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+376]
	shl rcx, 44
	or rax, rcx
	mov QWORD PTR [r8+456], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+376]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+408]
	shl rcx, 32
	or rax, rcx
	mov QWORD PTR [r8+464], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+408]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+440]
	shl rcx, 20
	or rax, rcx
	mov QWORD PTR [r8+472], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+440]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+472]
	shl rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+504]
	shl rcx, 60
	or rax, rcx
	mov QWORD PTR [r8+480], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+504]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+536]
	shl rcx, 48
	or rax, rcx
	mov QWORD PTR [r8+488], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+536]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+568]
	shl rcx, 36
	or rax, rcx
	mov QWORD PTR [r8+496], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+568]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+600]
	shl rcx, 24
	or rax, rcx
	mov QWORD PTR [r8+504], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+600]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+632]
	shl rcx, 12
	or rax, rcx
	mov QWORD PTR [r8+512], rax
	mov rbx, QWORD PTR [rdi+112]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	ret
	.cfi_endproc
	.p2align 6
