// The functions of `src/internal/vg_mlkem16_prf4_2_4_15616_224_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_prf4_2_4_15616_224_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r8, rbx
	add r8, 15616
	mov r9d, 2
	mov r10d, 1
20:
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+7168], ymm0
	vmovdqu YMMWORD PTR [rbx+7200], ymm0
	vmovdqu YMMWORD PTR [rbx+7232], ymm0
	vmovdqu YMMWORD PTR [rbx+7264], ymm0
	vmovdqu YMMWORD PTR [rbx+7296], ymm0
	vmovdqu YMMWORD PTR [rbx+7328], ymm0
	vmovdqu YMMWORD PTR [rbx+7360], ymm0
	vmovdqu YMMWORD PTR [rbx+7392], ymm0
	vmovdqu YMMWORD PTR [rbx+7424], ymm0
	vmovdqu YMMWORD PTR [rbx+7456], ymm0
	vmovdqu YMMWORD PTR [rbx+7488], ymm0
	vmovdqu YMMWORD PTR [rbx+7520], ymm0
	vmovdqu YMMWORD PTR [rbx+7552], ymm0
	vmovdqu YMMWORD PTR [rbx+7584], ymm0
	vmovdqu YMMWORD PTR [rbx+7616], ymm0
	vmovdqu YMMWORD PTR [rbx+7648], ymm0
	vmovdqu YMMWORD PTR [rbx+7680], ymm0
	vmovdqu YMMWORD PTR [rbx+7712], ymm0
	vmovdqu YMMWORD PTR [rbx+7744], ymm0
	vmovdqu YMMWORD PTR [rbx+7776], ymm0
	vmovdqu YMMWORD PTR [rbx+7808], ymm0
	vmovdqu YMMWORD PTR [rbx+7840], ymm0
	vmovdqu YMMWORD PTR [rbx+7872], ymm0
	vmovdqu YMMWORD PTR [rbx+7904], ymm0
	vmovdqu YMMWORD PTR [rbx+7936], ymm0
	mov rax, QWORD PTR [rbx+1056]
	mov QWORD PTR [rbx+7168], rax
	mov QWORD PTR [rbx+7176], rax
	mov QWORD PTR [rbx+7184], rax
	mov QWORD PTR [rbx+7192], rax
	mov rax, QWORD PTR [rbx+1064]
	mov QWORD PTR [rbx+7200], rax
	mov QWORD PTR [rbx+7208], rax
	mov QWORD PTR [rbx+7216], rax
	mov QWORD PTR [rbx+7224], rax
	mov rax, QWORD PTR [rbx+1072]
	mov QWORD PTR [rbx+7232], rax
	mov QWORD PTR [rbx+7240], rax
	mov QWORD PTR [rbx+7248], rax
	mov QWORD PTR [rbx+7256], rax
	mov rax, QWORD PTR [rbx+1080]
	mov QWORD PTR [rbx+7264], rax
	mov QWORD PTR [rbx+7272], rax
	mov QWORD PTR [rbx+7280], rax
	mov QWORD PTR [rbx+7288], rax
	mov rax, r9
	mov BYTE PTR [rbx+7296], al
	add rax, 1
	mov BYTE PTR [rbx+7304], al
	add rax, 1
	mov BYTE PTR [rbx+7312], al
	add rax, 1
	mov BYTE PTR [rbx+7320], al
	add rax, 1
	mov eax, 31
	mov BYTE PTR [rbx+7297], al
	mov BYTE PTR [rbx+7305], al
	mov BYTE PTR [rbx+7313], al
	mov BYTE PTR [rbx+7321], al
	mov eax, 128
	mov BYTE PTR [rbx+7687], al
	mov BYTE PTR [rbx+7695], al
	mov BYTE PTR [rbx+7703], al
	mov BYTE PTR [rbx+7711], al
	mov rdi, rbx
	add rdi, 7168
	mov rsi, rbx
	add rsi, 7968
	call {vg_keccak_f1600x4_avx2}
	mov rax, QWORD PTR [rbx+7168]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rbx+7200]
	mov QWORD PTR [r8+8], rax
	mov rax, QWORD PTR [rbx+7232]
	mov QWORD PTR [r8+16], rax
	mov rax, QWORD PTR [rbx+7264]
	mov QWORD PTR [r8+24], rax
	mov rax, QWORD PTR [rbx+7296]
	mov QWORD PTR [r8+32], rax
	mov rax, QWORD PTR [rbx+7328]
	mov QWORD PTR [r8+40], rax
	mov rax, QWORD PTR [rbx+7360]
	mov QWORD PTR [r8+48], rax
	mov rax, QWORD PTR [rbx+7392]
	mov QWORD PTR [r8+56], rax
	mov rax, QWORD PTR [rbx+7424]
	mov QWORD PTR [r8+64], rax
	mov rax, QWORD PTR [rbx+7456]
	mov QWORD PTR [r8+72], rax
	mov rax, QWORD PTR [rbx+7488]
	mov QWORD PTR [r8+80], rax
	mov rax, QWORD PTR [rbx+7520]
	mov QWORD PTR [r8+88], rax
	mov rax, QWORD PTR [rbx+7552]
	mov QWORD PTR [r8+96], rax
	mov rax, QWORD PTR [rbx+7584]
	mov QWORD PTR [r8+104], rax
	mov rax, QWORD PTR [rbx+7616]
	mov QWORD PTR [r8+112], rax
	mov rax, QWORD PTR [rbx+7648]
	mov QWORD PTR [r8+120], rax
	mov rax, QWORD PTR [rbx+7176]
	mov QWORD PTR [r8+128], rax
	mov rax, QWORD PTR [rbx+7208]
	mov QWORD PTR [r8+136], rax
	mov rax, QWORD PTR [rbx+7240]
	mov QWORD PTR [r8+144], rax
	mov rax, QWORD PTR [rbx+7272]
	mov QWORD PTR [r8+152], rax
	mov rax, QWORD PTR [rbx+7304]
	mov QWORD PTR [r8+160], rax
	mov rax, QWORD PTR [rbx+7336]
	mov QWORD PTR [r8+168], rax
	mov rax, QWORD PTR [rbx+7368]
	mov QWORD PTR [r8+176], rax
	mov rax, QWORD PTR [rbx+7400]
	mov QWORD PTR [r8+184], rax
	mov rax, QWORD PTR [rbx+7432]
	mov QWORD PTR [r8+192], rax
	mov rax, QWORD PTR [rbx+7464]
	mov QWORD PTR [r8+200], rax
	mov rax, QWORD PTR [rbx+7496]
	mov QWORD PTR [r8+208], rax
	mov rax, QWORD PTR [rbx+7528]
	mov QWORD PTR [r8+216], rax
	mov rax, QWORD PTR [rbx+7560]
	mov QWORD PTR [r8+224], rax
	mov rax, QWORD PTR [rbx+7592]
	mov QWORD PTR [r8+232], rax
	mov rax, QWORD PTR [rbx+7624]
	mov QWORD PTR [r8+240], rax
	mov rax, QWORD PTR [rbx+7656]
	mov QWORD PTR [r8+248], rax
	mov rax, QWORD PTR [rbx+7184]
	mov QWORD PTR [r8+256], rax
	mov rax, QWORD PTR [rbx+7216]
	mov QWORD PTR [r8+264], rax
	mov rax, QWORD PTR [rbx+7248]
	mov QWORD PTR [r8+272], rax
	mov rax, QWORD PTR [rbx+7280]
	mov QWORD PTR [r8+280], rax
	mov rax, QWORD PTR [rbx+7312]
	mov QWORD PTR [r8+288], rax
	mov rax, QWORD PTR [rbx+7344]
	mov QWORD PTR [r8+296], rax
	mov rax, QWORD PTR [rbx+7376]
	mov QWORD PTR [r8+304], rax
	mov rax, QWORD PTR [rbx+7408]
	mov QWORD PTR [r8+312], rax
	mov rax, QWORD PTR [rbx+7440]
	mov QWORD PTR [r8+320], rax
	mov rax, QWORD PTR [rbx+7472]
	mov QWORD PTR [r8+328], rax
	mov rax, QWORD PTR [rbx+7504]
	mov QWORD PTR [r8+336], rax
	mov rax, QWORD PTR [rbx+7536]
	mov QWORD PTR [r8+344], rax
	mov rax, QWORD PTR [rbx+7568]
	mov QWORD PTR [r8+352], rax
	mov rax, QWORD PTR [rbx+7600]
	mov QWORD PTR [r8+360], rax
	mov rax, QWORD PTR [rbx+7632]
	mov QWORD PTR [r8+368], rax
	mov rax, QWORD PTR [rbx+7664]
	mov QWORD PTR [r8+376], rax
	mov rax, QWORD PTR [rbx+7192]
	mov QWORD PTR [r8+384], rax
	mov rax, QWORD PTR [rbx+7224]
	mov QWORD PTR [r8+392], rax
	mov rax, QWORD PTR [rbx+7256]
	mov QWORD PTR [r8+400], rax
	mov rax, QWORD PTR [rbx+7288]
	mov QWORD PTR [r8+408], rax
	mov rax, QWORD PTR [rbx+7320]
	mov QWORD PTR [r8+416], rax
	mov rax, QWORD PTR [rbx+7352]
	mov QWORD PTR [r8+424], rax
	mov rax, QWORD PTR [rbx+7384]
	mov QWORD PTR [r8+432], rax
	mov rax, QWORD PTR [rbx+7416]
	mov QWORD PTR [r8+440], rax
	mov rax, QWORD PTR [rbx+7448]
	mov QWORD PTR [r8+448], rax
	mov rax, QWORD PTR [rbx+7480]
	mov QWORD PTR [r8+456], rax
	mov rax, QWORD PTR [rbx+7512]
	mov QWORD PTR [r8+464], rax
	mov rax, QWORD PTR [rbx+7544]
	mov QWORD PTR [r8+472], rax
	mov rax, QWORD PTR [rbx+7576]
	mov QWORD PTR [r8+480], rax
	mov rax, QWORD PTR [rbx+7608]
	mov QWORD PTR [r8+488], rax
	mov rax, QWORD PTR [rbx+7640]
	mov QWORD PTR [r8+496], rax
	mov rax, QWORD PTR [rbx+7672]
	mov QWORD PTR [r8+504], rax
	vzeroupper
	add r8, 512
	add r9, 4
	sub r10, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
