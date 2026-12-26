// The functions of `src/internal/vg_mlkem16_prf4_0_8_16384_256_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_prf4_0_8_16384_256_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r8, rbx
	add r8, 16384
	mov r9d, 0
	mov r10d, 2
20:
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+8192], ymm0
	vmovdqu YMMWORD PTR [rbx+8224], ymm0
	vmovdqu YMMWORD PTR [rbx+8256], ymm0
	vmovdqu YMMWORD PTR [rbx+8288], ymm0
	vmovdqu YMMWORD PTR [rbx+8320], ymm0
	vmovdqu YMMWORD PTR [rbx+8352], ymm0
	vmovdqu YMMWORD PTR [rbx+8384], ymm0
	vmovdqu YMMWORD PTR [rbx+8416], ymm0
	vmovdqu YMMWORD PTR [rbx+8448], ymm0
	vmovdqu YMMWORD PTR [rbx+8480], ymm0
	vmovdqu YMMWORD PTR [rbx+8512], ymm0
	vmovdqu YMMWORD PTR [rbx+8544], ymm0
	vmovdqu YMMWORD PTR [rbx+8576], ymm0
	vmovdqu YMMWORD PTR [rbx+8608], ymm0
	vmovdqu YMMWORD PTR [rbx+8640], ymm0
	vmovdqu YMMWORD PTR [rbx+8672], ymm0
	vmovdqu YMMWORD PTR [rbx+8704], ymm0
	vmovdqu YMMWORD PTR [rbx+8736], ymm0
	vmovdqu YMMWORD PTR [rbx+8768], ymm0
	vmovdqu YMMWORD PTR [rbx+8800], ymm0
	vmovdqu YMMWORD PTR [rbx+8832], ymm0
	vmovdqu YMMWORD PTR [rbx+8864], ymm0
	vmovdqu YMMWORD PTR [rbx+8896], ymm0
	vmovdqu YMMWORD PTR [rbx+8928], ymm0
	vmovdqu YMMWORD PTR [rbx+8960], ymm0
	mov rax, QWORD PTR [rbx+1056]
	mov QWORD PTR [rbx+8192], rax
	mov QWORD PTR [rbx+8200], rax
	mov QWORD PTR [rbx+8208], rax
	mov QWORD PTR [rbx+8216], rax
	mov rax, QWORD PTR [rbx+1064]
	mov QWORD PTR [rbx+8224], rax
	mov QWORD PTR [rbx+8232], rax
	mov QWORD PTR [rbx+8240], rax
	mov QWORD PTR [rbx+8248], rax
	mov rax, QWORD PTR [rbx+1072]
	mov QWORD PTR [rbx+8256], rax
	mov QWORD PTR [rbx+8264], rax
	mov QWORD PTR [rbx+8272], rax
	mov QWORD PTR [rbx+8280], rax
	mov rax, QWORD PTR [rbx+1080]
	mov QWORD PTR [rbx+8288], rax
	mov QWORD PTR [rbx+8296], rax
	mov QWORD PTR [rbx+8304], rax
	mov QWORD PTR [rbx+8312], rax
	mov rax, r9
	mov BYTE PTR [rbx+8320], al
	add rax, 1
	mov BYTE PTR [rbx+8328], al
	add rax, 1
	mov BYTE PTR [rbx+8336], al
	add rax, 1
	mov BYTE PTR [rbx+8344], al
	add rax, 1
	mov eax, 31
	mov BYTE PTR [rbx+8321], al
	mov BYTE PTR [rbx+8329], al
	mov BYTE PTR [rbx+8337], al
	mov BYTE PTR [rbx+8345], al
	mov eax, 128
	mov BYTE PTR [rbx+8711], al
	mov BYTE PTR [rbx+8719], al
	mov BYTE PTR [rbx+8727], al
	mov BYTE PTR [rbx+8735], al
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 8992
	call {vg_keccak_f1600x4_avx2}
	mov rax, QWORD PTR [rbx+8192]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rbx+8224]
	mov QWORD PTR [r8+8], rax
	mov rax, QWORD PTR [rbx+8256]
	mov QWORD PTR [r8+16], rax
	mov rax, QWORD PTR [rbx+8288]
	mov QWORD PTR [r8+24], rax
	mov rax, QWORD PTR [rbx+8320]
	mov QWORD PTR [r8+32], rax
	mov rax, QWORD PTR [rbx+8352]
	mov QWORD PTR [r8+40], rax
	mov rax, QWORD PTR [rbx+8384]
	mov QWORD PTR [r8+48], rax
	mov rax, QWORD PTR [rbx+8416]
	mov QWORD PTR [r8+56], rax
	mov rax, QWORD PTR [rbx+8448]
	mov QWORD PTR [r8+64], rax
	mov rax, QWORD PTR [rbx+8480]
	mov QWORD PTR [r8+72], rax
	mov rax, QWORD PTR [rbx+8512]
	mov QWORD PTR [r8+80], rax
	mov rax, QWORD PTR [rbx+8544]
	mov QWORD PTR [r8+88], rax
	mov rax, QWORD PTR [rbx+8576]
	mov QWORD PTR [r8+96], rax
	mov rax, QWORD PTR [rbx+8608]
	mov QWORD PTR [r8+104], rax
	mov rax, QWORD PTR [rbx+8640]
	mov QWORD PTR [r8+112], rax
	mov rax, QWORD PTR [rbx+8672]
	mov QWORD PTR [r8+120], rax
	mov rax, QWORD PTR [rbx+8200]
	mov QWORD PTR [r8+128], rax
	mov rax, QWORD PTR [rbx+8232]
	mov QWORD PTR [r8+136], rax
	mov rax, QWORD PTR [rbx+8264]
	mov QWORD PTR [r8+144], rax
	mov rax, QWORD PTR [rbx+8296]
	mov QWORD PTR [r8+152], rax
	mov rax, QWORD PTR [rbx+8328]
	mov QWORD PTR [r8+160], rax
	mov rax, QWORD PTR [rbx+8360]
	mov QWORD PTR [r8+168], rax
	mov rax, QWORD PTR [rbx+8392]
	mov QWORD PTR [r8+176], rax
	mov rax, QWORD PTR [rbx+8424]
	mov QWORD PTR [r8+184], rax
	mov rax, QWORD PTR [rbx+8456]
	mov QWORD PTR [r8+192], rax
	mov rax, QWORD PTR [rbx+8488]
	mov QWORD PTR [r8+200], rax
	mov rax, QWORD PTR [rbx+8520]
	mov QWORD PTR [r8+208], rax
	mov rax, QWORD PTR [rbx+8552]
	mov QWORD PTR [r8+216], rax
	mov rax, QWORD PTR [rbx+8584]
	mov QWORD PTR [r8+224], rax
	mov rax, QWORD PTR [rbx+8616]
	mov QWORD PTR [r8+232], rax
	mov rax, QWORD PTR [rbx+8648]
	mov QWORD PTR [r8+240], rax
	mov rax, QWORD PTR [rbx+8680]
	mov QWORD PTR [r8+248], rax
	mov rax, QWORD PTR [rbx+8208]
	mov QWORD PTR [r8+256], rax
	mov rax, QWORD PTR [rbx+8240]
	mov QWORD PTR [r8+264], rax
	mov rax, QWORD PTR [rbx+8272]
	mov QWORD PTR [r8+272], rax
	mov rax, QWORD PTR [rbx+8304]
	mov QWORD PTR [r8+280], rax
	mov rax, QWORD PTR [rbx+8336]
	mov QWORD PTR [r8+288], rax
	mov rax, QWORD PTR [rbx+8368]
	mov QWORD PTR [r8+296], rax
	mov rax, QWORD PTR [rbx+8400]
	mov QWORD PTR [r8+304], rax
	mov rax, QWORD PTR [rbx+8432]
	mov QWORD PTR [r8+312], rax
	mov rax, QWORD PTR [rbx+8464]
	mov QWORD PTR [r8+320], rax
	mov rax, QWORD PTR [rbx+8496]
	mov QWORD PTR [r8+328], rax
	mov rax, QWORD PTR [rbx+8528]
	mov QWORD PTR [r8+336], rax
	mov rax, QWORD PTR [rbx+8560]
	mov QWORD PTR [r8+344], rax
	mov rax, QWORD PTR [rbx+8592]
	mov QWORD PTR [r8+352], rax
	mov rax, QWORD PTR [rbx+8624]
	mov QWORD PTR [r8+360], rax
	mov rax, QWORD PTR [rbx+8656]
	mov QWORD PTR [r8+368], rax
	mov rax, QWORD PTR [rbx+8688]
	mov QWORD PTR [r8+376], rax
	mov rax, QWORD PTR [rbx+8216]
	mov QWORD PTR [r8+384], rax
	mov rax, QWORD PTR [rbx+8248]
	mov QWORD PTR [r8+392], rax
	mov rax, QWORD PTR [rbx+8280]
	mov QWORD PTR [r8+400], rax
	mov rax, QWORD PTR [rbx+8312]
	mov QWORD PTR [r8+408], rax
	mov rax, QWORD PTR [rbx+8344]
	mov QWORD PTR [r8+416], rax
	mov rax, QWORD PTR [rbx+8376]
	mov QWORD PTR [r8+424], rax
	mov rax, QWORD PTR [rbx+8408]
	mov QWORD PTR [r8+432], rax
	mov rax, QWORD PTR [rbx+8440]
	mov QWORD PTR [r8+440], rax
	mov rax, QWORD PTR [rbx+8472]
	mov QWORD PTR [r8+448], rax
	mov rax, QWORD PTR [rbx+8504]
	mov QWORD PTR [r8+456], rax
	mov rax, QWORD PTR [rbx+8536]
	mov QWORD PTR [r8+464], rax
	mov rax, QWORD PTR [rbx+8568]
	mov QWORD PTR [r8+472], rax
	mov rax, QWORD PTR [rbx+8600]
	mov QWORD PTR [r8+480], rax
	mov rax, QWORD PTR [rbx+8632]
	mov QWORD PTR [r8+488], rax
	mov rax, QWORD PTR [rbx+8664]
	mov QWORD PTR [r8+496], rax
	mov rax, QWORD PTR [rbx+8696]
	mov QWORD PTR [r8+504], rax
	vzeroupper
	add r8, 512
	add r9, 4
	sub r10, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
