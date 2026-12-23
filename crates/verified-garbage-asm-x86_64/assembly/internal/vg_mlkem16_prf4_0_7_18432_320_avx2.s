// The functions of `src/internal/vg_mlkem16_prf4_0_7_18432_320_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_prf4_0_7_18432_320_avx2:
	mov r8, rbx
	add r8, 18432
	mov r9d, 0
	mov r10d, 1
20:
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11840], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11872], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11904], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11936], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11968], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12000], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12032], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12064], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12096], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12128], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12160], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12192], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12224], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12256], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12288], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12320], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12352], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12384], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12416], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12448], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12480], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12512], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12544], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12576], ymm0
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+10240], ymm0
	vmovdqu YMMWORD PTR [rbx+10272], ymm0
	vmovdqu YMMWORD PTR [rbx+10304], ymm0
	vmovdqu YMMWORD PTR [rbx+10336], ymm0
	vmovdqu YMMWORD PTR [rbx+10368], ymm0
	vmovdqu YMMWORD PTR [rbx+10400], ymm0
	vmovdqu YMMWORD PTR [rbx+10432], ymm0
	vmovdqu YMMWORD PTR [rbx+10464], ymm0
	vmovdqu YMMWORD PTR [rbx+10496], ymm0
	vmovdqu YMMWORD PTR [rbx+10528], ymm0
	vmovdqu YMMWORD PTR [rbx+10560], ymm0
	vmovdqu YMMWORD PTR [rbx+10592], ymm0
	vmovdqu YMMWORD PTR [rbx+10624], ymm0
	vmovdqu YMMWORD PTR [rbx+10656], ymm0
	vmovdqu YMMWORD PTR [rbx+10688], ymm0
	vmovdqu YMMWORD PTR [rbx+10720], ymm0
	vmovdqu YMMWORD PTR [rbx+10752], ymm0
	vmovdqu YMMWORD PTR [rbx+10784], ymm0
	vmovdqu YMMWORD PTR [rbx+10816], ymm0
	vmovdqu YMMWORD PTR [rbx+10848], ymm0
	vmovdqu YMMWORD PTR [rbx+10880], ymm0
	vmovdqu YMMWORD PTR [rbx+10912], ymm0
	vmovdqu YMMWORD PTR [rbx+10944], ymm0
	vmovdqu YMMWORD PTR [rbx+10976], ymm0
	vmovdqu YMMWORD PTR [rbx+11008], ymm0
	mov rax, QWORD PTR [rbx+1056]
	mov QWORD PTR [rbx+10240], rax
	mov QWORD PTR [rbx+10248], rax
	mov QWORD PTR [rbx+10256], rax
	mov QWORD PTR [rbx+10264], rax
	mov rax, QWORD PTR [rbx+1064]
	mov QWORD PTR [rbx+10272], rax
	mov QWORD PTR [rbx+10280], rax
	mov QWORD PTR [rbx+10288], rax
	mov QWORD PTR [rbx+10296], rax
	mov rax, QWORD PTR [rbx+1072]
	mov QWORD PTR [rbx+10304], rax
	mov QWORD PTR [rbx+10312], rax
	mov QWORD PTR [rbx+10320], rax
	mov QWORD PTR [rbx+10328], rax
	mov rax, QWORD PTR [rbx+1080]
	mov QWORD PTR [rbx+10336], rax
	mov QWORD PTR [rbx+10344], rax
	mov QWORD PTR [rbx+10352], rax
	mov QWORD PTR [rbx+10360], rax
	mov rax, r9
	mov BYTE PTR [rbx+10368], al
	add rax, 1
	mov BYTE PTR [rbx+10376], al
	add rax, 1
	mov BYTE PTR [rbx+10384], al
	add rax, 1
	mov BYTE PTR [rbx+10392], al
	add rax, 1
	mov eax, 31
	mov BYTE PTR [rbx+10369], al
	mov BYTE PTR [rbx+10377], al
	mov BYTE PTR [rbx+10385], al
	mov BYTE PTR [rbx+10393], al
	mov eax, 128
	mov BYTE PTR [rbx+10759], al
	mov BYTE PTR [rbx+10767], al
	mov BYTE PTR [rbx+10775], al
	mov BYTE PTR [rbx+10783], al
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 11040
	mov rdx, rbx
	add rdx, 11840
	mov rcx, rbx
	add rcx, 12608
	call {vg_keccak_f1600x4_avx2}
	mov rax, QWORD PTR [rbx+10240]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rbx+10272]
	mov QWORD PTR [r8+8], rax
	mov rax, QWORD PTR [rbx+10304]
	mov QWORD PTR [r8+16], rax
	mov rax, QWORD PTR [rbx+10336]
	mov QWORD PTR [r8+24], rax
	mov rax, QWORD PTR [rbx+10368]
	mov QWORD PTR [r8+32], rax
	mov rax, QWORD PTR [rbx+10400]
	mov QWORD PTR [r8+40], rax
	mov rax, QWORD PTR [rbx+10432]
	mov QWORD PTR [r8+48], rax
	mov rax, QWORD PTR [rbx+10464]
	mov QWORD PTR [r8+56], rax
	mov rax, QWORD PTR [rbx+10496]
	mov QWORD PTR [r8+64], rax
	mov rax, QWORD PTR [rbx+10528]
	mov QWORD PTR [r8+72], rax
	mov rax, QWORD PTR [rbx+10560]
	mov QWORD PTR [r8+80], rax
	mov rax, QWORD PTR [rbx+10592]
	mov QWORD PTR [r8+88], rax
	mov rax, QWORD PTR [rbx+10624]
	mov QWORD PTR [r8+96], rax
	mov rax, QWORD PTR [rbx+10656]
	mov QWORD PTR [r8+104], rax
	mov rax, QWORD PTR [rbx+10688]
	mov QWORD PTR [r8+112], rax
	mov rax, QWORD PTR [rbx+10720]
	mov QWORD PTR [r8+120], rax
	mov rax, QWORD PTR [rbx+10248]
	mov QWORD PTR [r8+128], rax
	mov rax, QWORD PTR [rbx+10280]
	mov QWORD PTR [r8+136], rax
	mov rax, QWORD PTR [rbx+10312]
	mov QWORD PTR [r8+144], rax
	mov rax, QWORD PTR [rbx+10344]
	mov QWORD PTR [r8+152], rax
	mov rax, QWORD PTR [rbx+10376]
	mov QWORD PTR [r8+160], rax
	mov rax, QWORD PTR [rbx+10408]
	mov QWORD PTR [r8+168], rax
	mov rax, QWORD PTR [rbx+10440]
	mov QWORD PTR [r8+176], rax
	mov rax, QWORD PTR [rbx+10472]
	mov QWORD PTR [r8+184], rax
	mov rax, QWORD PTR [rbx+10504]
	mov QWORD PTR [r8+192], rax
	mov rax, QWORD PTR [rbx+10536]
	mov QWORD PTR [r8+200], rax
	mov rax, QWORD PTR [rbx+10568]
	mov QWORD PTR [r8+208], rax
	mov rax, QWORD PTR [rbx+10600]
	mov QWORD PTR [r8+216], rax
	mov rax, QWORD PTR [rbx+10632]
	mov QWORD PTR [r8+224], rax
	mov rax, QWORD PTR [rbx+10664]
	mov QWORD PTR [r8+232], rax
	mov rax, QWORD PTR [rbx+10696]
	mov QWORD PTR [r8+240], rax
	mov rax, QWORD PTR [rbx+10728]
	mov QWORD PTR [r8+248], rax
	mov rax, QWORD PTR [rbx+10256]
	mov QWORD PTR [r8+256], rax
	mov rax, QWORD PTR [rbx+10288]
	mov QWORD PTR [r8+264], rax
	mov rax, QWORD PTR [rbx+10320]
	mov QWORD PTR [r8+272], rax
	mov rax, QWORD PTR [rbx+10352]
	mov QWORD PTR [r8+280], rax
	mov rax, QWORD PTR [rbx+10384]
	mov QWORD PTR [r8+288], rax
	mov rax, QWORD PTR [rbx+10416]
	mov QWORD PTR [r8+296], rax
	mov rax, QWORD PTR [rbx+10448]
	mov QWORD PTR [r8+304], rax
	mov rax, QWORD PTR [rbx+10480]
	mov QWORD PTR [r8+312], rax
	mov rax, QWORD PTR [rbx+10512]
	mov QWORD PTR [r8+320], rax
	mov rax, QWORD PTR [rbx+10544]
	mov QWORD PTR [r8+328], rax
	mov rax, QWORD PTR [rbx+10576]
	mov QWORD PTR [r8+336], rax
	mov rax, QWORD PTR [rbx+10608]
	mov QWORD PTR [r8+344], rax
	mov rax, QWORD PTR [rbx+10640]
	mov QWORD PTR [r8+352], rax
	mov rax, QWORD PTR [rbx+10672]
	mov QWORD PTR [r8+360], rax
	mov rax, QWORD PTR [rbx+10704]
	mov QWORD PTR [r8+368], rax
	mov rax, QWORD PTR [rbx+10736]
	mov QWORD PTR [r8+376], rax
	mov rax, QWORD PTR [rbx+10264]
	mov QWORD PTR [r8+384], rax
	mov rax, QWORD PTR [rbx+10296]
	mov QWORD PTR [r8+392], rax
	mov rax, QWORD PTR [rbx+10328]
	mov QWORD PTR [r8+400], rax
	mov rax, QWORD PTR [rbx+10360]
	mov QWORD PTR [r8+408], rax
	mov rax, QWORD PTR [rbx+10392]
	mov QWORD PTR [r8+416], rax
	mov rax, QWORD PTR [rbx+10424]
	mov QWORD PTR [r8+424], rax
	mov rax, QWORD PTR [rbx+10456]
	mov QWORD PTR [r8+432], rax
	mov rax, QWORD PTR [rbx+10488]
	mov QWORD PTR [r8+440], rax
	mov rax, QWORD PTR [rbx+10520]
	mov QWORD PTR [r8+448], rax
	mov rax, QWORD PTR [rbx+10552]
	mov QWORD PTR [r8+456], rax
	mov rax, QWORD PTR [rbx+10584]
	mov QWORD PTR [r8+464], rax
	mov rax, QWORD PTR [rbx+10616]
	mov QWORD PTR [r8+472], rax
	mov rax, QWORD PTR [rbx+10648]
	mov QWORD PTR [r8+480], rax
	mov rax, QWORD PTR [rbx+10680]
	mov QWORD PTR [r8+488], rax
	mov rax, QWORD PTR [rbx+10712]
	mov QWORD PTR [r8+496], rax
	mov rax, QWORD PTR [rbx+10744]
	mov QWORD PTR [r8+504], rax
	vzeroupper
	add r8, 512
	add r9, 4
	sub r10, 1
	jne 20b
	mov r8, rbx
	add r8, 18944
	mov r9d, 4
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11840], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11872], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11904], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11936], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11968], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12000], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12032], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12064], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12096], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12128], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12160], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12192], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12224], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12256], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12288], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12320], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12352], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12384], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12416], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12448], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12480], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12512], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12544], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12576], ymm0
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+10240], ymm0
	vmovdqu YMMWORD PTR [rbx+10272], ymm0
	vmovdqu YMMWORD PTR [rbx+10304], ymm0
	vmovdqu YMMWORD PTR [rbx+10336], ymm0
	vmovdqu YMMWORD PTR [rbx+10368], ymm0
	vmovdqu YMMWORD PTR [rbx+10400], ymm0
	vmovdqu YMMWORD PTR [rbx+10432], ymm0
	vmovdqu YMMWORD PTR [rbx+10464], ymm0
	vmovdqu YMMWORD PTR [rbx+10496], ymm0
	vmovdqu YMMWORD PTR [rbx+10528], ymm0
	vmovdqu YMMWORD PTR [rbx+10560], ymm0
	vmovdqu YMMWORD PTR [rbx+10592], ymm0
	vmovdqu YMMWORD PTR [rbx+10624], ymm0
	vmovdqu YMMWORD PTR [rbx+10656], ymm0
	vmovdqu YMMWORD PTR [rbx+10688], ymm0
	vmovdqu YMMWORD PTR [rbx+10720], ymm0
	vmovdqu YMMWORD PTR [rbx+10752], ymm0
	vmovdqu YMMWORD PTR [rbx+10784], ymm0
	vmovdqu YMMWORD PTR [rbx+10816], ymm0
	vmovdqu YMMWORD PTR [rbx+10848], ymm0
	vmovdqu YMMWORD PTR [rbx+10880], ymm0
	vmovdqu YMMWORD PTR [rbx+10912], ymm0
	vmovdqu YMMWORD PTR [rbx+10944], ymm0
	vmovdqu YMMWORD PTR [rbx+10976], ymm0
	vmovdqu YMMWORD PTR [rbx+11008], ymm0
	mov rax, QWORD PTR [rbx+1056]
	mov QWORD PTR [rbx+10240], rax
	mov QWORD PTR [rbx+10248], rax
	mov QWORD PTR [rbx+10256], rax
	mov QWORD PTR [rbx+10264], rax
	mov rax, QWORD PTR [rbx+1064]
	mov QWORD PTR [rbx+10272], rax
	mov QWORD PTR [rbx+10280], rax
	mov QWORD PTR [rbx+10288], rax
	mov QWORD PTR [rbx+10296], rax
	mov rax, QWORD PTR [rbx+1072]
	mov QWORD PTR [rbx+10304], rax
	mov QWORD PTR [rbx+10312], rax
	mov QWORD PTR [rbx+10320], rax
	mov QWORD PTR [rbx+10328], rax
	mov rax, QWORD PTR [rbx+1080]
	mov QWORD PTR [rbx+10336], rax
	mov QWORD PTR [rbx+10344], rax
	mov QWORD PTR [rbx+10352], rax
	mov QWORD PTR [rbx+10360], rax
	mov rax, r9
	mov BYTE PTR [rbx+10368], al
	add rax, 1
	mov BYTE PTR [rbx+10376], al
	add rax, 1
	mov BYTE PTR [rbx+10384], al
	add rax, 1
	mov BYTE PTR [rbx+10392], al
	add rax, 1
	mov eax, 31
	mov BYTE PTR [rbx+10369], al
	mov BYTE PTR [rbx+10377], al
	mov BYTE PTR [rbx+10385], al
	mov BYTE PTR [rbx+10393], al
	mov eax, 128
	mov BYTE PTR [rbx+10759], al
	mov BYTE PTR [rbx+10767], al
	mov BYTE PTR [rbx+10775], al
	mov BYTE PTR [rbx+10783], al
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 11040
	mov rdx, rbx
	add rdx, 11840
	mov rcx, rbx
	add rcx, 12608
	call {vg_keccak_f1600x4_avx2}
	mov rax, QWORD PTR [rbx+10240]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rbx+10272]
	mov QWORD PTR [r8+8], rax
	mov rax, QWORD PTR [rbx+10304]
	mov QWORD PTR [r8+16], rax
	mov rax, QWORD PTR [rbx+10336]
	mov QWORD PTR [r8+24], rax
	mov rax, QWORD PTR [rbx+10368]
	mov QWORD PTR [r8+32], rax
	mov rax, QWORD PTR [rbx+10400]
	mov QWORD PTR [r8+40], rax
	mov rax, QWORD PTR [rbx+10432]
	mov QWORD PTR [r8+48], rax
	mov rax, QWORD PTR [rbx+10464]
	mov QWORD PTR [r8+56], rax
	mov rax, QWORD PTR [rbx+10496]
	mov QWORD PTR [r8+64], rax
	mov rax, QWORD PTR [rbx+10528]
	mov QWORD PTR [r8+72], rax
	mov rax, QWORD PTR [rbx+10560]
	mov QWORD PTR [r8+80], rax
	mov rax, QWORD PTR [rbx+10592]
	mov QWORD PTR [r8+88], rax
	mov rax, QWORD PTR [rbx+10624]
	mov QWORD PTR [r8+96], rax
	mov rax, QWORD PTR [rbx+10656]
	mov QWORD PTR [r8+104], rax
	mov rax, QWORD PTR [rbx+10688]
	mov QWORD PTR [r8+112], rax
	mov rax, QWORD PTR [rbx+10720]
	mov QWORD PTR [r8+120], rax
	mov rax, QWORD PTR [rbx+10248]
	mov QWORD PTR [r8+128], rax
	mov rax, QWORD PTR [rbx+10280]
	mov QWORD PTR [r8+136], rax
	mov rax, QWORD PTR [rbx+10312]
	mov QWORD PTR [r8+144], rax
	mov rax, QWORD PTR [rbx+10344]
	mov QWORD PTR [r8+152], rax
	mov rax, QWORD PTR [rbx+10376]
	mov QWORD PTR [r8+160], rax
	mov rax, QWORD PTR [rbx+10408]
	mov QWORD PTR [r8+168], rax
	mov rax, QWORD PTR [rbx+10440]
	mov QWORD PTR [r8+176], rax
	mov rax, QWORD PTR [rbx+10472]
	mov QWORD PTR [r8+184], rax
	mov rax, QWORD PTR [rbx+10504]
	mov QWORD PTR [r8+192], rax
	mov rax, QWORD PTR [rbx+10536]
	mov QWORD PTR [r8+200], rax
	mov rax, QWORD PTR [rbx+10568]
	mov QWORD PTR [r8+208], rax
	mov rax, QWORD PTR [rbx+10600]
	mov QWORD PTR [r8+216], rax
	mov rax, QWORD PTR [rbx+10632]
	mov QWORD PTR [r8+224], rax
	mov rax, QWORD PTR [rbx+10664]
	mov QWORD PTR [r8+232], rax
	mov rax, QWORD PTR [rbx+10696]
	mov QWORD PTR [r8+240], rax
	mov rax, QWORD PTR [rbx+10728]
	mov QWORD PTR [r8+248], rax
	mov rax, QWORD PTR [rbx+10256]
	mov QWORD PTR [r8+256], rax
	mov rax, QWORD PTR [rbx+10288]
	mov QWORD PTR [r8+264], rax
	mov rax, QWORD PTR [rbx+10320]
	mov QWORD PTR [r8+272], rax
	mov rax, QWORD PTR [rbx+10352]
	mov QWORD PTR [r8+280], rax
	mov rax, QWORD PTR [rbx+10384]
	mov QWORD PTR [r8+288], rax
	mov rax, QWORD PTR [rbx+10416]
	mov QWORD PTR [r8+296], rax
	mov rax, QWORD PTR [rbx+10448]
	mov QWORD PTR [r8+304], rax
	mov rax, QWORD PTR [rbx+10480]
	mov QWORD PTR [r8+312], rax
	mov rax, QWORD PTR [rbx+10512]
	mov QWORD PTR [r8+320], rax
	mov rax, QWORD PTR [rbx+10544]
	mov QWORD PTR [r8+328], rax
	mov rax, QWORD PTR [rbx+10576]
	mov QWORD PTR [r8+336], rax
	mov rax, QWORD PTR [rbx+10608]
	mov QWORD PTR [r8+344], rax
	mov rax, QWORD PTR [rbx+10640]
	mov QWORD PTR [r8+352], rax
	mov rax, QWORD PTR [rbx+10672]
	mov QWORD PTR [r8+360], rax
	mov rax, QWORD PTR [rbx+10704]
	mov QWORD PTR [r8+368], rax
	mov rax, QWORD PTR [rbx+10736]
	mov QWORD PTR [r8+376], rax
	vzeroupper
	ret
	.p2align 6
