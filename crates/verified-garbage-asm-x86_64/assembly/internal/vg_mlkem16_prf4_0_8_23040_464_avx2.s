// The functions of `src/internal/vg_mlkem16_prf4_0_8_23040_464_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_prf4_0_8_23040_464_avx2:
	mov r8, rbx
	add r8, 23040
	mov r9d, 0
	mov r10d, 2
20:
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16448], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16480], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16512], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16544], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16576], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16608], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16640], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16672], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16704], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16736], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16768], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16800], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16832], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16864], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16896], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16928], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16960], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+16992], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+17024], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+17056], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+17088], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+17120], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+17152], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+17184], ymm0
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+14848], ymm0
	vmovdqu YMMWORD PTR [rbx+14880], ymm0
	vmovdqu YMMWORD PTR [rbx+14912], ymm0
	vmovdqu YMMWORD PTR [rbx+14944], ymm0
	vmovdqu YMMWORD PTR [rbx+14976], ymm0
	vmovdqu YMMWORD PTR [rbx+15008], ymm0
	vmovdqu YMMWORD PTR [rbx+15040], ymm0
	vmovdqu YMMWORD PTR [rbx+15072], ymm0
	vmovdqu YMMWORD PTR [rbx+15104], ymm0
	vmovdqu YMMWORD PTR [rbx+15136], ymm0
	vmovdqu YMMWORD PTR [rbx+15168], ymm0
	vmovdqu YMMWORD PTR [rbx+15200], ymm0
	vmovdqu YMMWORD PTR [rbx+15232], ymm0
	vmovdqu YMMWORD PTR [rbx+15264], ymm0
	vmovdqu YMMWORD PTR [rbx+15296], ymm0
	vmovdqu YMMWORD PTR [rbx+15328], ymm0
	vmovdqu YMMWORD PTR [rbx+15360], ymm0
	vmovdqu YMMWORD PTR [rbx+15392], ymm0
	vmovdqu YMMWORD PTR [rbx+15424], ymm0
	vmovdqu YMMWORD PTR [rbx+15456], ymm0
	vmovdqu YMMWORD PTR [rbx+15488], ymm0
	vmovdqu YMMWORD PTR [rbx+15520], ymm0
	vmovdqu YMMWORD PTR [rbx+15552], ymm0
	vmovdqu YMMWORD PTR [rbx+15584], ymm0
	vmovdqu YMMWORD PTR [rbx+15616], ymm0
	mov rax, QWORD PTR [rbx+1056]
	mov QWORD PTR [rbx+14848], rax
	mov QWORD PTR [rbx+14856], rax
	mov QWORD PTR [rbx+14864], rax
	mov QWORD PTR [rbx+14872], rax
	mov rax, QWORD PTR [rbx+1064]
	mov QWORD PTR [rbx+14880], rax
	mov QWORD PTR [rbx+14888], rax
	mov QWORD PTR [rbx+14896], rax
	mov QWORD PTR [rbx+14904], rax
	mov rax, QWORD PTR [rbx+1072]
	mov QWORD PTR [rbx+14912], rax
	mov QWORD PTR [rbx+14920], rax
	mov QWORD PTR [rbx+14928], rax
	mov QWORD PTR [rbx+14936], rax
	mov rax, QWORD PTR [rbx+1080]
	mov QWORD PTR [rbx+14944], rax
	mov QWORD PTR [rbx+14952], rax
	mov QWORD PTR [rbx+14960], rax
	mov QWORD PTR [rbx+14968], rax
	mov rax, r9
	mov BYTE PTR [rbx+14976], al
	add rax, 1
	mov BYTE PTR [rbx+14984], al
	add rax, 1
	mov BYTE PTR [rbx+14992], al
	add rax, 1
	mov BYTE PTR [rbx+15000], al
	add rax, 1
	mov eax, 31
	mov BYTE PTR [rbx+14977], al
	mov BYTE PTR [rbx+14985], al
	mov BYTE PTR [rbx+14993], al
	mov BYTE PTR [rbx+15001], al
	mov eax, 128
	mov BYTE PTR [rbx+15367], al
	mov BYTE PTR [rbx+15375], al
	mov BYTE PTR [rbx+15383], al
	mov BYTE PTR [rbx+15391], al
	mov rdi, rbx
	add rdi, 14848
	mov rsi, rbx
	add rsi, 15648
	mov rdx, rbx
	add rdx, 16448
	mov rcx, rbx
	add rcx, 17216
	call {vg_keccak_f1600x4_avx2}
	mov rax, QWORD PTR [rbx+14848]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rbx+14880]
	mov QWORD PTR [r8+8], rax
	mov rax, QWORD PTR [rbx+14912]
	mov QWORD PTR [r8+16], rax
	mov rax, QWORD PTR [rbx+14944]
	mov QWORD PTR [r8+24], rax
	mov rax, QWORD PTR [rbx+14976]
	mov QWORD PTR [r8+32], rax
	mov rax, QWORD PTR [rbx+15008]
	mov QWORD PTR [r8+40], rax
	mov rax, QWORD PTR [rbx+15040]
	mov QWORD PTR [r8+48], rax
	mov rax, QWORD PTR [rbx+15072]
	mov QWORD PTR [r8+56], rax
	mov rax, QWORD PTR [rbx+15104]
	mov QWORD PTR [r8+64], rax
	mov rax, QWORD PTR [rbx+15136]
	mov QWORD PTR [r8+72], rax
	mov rax, QWORD PTR [rbx+15168]
	mov QWORD PTR [r8+80], rax
	mov rax, QWORD PTR [rbx+15200]
	mov QWORD PTR [r8+88], rax
	mov rax, QWORD PTR [rbx+15232]
	mov QWORD PTR [r8+96], rax
	mov rax, QWORD PTR [rbx+15264]
	mov QWORD PTR [r8+104], rax
	mov rax, QWORD PTR [rbx+15296]
	mov QWORD PTR [r8+112], rax
	mov rax, QWORD PTR [rbx+15328]
	mov QWORD PTR [r8+120], rax
	mov rax, QWORD PTR [rbx+14856]
	mov QWORD PTR [r8+128], rax
	mov rax, QWORD PTR [rbx+14888]
	mov QWORD PTR [r8+136], rax
	mov rax, QWORD PTR [rbx+14920]
	mov QWORD PTR [r8+144], rax
	mov rax, QWORD PTR [rbx+14952]
	mov QWORD PTR [r8+152], rax
	mov rax, QWORD PTR [rbx+14984]
	mov QWORD PTR [r8+160], rax
	mov rax, QWORD PTR [rbx+15016]
	mov QWORD PTR [r8+168], rax
	mov rax, QWORD PTR [rbx+15048]
	mov QWORD PTR [r8+176], rax
	mov rax, QWORD PTR [rbx+15080]
	mov QWORD PTR [r8+184], rax
	mov rax, QWORD PTR [rbx+15112]
	mov QWORD PTR [r8+192], rax
	mov rax, QWORD PTR [rbx+15144]
	mov QWORD PTR [r8+200], rax
	mov rax, QWORD PTR [rbx+15176]
	mov QWORD PTR [r8+208], rax
	mov rax, QWORD PTR [rbx+15208]
	mov QWORD PTR [r8+216], rax
	mov rax, QWORD PTR [rbx+15240]
	mov QWORD PTR [r8+224], rax
	mov rax, QWORD PTR [rbx+15272]
	mov QWORD PTR [r8+232], rax
	mov rax, QWORD PTR [rbx+15304]
	mov QWORD PTR [r8+240], rax
	mov rax, QWORD PTR [rbx+15336]
	mov QWORD PTR [r8+248], rax
	mov rax, QWORD PTR [rbx+14864]
	mov QWORD PTR [r8+256], rax
	mov rax, QWORD PTR [rbx+14896]
	mov QWORD PTR [r8+264], rax
	mov rax, QWORD PTR [rbx+14928]
	mov QWORD PTR [r8+272], rax
	mov rax, QWORD PTR [rbx+14960]
	mov QWORD PTR [r8+280], rax
	mov rax, QWORD PTR [rbx+14992]
	mov QWORD PTR [r8+288], rax
	mov rax, QWORD PTR [rbx+15024]
	mov QWORD PTR [r8+296], rax
	mov rax, QWORD PTR [rbx+15056]
	mov QWORD PTR [r8+304], rax
	mov rax, QWORD PTR [rbx+15088]
	mov QWORD PTR [r8+312], rax
	mov rax, QWORD PTR [rbx+15120]
	mov QWORD PTR [r8+320], rax
	mov rax, QWORD PTR [rbx+15152]
	mov QWORD PTR [r8+328], rax
	mov rax, QWORD PTR [rbx+15184]
	mov QWORD PTR [r8+336], rax
	mov rax, QWORD PTR [rbx+15216]
	mov QWORD PTR [r8+344], rax
	mov rax, QWORD PTR [rbx+15248]
	mov QWORD PTR [r8+352], rax
	mov rax, QWORD PTR [rbx+15280]
	mov QWORD PTR [r8+360], rax
	mov rax, QWORD PTR [rbx+15312]
	mov QWORD PTR [r8+368], rax
	mov rax, QWORD PTR [rbx+15344]
	mov QWORD PTR [r8+376], rax
	mov rax, QWORD PTR [rbx+14872]
	mov QWORD PTR [r8+384], rax
	mov rax, QWORD PTR [rbx+14904]
	mov QWORD PTR [r8+392], rax
	mov rax, QWORD PTR [rbx+14936]
	mov QWORD PTR [r8+400], rax
	mov rax, QWORD PTR [rbx+14968]
	mov QWORD PTR [r8+408], rax
	mov rax, QWORD PTR [rbx+15000]
	mov QWORD PTR [r8+416], rax
	mov rax, QWORD PTR [rbx+15032]
	mov QWORD PTR [r8+424], rax
	mov rax, QWORD PTR [rbx+15064]
	mov QWORD PTR [r8+432], rax
	mov rax, QWORD PTR [rbx+15096]
	mov QWORD PTR [r8+440], rax
	mov rax, QWORD PTR [rbx+15128]
	mov QWORD PTR [r8+448], rax
	mov rax, QWORD PTR [rbx+15160]
	mov QWORD PTR [r8+456], rax
	mov rax, QWORD PTR [rbx+15192]
	mov QWORD PTR [r8+464], rax
	mov rax, QWORD PTR [rbx+15224]
	mov QWORD PTR [r8+472], rax
	mov rax, QWORD PTR [rbx+15256]
	mov QWORD PTR [r8+480], rax
	mov rax, QWORD PTR [rbx+15288]
	mov QWORD PTR [r8+488], rax
	mov rax, QWORD PTR [rbx+15320]
	mov QWORD PTR [r8+496], rax
	mov rax, QWORD PTR [rbx+15352]
	mov QWORD PTR [r8+504], rax
	vzeroupper
	add r8, 512
	add r9, 4
	sub r10, 1
	jne 20b
	ret
	.p2align 6
