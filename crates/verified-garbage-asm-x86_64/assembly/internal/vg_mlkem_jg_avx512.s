// The functions of `src/internal/vg_mlkem_jg_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_jg_avx512:
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1600], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1632], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1664], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1696], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1728], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1760], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1792], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1824], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1856], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1888], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1920], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1952], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1984], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2016], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2048], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2080], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2112], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2144], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2176], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2208], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2304], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2336], ymm0
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	vmovdqu YMMWORD PTR [rdi+64], ymm0
	vmovdqu YMMWORD PTR [rdi+96], ymm0
	vmovdqu YMMWORD PTR [rdi+128], ymm0
	vmovdqu YMMWORD PTR [rdi+160], ymm0
	vmovdqu YMMWORD PTR [rdi+192], ymm0
	vmovdqu YMMWORD PTR [rdi+224], ymm0
	vmovdqu YMMWORD PTR [rdi+256], ymm0
	vmovdqu YMMWORD PTR [rdi+288], ymm0
	vmovdqu YMMWORD PTR [rdi+320], ymm0
	vmovdqu YMMWORD PTR [rdi+352], ymm0
	vmovdqu YMMWORD PTR [rdi+384], ymm0
	vmovdqu YMMWORD PTR [rdi+416], ymm0
	vmovdqu YMMWORD PTR [rdi+448], ymm0
	vmovdqu YMMWORD PTR [rdi+480], ymm0
	vmovdqu YMMWORD PTR [rdi+512], ymm0
	vmovdqu YMMWORD PTR [rdi+544], ymm0
	vmovdqu YMMWORD PTR [rdi+576], ymm0
	vmovdqu YMMWORD PTR [rdi+608], ymm0
	vmovdqu YMMWORD PTR [rdi+640], ymm0
	vmovdqu YMMWORD PTR [rdi+672], ymm0
	vmovdqu YMMWORD PTR [rdi+704], ymm0
	vmovdqu YMMWORD PTR [rdi+736], ymm0
	vmovdqu YMMWORD PTR [rdi+768], ymm0
	movabs rax, -9223372036854775802
	mov QWORD PTR [rdi+256], rax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+32], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+64], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+96], rax
	mov rax, QWORD PTR [rdx]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdx+8]
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rdx+16]
	mov QWORD PTR [rdi+192], rax
	mov rax, QWORD PTR [rdx+24]
	mov QWORD PTR [rdi+224], rax
	mov rax, QWORD PTR [rdx+32]
	mov QWORD PTR [rdi+8], rax
	mov rax, QWORD PTR [rdx+40]
	mov QWORD PTR [rdi+40], rax
	mov rax, QWORD PTR [rdx+48]
	mov QWORD PTR [rdi+72], rax
	mov rax, QWORD PTR [rdx+56]
	mov QWORD PTR [rdi+104], rax
	mov rax, QWORD PTR [rcx]
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rcx+8]
	mov QWORD PTR [rdi+168], rax
	mov rax, QWORD PTR [rcx+16]
	mov QWORD PTR [rdi+200], rax
	mov rax, QWORD PTR [rcx+24]
	mov QWORD PTR [rdi+232], rax
	mov rax, QWORD PTR [rcx+32]
	mov QWORD PTR [rdi+264], rax
	mov rax, QWORD PTR [rcx+40]
	mov QWORD PTR [rdi+296], rax
	mov rax, QWORD PTR [rcx+48]
	mov QWORD PTR [rdi+328], rax
	mov rax, QWORD PTR [rcx+56]
	mov QWORD PTR [rdi+360], rax
	mov rax, QWORD PTR [rcx+64]
	mov QWORD PTR [rdi+392], rax
	mov rax, QWORD PTR [rcx+72]
	mov QWORD PTR [rdi+424], rax
	mov rax, QWORD PTR [rcx+80]
	mov QWORD PTR [rdi+456], rax
	mov rax, QWORD PTR [rcx+88]
	mov QWORD PTR [rdi+488], rax
	mov rax, QWORD PTR [rcx+96]
	mov QWORD PTR [rdi+520], rax
	mov rdx, rdi
	add rdx, 1600
	mov rcx, rdi
	add rcx, 2368
	call {vg_keccak_f1600x4_avx512vl}
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [r8+8], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [r8+16], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [r8+24], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [r8+32], rax
	mov rax, QWORD PTR [rdi+160]
	mov QWORD PTR [r8+40], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [r8+48], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [r8+56], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r9], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [r9+8], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [r9+16], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [r9+24], rax
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [r9+32], rax
	mov rax, QWORD PTR [rdi+168]
	mov QWORD PTR [r9+40], rax
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [r9+48], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [r9+56], rax
	mov rax, QWORD PTR [rdi+264]
	mov QWORD PTR [r9+64], rax
	mov rax, QWORD PTR [rdi+296]
	mov QWORD PTR [r9+72], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [r9+80], rax
	mov rax, QWORD PTR [rdi+360]
	mov QWORD PTR [r9+88], rax
	mov rax, QWORD PTR [rdi+392]
	mov QWORD PTR [r9+96], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [r9+104], rax
	mov rax, QWORD PTR [rdi+456]
	mov QWORD PTR [r9+112], rax
	mov rax, QWORD PTR [rdi+488]
	mov QWORD PTR [r9+120], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [r9+128], rax
	mov rax, QWORD PTR [rdi+552]
	mov QWORD PTR [r9+136], rax
	mov rax, QWORD PTR [rdi+584]
	mov QWORD PTR [r9+144], rax
	mov rax, QWORD PTR [rdi+616]
	mov QWORD PTR [r9+152], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [r9+160], rax
	mov rax, QWORD PTR [rdi+680]
	mov QWORD PTR [r9+168], rax
	mov rax, QWORD PTR [rdi+712]
	mov QWORD PTR [r9+176], rax
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [r9+184], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [r9+192], rax
	vzeroupper
	ret
	.p2align 6
