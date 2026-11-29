// The functions of `src/internal/vg_brainpoolp224r1_setup.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_setup:
	mov QWORD PTR [r8], rbx
	mov QWORD PTR [r8+8], rbp
	mov QWORD PTR [r8+16], r12
	mov QWORD PTR [r8+24], r13
	mov QWORD PTR [r8+32], r14
	mov QWORD PTR [r8+40], r15
	mov r14, rdi
	mov rdi, r8
	mov rax, QWORD PTR [rcx+20]
	bswap rax
	mov QWORD PTR [rdi+1056], rax
	mov rax, QWORD PTR [rcx+12]
	bswap rax
	mov QWORD PTR [rdi+1064], rax
	mov rax, QWORD PTR [rcx+4]
	bswap rax
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rcx]
	bswap rax
	shr rax, 32
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rsi+20]
	bswap rax
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rsi+12]
	bswap rax
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rsi+4]
	bswap rax
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	shr rax, 32
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdx+20]
	bswap rax
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdx+12]
	bswap rax
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdx+4]
	bswap rax
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdx]
	bswap rax
	shr rax, 32
	mov QWORD PTR [rdi+1144], rax
	movabs rax, -7504534141572431617
	mov QWORD PTR [rdi+64], rax
	movabs rax, 8489803750353864535
	mov QWORD PTR [rdi+72], rax
	movabs rax, 2757160123298754597
	mov QWORD PTR [rdi+80], rax
	mov eax, -675203926
	mov QWORD PTR [rdi+88], rax
	movabs rax, 7916972606008824735
	mov QWORD PTR [rdi+96], rax
	movabs rax, 8489561931354913867
	mov QWORD PTR [rdi+104], rax
	movabs rax, 2757160123298754597
	mov QWORD PTR [rdi+112], rax
	mov eax, -675203926
	mov QWORD PTR [rdi+120], rax
	xor eax, eax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov eax, 1
	mov QWORD PTR [rdi+192], rax
	xor eax, eax
	mov QWORD PTR [rdi+200], rax
	mov QWORD PTR [rdi+208], rax
	mov QWORD PTR [rdi+216], rax
	movabs rax, -2989694856949570825
	mov QWORD PTR [rdi+224], rax
	movabs rax, -6275692897237007479
	mov QWORD PTR [rdi+232], rax
	movabs rax, 2035541563791600885
	mov QWORD PTR [rdi+240], rax
	mov eax, 2033583633
	mov QWORD PTR [rdi+248], rax
	movabs rax, 2613557089281256062
	mov QWORD PTR [rdi+256], rax
	movabs rax, 1405704662988057461
	mov QWORD PTR [rdi+264], rax
	movabs rax, 4957187995761890151
	mov QWORD PTR [rdi+272], rax
	mov eax, 1254859038
	mov QWORD PTR [rdi+280], rax
	movabs rax, 7219936963598978705
	mov QWORD PTR [rdi+288], rax
	movabs rax, 8410524929783270458
	mov QWORD PTR [rdi+296], rax
	movabs rax, -5192076780677023820
	mov QWORD PTR [rdi+304], rax
	mov eax, 435007272
	mov QWORD PTR [rdi+312], rax
	movabs rax, 8760603473010138395
	mov QWORD PTR [rdi+320], rax
	movabs rax, 5566485465451361345
	mov QWORD PTR [rdi+328], rax
	movabs rax, 6763389947442193231
	mov QWORD PTR [rdi+336], rax
	mov eax, 34720472
	mov QWORD PTR [rdi+344], rax
	movabs rax, -4258315623251743151
	mov QWORD PTR [rdi+352], rax
	movabs rax, -8125008479719804063
	mov QWORD PTR [rdi+360], rax
	movabs rax, -3834819562465322502
	mov QWORD PTR [rdi+368], rax
	mov eax, 677080675
	mov QWORD PTR [rdi+376], rax
	movabs rax, -876383309857789111
	mov QWORD PTR [rdi+384], rax
	movabs rax, -1084230581975684319
	mov QWORD PTR [rdi+392], rax
	movabs rax, -5451586287967178271
	mov QWORD PTR [rdi+400], rax
	mov eax, 1379204631
	mov QWORD PTR [rdi+408], rax
	movabs rax, -5508858154419058025
	mov QWORD PTR [rdi+416], rax
	movabs rax, -2672832858503367109
	mov QWORD PTR [rdi+424], rax
	movabs rax, 2035541563791667690
	mov QWORD PTR [rdi+432], rax
	mov eax, 2033583633
	mov QWORD PTR [rdi+440], rax
	movabs rax, -7504534141572431619
	mov QWORD PTR [rdi+448], rax
	movabs rax, 8489803750353864535
	mov QWORD PTR [rdi+456], rax
	movabs rax, 2757160123298754597
	mov QWORD PTR [rdi+464], rax
	mov eax, -675203926
	mov QWORD PTR [rdi+472], rax
	movabs rax, 7916972606008824733
	mov QWORD PTR [rdi+480], rax
	movabs rax, 8489561931354913867
	mov QWORD PTR [rdi+488], rax
	movabs rax, 2757160123298754597
	mov QWORD PTR [rdi+496], rax
	mov eax, -675203926
	mov QWORD PTR [rdi+504], rax
	xor eax, eax
	mov QWORD PTR [rdi+512], rax
	mov QWORD PTR [rdi+520], rax
	mov QWORD PTR [rdi+528], rax
	mov QWORD PTR [rdi+536], rax
	movabs rax, -2989694856949570825
	mov QWORD PTR [rdi+544], rax
	movabs rax, -6275692897237007479
	mov QWORD PTR [rdi+552], rax
	movabs rax, 2035541563791600885
	mov QWORD PTR [rdi+560], rax
	mov eax, 2033583633
	mov QWORD PTR [rdi+568], rax
	xor eax, eax
	mov QWORD PTR [rdi+576], rax
	mov QWORD PTR [rdi+584], rax
	mov QWORD PTR [rdi+592], rax
	mov QWORD PTR [rdi+600], rax
	mov rax, -1
	mov QWORD PTR [rdi+1472], rax
	mov rsi, r14
	ret
	.p2align 6
