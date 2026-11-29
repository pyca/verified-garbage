// The functions of `src/internal/vg_secp256k1_setup.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_setup:
	mov QWORD PTR [r8], rbx
	mov QWORD PTR [r8+8], rbp
	mov QWORD PTR [r8+16], r12
	mov QWORD PTR [r8+24], r13
	mov QWORD PTR [r8+32], r14
	mov QWORD PTR [r8+40], r15
	mov r14, rdi
	mov rdi, r8
	mov rax, QWORD PTR [rcx+24]
	bswap rax
	mov QWORD PTR [rdi+1056], rax
	mov rax, QWORD PTR [rcx+16]
	bswap rax
	mov QWORD PTR [rdi+1064], rax
	mov rax, QWORD PTR [rcx+8]
	bswap rax
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rcx]
	bswap rax
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rsi+24]
	bswap rax
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rsi+16]
	bswap rax
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rsi+8]
	bswap rax
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdx+24]
	bswap rax
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdx+16]
	bswap rax
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdx+8]
	bswap rax
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdx]
	bswap rax
	mov QWORD PTR [rdi+1144], rax
	movabs rax, -4294968273
	mov QWORD PTR [rdi+64], rax
	mov rax, -1
	mov QWORD PTR [rdi+72], rax
	mov rax, -1
	mov QWORD PTR [rdi+80], rax
	mov rax, -1
	mov QWORD PTR [rdi+88], rax
	movabs rax, -4624529908474429119
	mov QWORD PTR [rdi+96], rax
	movabs rax, -4994812053365940165
	mov QWORD PTR [rdi+104], rax
	mov rax, -2
	mov QWORD PTR [rdi+112], rax
	mov rax, -1
	mov QWORD PTR [rdi+120], rax
	mov rax, 0
	mov QWORD PTR [rdi+160], rax
	mov rax, 0
	mov QWORD PTR [rdi+168], rax
	mov rax, 0
	mov QWORD PTR [rdi+176], rax
	mov rax, 0
	mov QWORD PTR [rdi+184], rax
	mov rax, 1
	mov QWORD PTR [rdi+192], rax
	mov rax, 0
	mov QWORD PTR [rdi+200], rax
	mov rax, 0
	mov QWORD PTR [rdi+208], rax
	mov rax, 0
	mov QWORD PTR [rdi+216], rax
	movabs rax, 4294968273
	mov QWORD PTR [rdi+224], rax
	mov rax, 0
	mov QWORD PTR [rdi+232], rax
	mov rax, 0
	mov QWORD PTR [rdi+240], rax
	mov rax, 0
	mov QWORD PTR [rdi+248], rax
	mov rax, 0
	mov QWORD PTR [rdi+256], rax
	mov rax, 0
	mov QWORD PTR [rdi+264], rax
	mov rax, 0
	mov QWORD PTR [rdi+272], rax
	mov rax, 0
	mov QWORD PTR [rdi+280], rax
	movabs rax, 90194333733
	mov QWORD PTR [rdi+288], rax
	mov rax, 0
	mov QWORD PTR [rdi+296], rax
	mov rax, 0
	mov QWORD PTR [rdi+304], rax
	mov rax, 0
	mov QWORD PTR [rdi+312], rax
	movabs rax, -2939110741514510185
	mov QWORD PTR [rdi+320], rax
	movabs rax, 2530505477788034779
	mov QWORD PTR [rdi+328], rax
	movabs rax, -7521212862342294884
	mov QWORD PTR [rdi+336], rax
	movabs rax, -7385368734564049080
	mov QWORD PTR [rdi+344], rax
	movabs rax, -5665907856757773342
	mov QWORD PTR [rdi+352], rax
	movabs rax, -8215588965695240627
	mov QWORD PTR [rdi+360], rax
	movabs rax, 8121878653926228278
	mov QWORD PTR [rdi+368], rax
	movabs rax, -3512942812567600426
	mov QWORD PTR [rdi+376], rax
	movabs rax, -8544188223573208768
	mov QWORD PTR [rdi+384], rax
	movabs rax, 8364476168144746616
	mov QWORD PTR [rdi+392], rax
	movabs rax, -1830724362361305146
	mov QWORD PTR [rdi+400], rax
	movabs rax, -7104678183822779451
	mov QWORD PTR [rdi+408], rax
	movabs rax, 4624529908474429119
	mov QWORD PTR [rdi+416], rax
	movabs rax, 4994812053365940164
	mov QWORD PTR [rdi+424], rax
	mov rax, 1
	mov QWORD PTR [rdi+432], rax
	mov rax, 0
	mov QWORD PTR [rdi+440], rax
	movabs rax, -4294968275
	mov QWORD PTR [rdi+448], rax
	mov rax, -1
	mov QWORD PTR [rdi+456], rax
	mov rax, -1
	mov QWORD PTR [rdi+464], rax
	mov rax, -1
	mov QWORD PTR [rdi+472], rax
	movabs rax, -4624529908474429121
	mov QWORD PTR [rdi+480], rax
	movabs rax, -4994812053365940165
	mov QWORD PTR [rdi+488], rax
	mov rax, -2
	mov QWORD PTR [rdi+496], rax
	mov rax, -1
	mov QWORD PTR [rdi+504], rax
	mov rax, 0
	mov QWORD PTR [rdi+512], rax
	mov rax, 0
	mov QWORD PTR [rdi+520], rax
	mov rax, 0
	mov QWORD PTR [rdi+528], rax
	mov rax, 0
	mov QWORD PTR [rdi+536], rax
	movabs rax, 4294968273
	mov QWORD PTR [rdi+544], rax
	mov rax, 0
	mov QWORD PTR [rdi+552], rax
	mov rax, 0
	mov QWORD PTR [rdi+560], rax
	mov rax, 0
	mov QWORD PTR [rdi+568], rax
	mov rax, 0
	mov QWORD PTR [rdi+576], rax
	mov rax, 0
	mov QWORD PTR [rdi+584], rax
	mov rax, 0
	mov QWORD PTR [rdi+592], rax
	mov rax, 0
	mov QWORD PTR [rdi+600], rax
	mov rax, -1
	mov QWORD PTR [rdi+1472], rax
	mov rsi, r14
	ret
	.p2align 6
