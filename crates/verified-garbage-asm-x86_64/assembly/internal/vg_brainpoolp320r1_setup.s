// The functions of `src/internal/vg_brainpoolp320r1_setup.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_setup:
	mov QWORD PTR [r8], rbx
	mov QWORD PTR [r8+8], rbp
	mov QWORD PTR [r8+16], r12
	mov QWORD PTR [r8+24], r13
	mov QWORD PTR [r8+32], r14
	mov QWORD PTR [r8+40], r15
	mov r14, rdi
	mov rdi, r8
	mov rax, QWORD PTR [rcx+32]
	bswap rax
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rcx+24]
	bswap rax
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rcx+16]
	bswap rax
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rcx+8]
	bswap rax
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rcx]
	bswap rax
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rsi+32]
	bswap rax
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rsi+24]
	bswap rax
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rsi+16]
	bswap rax
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rsi+8]
	bswap rax
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdx+32]
	bswap rax
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdx+24]
	bswap rax
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdx+16]
	bswap rax
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdx+8]
	bswap rax
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdx]
	bswap rax
	mov QWORD PTR [rdi+1416], rax
	movabs rax, -228537125615489497
	mov QWORD PTR [rdi+64], rax
	movabs rax, 5733849700882443304
	mov QWORD PTR [rdi+72], rax
	movabs rax, -463923920581161489
	mov QWORD PTR [rdi+80], rax
	movabs rax, -2216764567927529371
	mov QWORD PTR [rdi+88], rax
	movabs rax, -3216054880213119049
	mov QWORD PTR [rdi+96], rax
	movabs rax, -8750118750519979247
	mov QWORD PTR [rdi+104], rax
	movabs rax, 3262909366265075945
	mov QWORD PTR [rdi+112], rax
	movabs rax, -463923925956488541
	mov QWORD PTR [rdi+120], rax
	movabs rax, -2216764567927529371
	mov QWORD PTR [rdi+128], rax
	movabs rax, -3216054880213119049
	mov QWORD PTR [rdi+136], rax
	mov rax, 0
	mov QWORD PTR [rdi+184], rax
	mov rax, 0
	mov QWORD PTR [rdi+192], rax
	mov rax, 0
	mov QWORD PTR [rdi+200], rax
	mov rax, 0
	mov QWORD PTR [rdi+208], rax
	mov rax, 0
	mov QWORD PTR [rdi+216], rax
	mov rax, 1
	mov QWORD PTR [rdi+224], rax
	mov rax, 0
	mov QWORD PTR [rdi+232], rax
	mov rax, 0
	mov QWORD PTR [rdi+240], rax
	mov rax, 0
	mov QWORD PTR [rdi+248], rax
	mov rax, 0
	mov QWORD PTR [rdi+256], rax
	movabs rax, 228537125615489497
	mov QWORD PTR [rdi+264], rax
	movabs rax, -5733849700882443305
	mov QWORD PTR [rdi+272], rax
	movabs rax, 463923920581161488
	mov QWORD PTR [rdi+280], rax
	movabs rax, 2216764567927529370
	mov QWORD PTR [rdi+288], rax
	movabs rax, 3216054880213119048
	mov QWORD PTR [rdi+296], rax
	movabs rax, 2356493640398878114
	mov QWORD PTR [rdi+304], rax
	movabs rax, 284969695562620806
	mov QWORD PTR [rdi+312], rax
	movabs rax, -6829247170020331501
	mov QWORD PTR [rdi+320], rax
	movabs rax, 4194426753620063967
	mov QWORD PTR [rdi+328], rax
	movabs rax, 5078856112967687526
	mov QWORD PTR [rdi+336], rax
	movabs rax, 7053452331654788352
	mov QWORD PTR [rdi+344], rax
	movabs rax, -6986561034376603457
	mov QWORD PTR [rdi+352], rax
	movabs rax, 6189360142709985548
	mov QWORD PTR [rdi+360], rax
	movabs rax, -1011369721526533541
	mov QWORD PTR [rdi+368], rax
	movabs rax, 1362199378405645001
	mov QWORD PTR [rdi+376], rax
	movabs rax, -4786659617243657543
	mov QWORD PTR [rdi+384], rax
	movabs rax, -1265231511225044741
	mov QWORD PTR [rdi+392], rax
	movabs rax, 8082549764844786590
	mov QWORD PTR [rdi+400], rax
	movabs rax, 6219451310284087795
	mov QWORD PTR [rdi+408], rax
	movabs rax, 4931152090802418916
	mov QWORD PTR [rdi+416], rax
	movabs rax, 6053180428327346508
	mov QWORD PTR [rdi+424], rax
	movabs rax, -4143445765385166215
	mov QWORD PTR [rdi+432], rax
	movabs rax, 6058259963329842167
	mov QWORD PTR [rdi+440], rax
	movabs rax, -330422891442749831
	mov QWORD PTR [rdi+448], rax
	movabs rax, 8546305432622508938
	mov QWORD PTR [rdi+456], rax
	movabs rax, 7466169795626656973
	mov QWORD PTR [rdi+464], rax
	movabs rax, -7943505198014437371
	mov QWORD PTR [rdi+472], rax
	movabs rax, -8740588864839171063
	mov QWORD PTR [rdi+480], rax
	movabs rax, -2085952622352428802
	mov QWORD PTR [rdi+488], rax
	movabs rax, 3597399491969331535
	mov QWORD PTR [rdi+496], rax
	movabs rax, 8750118750519979247
	mov QWORD PTR [rdi+504], rax
	movabs rax, -3262909366265075946
	mov QWORD PTR [rdi+512], rax
	movabs rax, 463923925956488540
	mov QWORD PTR [rdi+520], rax
	movabs rax, 2216764567927529370
	mov QWORD PTR [rdi+528], rax
	movabs rax, 3216054880213119048
	mov QWORD PTR [rdi+536], rax
	movabs rax, -228537125615489499
	mov QWORD PTR [rdi+544], rax
	movabs rax, 5733849700882443304
	mov QWORD PTR [rdi+552], rax
	movabs rax, -463923920581161489
	mov QWORD PTR [rdi+560], rax
	movabs rax, -2216764567927529371
	mov QWORD PTR [rdi+568], rax
	movabs rax, -3216054880213119049
	mov QWORD PTR [rdi+576], rax
	movabs rax, -8750118750519979249
	mov QWORD PTR [rdi+584], rax
	movabs rax, 3262909366265075945
	mov QWORD PTR [rdi+592], rax
	movabs rax, -463923925956488541
	mov QWORD PTR [rdi+600], rax
	movabs rax, -2216764567927529371
	mov QWORD PTR [rdi+608], rax
	movabs rax, -3216054880213119049
	mov QWORD PTR [rdi+616], rax
	mov rax, 0
	mov QWORD PTR [rdi+624], rax
	mov rax, 0
	mov QWORD PTR [rdi+632], rax
	mov rax, 0
	mov QWORD PTR [rdi+640], rax
	mov rax, 0
	mov QWORD PTR [rdi+648], rax
	mov rax, 0
	mov QWORD PTR [rdi+656], rax
	movabs rax, 228537125615489497
	mov QWORD PTR [rdi+664], rax
	movabs rax, -5733849700882443305
	mov QWORD PTR [rdi+672], rax
	movabs rax, 463923920581161488
	mov QWORD PTR [rdi+680], rax
	movabs rax, 2216764567927529370
	mov QWORD PTR [rdi+688], rax
	movabs rax, 3216054880213119048
	mov QWORD PTR [rdi+696], rax
	mov rax, 0
	mov QWORD PTR [rdi+704], rax
	mov rax, 0
	mov QWORD PTR [rdi+712], rax
	mov rax, 0
	mov QWORD PTR [rdi+720], rax
	mov rax, 0
	mov QWORD PTR [rdi+728], rax
	mov rax, 0
	mov QWORD PTR [rdi+736], rax
	mov rax, -1
	mov QWORD PTR [rdi+1824], rax
	mov rsi, r14
	ret
	.p2align 6
