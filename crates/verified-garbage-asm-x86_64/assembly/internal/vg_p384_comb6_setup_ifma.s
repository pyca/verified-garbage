// The functions of `src/internal/vg_p384_comb6_setup_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb6_setup_ifma:
	lea r10, {VG_P384_ECDH_IFMA}
	movabs rax, 2251834173423608
	mov QWORD PTR [rdi+640], rax
	mov QWORD PTR [rdi+648], rax
	mov QWORD PTR [rdi+656], rax
	mov QWORD PTR [rdi+664], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+672], rax
	mov QWORD PTR [rdi+680], rax
	mov QWORD PTR [rdi+688], rax
	mov QWORD PTR [rdi+696], rax
	movabs rax, 2251765453946864
	mov QWORD PTR [rdi+704], rax
	mov QWORD PTR [rdi+712], rax
	mov QWORD PTR [rdi+720], rax
	mov QWORD PTR [rdi+728], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+736], rax
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], rax
	mov QWORD PTR [rdi+760], rax
	mov QWORD PTR [rdi+768], rax
	mov QWORD PTR [rdi+776], rax
	mov QWORD PTR [rdi+784], rax
	mov QWORD PTR [rdi+792], rax
	mov QWORD PTR [rdi+800], rax
	mov QWORD PTR [rdi+808], rax
	mov QWORD PTR [rdi+816], rax
	mov QWORD PTR [rdi+824], rax
	mov QWORD PTR [rdi+832], rax
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], rax
	mov QWORD PTR [rdi+856], rax
	mov QWORD PTR [rdi+864], rax
	mov QWORD PTR [rdi+872], rax
	mov QWORD PTR [rdi+880], rax
	mov QWORD PTR [rdi+888], rax
	xor eax, eax
	mov QWORD PTR [rdi+896], rax
	mov QWORD PTR [rdi+904], rax
	mov QWORD PTR [rdi+912], rax
	mov QWORD PTR [rdi+920], rax
	mov QWORD PTR [rdi+928], rax
	mov QWORD PTR [rdi+936], rax
	mov QWORD PTR [rdi+944], rax
	mov QWORD PTR [rdi+952], rax
	mov QWORD PTR [rdi+960], rax
	mov QWORD PTR [rdi+968], rax
	mov QWORD PTR [rdi+976], rax
	mov QWORD PTR [rdi+984], rax
	mov QWORD PTR [rdi+992], rax
	mov QWORD PTR [rdi+1000], rax
	mov QWORD PTR [rdi+1008], rax
	mov QWORD PTR [rdi+1016], rax
	mov QWORD PTR [rdi+1024], rax
	mov QWORD PTR [rdi+1032], rax
	mov QWORD PTR [rdi+1040], rax
	mov QWORD PTR [rdi+1048], rax
	mov QWORD PTR [rdi+1056], rax
	mov QWORD PTR [rdi+1064], rax
	mov QWORD PTR [rdi+1072], rax
	mov QWORD PTR [rdi+1080], rax
	mov QWORD PTR [rdi+1088], rax
	mov QWORD PTR [rdi+1096], rax
	mov QWORD PTR [rdi+1104], rax
	mov QWORD PTR [rdi+1112], rax
	mov QWORD PTR [rdi+1120], rax
	mov QWORD PTR [rdi+1128], rax
	mov QWORD PTR [rdi+1136], rax
	mov QWORD PTR [rdi+1144], rax
	mov QWORD PTR [rdi+1152], rax
	mov QWORD PTR [rdi+1160], rax
	movabs rax, 281341832724486
	mov QWORD PTR [rdi+1168], rax
	mov eax, 1
	mov QWORD PTR [rdi+1176], rax
	xor eax, eax
	mov QWORD PTR [rdi+1184], rax
	mov QWORD PTR [rdi+1192], rax
	movabs rax, 281474974154751
	mov QWORD PTR [rdi+1200], rax
	xor eax, eax
	mov QWORD PTR [rdi+1208], rax
	mov QWORD PTR [rdi+1216], rax
	mov QWORD PTR [rdi+1224], rax
	movabs rax, 281466386776043
	mov QWORD PTR [rdi+1232], rax
	xor eax, eax
	mov QWORD PTR [rdi+1240], rax
	mov QWORD PTR [rdi+1248], rax
	mov QWORD PTR [rdi+1256], rax
	movabs rax, 281474976448511
	mov QWORD PTR [rdi+1264], rax
	xor eax, eax
	mov QWORD PTR [rdi+1272], rax
	mov QWORD PTR [rdi+1280], rax
	mov QWORD PTR [rdi+1288], rax
	movabs rax, 281462091808762
	mov QWORD PTR [rdi+1296], rax
	xor eax, eax
	mov QWORD PTR [rdi+1304], rax
	mov QWORD PTR [rdi+1312], rax
	mov QWORD PTR [rdi+1320], rax
	mov eax, 196607
	mov QWORD PTR [rdi+1328], rax
	xor eax, eax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov QWORD PTR [rdi+1352], rax
	movabs rax, 85899345932
	mov QWORD PTR [rdi+1360], rax
	xor eax, eax
	mov QWORD PTR [rdi+1368], rax
	mov QWORD PTR [rdi+1376], rax
	mov QWORD PTR [rdi+1384], rax
	mov eax, 1310720
	mov QWORD PTR [rdi+1392], rax
	xor eax, eax
	mov QWORD PTR [rdi+1400], rax
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+1888]
	mov rcx, QWORD PTR [rdi+1896]
	mov rdx, QWORD PTR [rdi+1904]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+1152], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+1184], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+1216], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+1248], rdx
	mov rax, QWORD PTR [rdi+1912]
	mov rcx, QWORD PTR [rdi+1920]
	mov rdx, QWORD PTR [rdi+1928]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+1280], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+1312], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+1344], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+1376], rdx
	mov rax, QWORD PTR [rdi+2128]
	mov rcx, QWORD PTR [rdi+2136]
	mov rdx, QWORD PTR [rdi+2144]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+1160], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+1192], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+1224], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+1256], rdx
	mov rax, QWORD PTR [rdi+2152]
	mov rcx, QWORD PTR [rdi+2160]
	mov rdx, QWORD PTR [rdi+2168]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+1288], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+1320], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+1352], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+1384], rdx
	mov eax, 1
	kmovw k2, eax
	mov eax, 2
	kmovw k3, eax
	mov eax, 4
	kmovw k4, eax
	mov eax, 8
	kmovw k5, eax
	ret
	.p2align 6
