// The functions of `src/ecdh_p384.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_p384_ifma:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_p384_setup}
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+1552]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2224], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2225], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2226], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2227], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2228], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2229], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2230], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2231], dl
	add rbx, 1
	cmp rbx, 48
	jne 20b
	call {vg_p384_peer}
	call {vg_p384_check_point_adx}
	movabs rax, -1374695839762142861
	mov QWORD PTR [rdi+3472], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rdi+3480], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rdi+3488], rax
	mov rax, -1
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov r8, QWORD PTR [rdi+3472]
	sub r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3472], r8
	mov r8, QWORD PTR [rdi+3480]
	sbb r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3480], r8
	mov r8, QWORD PTR [rdi+3488]
	sbb r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3488], r8
	mov r8, QWORD PTR [rdi+3496]
	sbb r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3496], r8
	mov r8, QWORD PTR [rdi+3504]
	sbb r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3504], r8
	mov r8, QWORD PTR [rdi+3512]
	sbb r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3512], r8
	mov rcx, QWORD PTR [rdi+1552]
	and rcx, 1
	sub rcx, 1
	mov rax, QWORD PTR [rdi+1552]
	mov rdx, QWORD PTR [rdi+3472]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1552], rax
	mov rax, QWORD PTR [rdi+1560]
	mov rdx, QWORD PTR [rdi+3480]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1560], rax
	mov rax, QWORD PTR [rdi+1568]
	mov rdx, QWORD PTR [rdi+3488]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1568], rax
	mov rax, QWORD PTR [rdi+1576]
	mov rdx, QWORD PTR [rdi+3496]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+1584]
	mov rdx, QWORD PTR [rdi+3504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+1592]
	mov rdx, QWORD PTR [rdi+3512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1592], rax
	mov rax, -1
	mov QWORD PTR [rdi+3472], rax
	mov QWORD PTR [rdi+3480], rax
	mov QWORD PTR [rdi+3488], rax
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov eax, 64
	mov QWORD PTR [rdi+3520], rax
	mov r8, QWORD PTR [rdi+3472]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3472], r8
	mov r8, QWORD PTR [rdi+3480]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3480], r8
	mov r8, QWORD PTR [rdi+3488]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3488], r8
	mov r8, QWORD PTR [rdi+3496]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3496], r8
	mov r8, QWORD PTR [rdi+3504]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3504], r8
	mov r8, QWORD PTR [rdi+3512]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, 0
	mov QWORD PTR [rdi+3520], r8
	xor ebx, ebx
21:
	movzx eax, BYTE PTR [rdi+rbx*1+3472]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3568], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3569], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3570], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3571], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3572], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3573], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3574], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3575], dl
	add rbx, 1
	cmp rbx, 56
	jne 21b
	movq rsi, xmm10
	xor ebx, ebx
	mov r10d, 1
22:
	xor eax, eax
	xor r11d, r11d
	movzx ecx, BYTE PTR [rdi+rbx*1+3572]
	movzx edx, BYTE PTR [rdi+rbx*1+3569]
	movzx r8d, BYTE PTR [rdi+rbx*1+3570]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3571]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 0
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 56
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3576]
	movzx edx, BYTE PTR [rdi+rbx*1+3573]
	movzx r8d, BYTE PTR [rdi+rbx*1+3574]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3575]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 1
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 57
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3580]
	movzx edx, BYTE PTR [rdi+rbx*1+3577]
	movzx r8d, BYTE PTR [rdi+rbx*1+3578]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3579]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 2
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 58
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3584]
	movzx edx, BYTE PTR [rdi+rbx*1+3581]
	movzx r8d, BYTE PTR [rdi+rbx*1+3582]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3583]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 3
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 59
	or r11, rcx
	shr rax, 8
	or rax, r11
	mov QWORD PTR [rdi+rbx*2+1408], rax
	xor eax, eax
	xor r11d, r11d
	movzx ecx, BYTE PTR [rdi+rbx*1+3668]
	movzx edx, BYTE PTR [rdi+rbx*1+3665]
	movzx r8d, BYTE PTR [rdi+rbx*1+3666]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3667]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 0
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 56
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3672]
	movzx edx, BYTE PTR [rdi+rbx*1+3669]
	movzx r8d, BYTE PTR [rdi+rbx*1+3670]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3671]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 1
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 57
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3676]
	movzx edx, BYTE PTR [rdi+rbx*1+3673]
	movzx r8d, BYTE PTR [rdi+rbx*1+3674]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3675]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 2
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 58
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3680]
	movzx edx, BYTE PTR [rdi+rbx*1+3677]
	movzx r8d, BYTE PTR [rdi+rbx*1+3678]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3679]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 3
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 59
	or r11, rcx
	shr rax, 8
	or rax, r11
	mov QWORD PTR [rdi+rbx*2+1416], rax
	xor eax, eax
	xor r11d, r11d
	movzx ecx, BYTE PTR [rdi+rbx*1+3764]
	movzx edx, BYTE PTR [rdi+rbx*1+3761]
	movzx r8d, BYTE PTR [rdi+rbx*1+3762]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3763]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 0
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 56
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3768]
	movzx edx, BYTE PTR [rdi+rbx*1+3765]
	movzx r8d, BYTE PTR [rdi+rbx*1+3766]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3767]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 1
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 57
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3772]
	movzx edx, BYTE PTR [rdi+rbx*1+3769]
	movzx r8d, BYTE PTR [rdi+rbx*1+3770]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3771]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 2
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 58
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3776]
	movzx edx, BYTE PTR [rdi+rbx*1+3773]
	movzx r8d, BYTE PTR [rdi+rbx*1+3774]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3775]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 3
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 59
	or r11, rcx
	shr rax, 8
	or rax, r11
	mov QWORD PTR [rdi+rbx*2+1424], rax
	xor eax, eax
	xor r11d, r11d
	movzx ecx, BYTE PTR [rdi+rbx*1+3860]
	movzx edx, BYTE PTR [rdi+rbx*1+3857]
	movzx r8d, BYTE PTR [rdi+rbx*1+3858]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3859]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 0
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 56
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3864]
	movzx edx, BYTE PTR [rdi+rbx*1+3861]
	movzx r8d, BYTE PTR [rdi+rbx*1+3862]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3863]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 1
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 57
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3868]
	movzx edx, BYTE PTR [rdi+rbx*1+3865]
	movzx r8d, BYTE PTR [rdi+rbx*1+3866]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3867]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 2
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 58
	or r11, rcx
	movzx ecx, BYTE PTR [rdi+rbx*1+3872]
	movzx edx, BYTE PTR [rdi+rbx*1+3869]
	movzx r8d, BYTE PTR [rdi+rbx*1+3870]
	lea rdx, QWORD PTR [rdx+r8*2]
	movzx r8d, BYTE PTR [rdi+rbx*1+3871]
	lea rdx, QWORD PTR [rdx+r8*4]
	lea r8, QWORD PTR [rcx-1]
	and r8, 7
	xor rdx, r8
	shl rdx, 3
	or rdx, 3
	shlx r9, r10, rdx
	or rax, r9
	shl rcx, 59
	or r11, rcx
	shr rax, 8
	or rax, r11
	mov QWORD PTR [rdi+rbx*2+1432], rax
	add rbx, 16
	cmp rbx, 96
	jne 22b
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
	movabs rax, 562958543355902
	mov QWORD PTR [rdi+3520], rax
	mov QWORD PTR [rdi+3528], rax
	mov QWORD PTR [rdi+3536], rax
	mov QWORD PTR [rdi+3544], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+3552], rax
	mov QWORD PTR [rdi+3560], rax
	mov QWORD PTR [rdi+3568], rax
	mov QWORD PTR [rdi+3576], rax
	movabs rax, 562941363486716
	mov QWORD PTR [rdi+3584], rax
	mov QWORD PTR [rdi+3592], rax
	mov QWORD PTR [rdi+3600], rax
	mov QWORD PTR [rdi+3608], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+3616], rax
	mov QWORD PTR [rdi+3624], rax
	mov QWORD PTR [rdi+3632], rax
	mov QWORD PTR [rdi+3640], rax
	mov QWORD PTR [rdi+3648], rax
	mov QWORD PTR [rdi+3656], rax
	mov QWORD PTR [rdi+3664], rax
	mov QWORD PTR [rdi+3672], rax
	mov QWORD PTR [rdi+3680], rax
	mov QWORD PTR [rdi+3688], rax
	mov QWORD PTR [rdi+3696], rax
	mov QWORD PTR [rdi+3704], rax
	mov QWORD PTR [rdi+3712], rax
	mov QWORD PTR [rdi+3720], rax
	mov QWORD PTR [rdi+3728], rax
	mov QWORD PTR [rdi+3736], rax
	mov QWORD PTR [rdi+3744], rax
	mov QWORD PTR [rdi+3752], rax
	mov QWORD PTR [rdi+3760], rax
	mov QWORD PTR [rdi+3768], rax
	mov eax, 1
	mov QWORD PTR [rdi+3776], rax
	mov QWORD PTR [rdi+3784], rax
	mov QWORD PTR [rdi+3792], rax
	mov QWORD PTR [rdi+3800], rax
	xor eax, eax
	mov QWORD PTR [rdi+3808], rax
	mov QWORD PTR [rdi+3816], rax
	mov QWORD PTR [rdi+3824], rax
	mov QWORD PTR [rdi+3832], rax
	mov QWORD PTR [rdi+3840], rax
	mov QWORD PTR [rdi+3848], rax
	mov QWORD PTR [rdi+3856], rax
	mov QWORD PTR [rdi+3864], rax
	mov QWORD PTR [rdi+3872], rax
	mov QWORD PTR [rdi+3880], rax
	mov QWORD PTR [rdi+3888], rax
	mov QWORD PTR [rdi+3896], rax
	mov QWORD PTR [rdi+3904], rax
	mov QWORD PTR [rdi+3912], rax
	mov QWORD PTR [rdi+3920], rax
	mov QWORD PTR [rdi+3928], rax
	mov QWORD PTR [rdi+3936], rax
	mov QWORD PTR [rdi+3944], rax
	mov QWORD PTR [rdi+3952], rax
	mov QWORD PTR [rdi+3960], rax
	mov QWORD PTR [rdi+3968], rax
	mov QWORD PTR [rdi+3976], rax
	mov QWORD PTR [rdi+3984], rax
	mov QWORD PTR [rdi+3992], rax
	mov QWORD PTR [rdi+4000], rax
	mov QWORD PTR [rdi+4008], rax
	mov QWORD PTR [rdi+4016], rax
	mov QWORD PTR [rdi+4024], rax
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
	mov eax, 3
	kmovw k6, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
	vpxorq ymm0, ymm0, ymm0
	vpaddq ymm0 {k6}, ymm0, ymm16
	vpxorq ymm8, ymm8, ymm8
	vpaddq ymm8 {k6}, ymm8, QWORD PTR [rdi+1168]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
	vpxorq ymm1, ymm1, ymm1
	vpaddq ymm1 {k6}, ymm1, ymm16
	vpxorq ymm9, ymm9, ymm9
	vpaddq ymm9 {k6}, ymm9, QWORD PTR [rdi+1200]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
	vpxorq ymm2, ymm2, ymm2
	vpaddq ymm2 {k6}, ymm2, ymm16
	vpxorq ymm10, ymm10, ymm10
	vpaddq ymm10 {k6}, ymm10, QWORD PTR [rdi+1232]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
	vpxorq ymm3, ymm3, ymm3
	vpaddq ymm3 {k6}, ymm3, ymm16
	vpxorq ymm11, ymm11, ymm11
	vpaddq ymm11 {k6}, ymm11, QWORD PTR [rdi+1264]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
	vpxorq ymm4, ymm4, ymm4
	vpaddq ymm4 {k6}, ymm4, ymm16
	vpxorq ymm12, ymm12, ymm12
	vpaddq ymm12 {k6}, ymm12, QWORD PTR [rdi+1296]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
	vpxorq ymm5, ymm5, ymm5
	vpaddq ymm5 {k6}, ymm5, ymm16
	vpxorq ymm13, ymm13, ymm13
	vpaddq ymm13 {k6}, ymm13, QWORD PTR [rdi+1328]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
	vpxorq ymm6, ymm6, ymm6
	vpaddq ymm6 {k6}, ymm6, ymm16
	vpxorq ymm14, ymm14, ymm14
	vpaddq ymm14 {k6}, ymm14, QWORD PTR [rdi+1360]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
	vpxorq ymm7, ymm7, ymm7
	vpaddq ymm7 {k6}, ymm7, ymm16
	vpxorq ymm15, ymm15, ymm15
	vpaddq ymm15 {k6}, ymm15, QWORD PTR [rdi+1392]{1to4}
	call {vg_p384_mulni_ifma}
	mov eax, 3
	kmovw k6, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm0, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm8 {k2}, ymm8, ymm30
	vpermq ymm30, ymm0, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm8 {k3}, ymm8, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm8 {k3}, ymm8, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm0
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm0, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm0, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1176]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm19
	vmovdqa64 ymm0, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm1, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm9 {k2}, ymm9, ymm30
	vpermq ymm30, ymm1, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm9 {k3}, ymm9, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm9 {k3}, ymm9, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm1
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm1, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm1, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1208]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm19
	vmovdqa64 ymm1, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm2, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm10 {k2}, ymm10, ymm30
	vpermq ymm30, ymm2, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm10 {k3}, ymm10, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm10 {k3}, ymm10, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm2
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm2, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm2, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1240]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm19
	vmovdqa64 ymm2, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm3, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm11 {k2}, ymm11, ymm30
	vpermq ymm30, ymm3, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm11 {k3}, ymm11, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm11 {k3}, ymm11, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm3
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm3, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm3, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1272]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm19
	vmovdqa64 ymm3, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm4, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm12 {k2}, ymm12, ymm30
	vpermq ymm30, ymm4, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm12 {k3}, ymm12, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm12 {k3}, ymm12, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm4
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm4, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm4, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1304]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm19
	vmovdqa64 ymm4, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm5, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm13 {k2}, ymm13, ymm30
	vpermq ymm30, ymm5, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm13 {k3}, ymm13, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm13 {k3}, ymm13, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm5
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm5, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm5, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1336]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm19
	vmovdqa64 ymm5, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm6, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm14 {k2}, ymm14, ymm30
	vpermq ymm30, ymm6, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm14 {k3}, ymm14, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm14 {k3}, ymm14, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm6
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm6, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm6, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1368]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm19
	vmovdqa64 ymm6, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm7, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm15 {k2}, ymm15, ymm30
	vpermq ymm30, ymm7, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm15 {k3}, ymm15, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm15 {k3}, ymm15, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm7
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm7, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm7, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1400]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm19
	vmovdqa64 ymm7, ymm20
	call {vg_p384_mulni_ifma}
	mov eax, 7
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1664]
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm0, 196
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm0, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm0, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm18
	vmovdqa64 ymm0, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1696]
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm1, 196
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm1, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm1, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm18
	vmovdqa64 ymm1, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1728]
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm2, 196
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm2, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm2, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm18
	vmovdqa64 ymm2, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1760]
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm3, 196
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm3, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm3, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm18
	vmovdqa64 ymm3, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1792]
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm4, 196
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm4, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm4, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm18
	vmovdqa64 ymm4, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1824]
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm5, 196
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm5, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm5, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm18
	vmovdqa64 ymm5, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1856]
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm6, 196
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm6, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm6, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm18
	vmovdqa64 ymm6, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1888]
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm7, 196
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm7, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm7, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm18
	vmovdqa64 ymm7, ymm19
	call {vg_p384_mulni_ifma}
	mov eax, 3
	kmovw k6, eax
	mov eax, 9
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm0, 224
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpaddq ymm8 {k6}, ymm8, ymm17
	vpermq ymm30, ymm0, 229
	vpsubq ymm8 {k6}, ymm8, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm0, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm0, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1680]{1to4}
	vpermq ymm30, ymm0, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm0
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm19
	vmovdqa64 ymm0, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm1, 224
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpaddq ymm9 {k6}, ymm9, ymm17
	vpermq ymm30, ymm1, 229
	vpsubq ymm9 {k6}, ymm9, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm1, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm1, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1712]{1to4}
	vpermq ymm30, ymm1, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm1
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm19
	vmovdqa64 ymm1, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm2, 224
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpaddq ymm10 {k6}, ymm10, ymm17
	vpermq ymm30, ymm2, 229
	vpsubq ymm10 {k6}, ymm10, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm2, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm2, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1744]{1to4}
	vpermq ymm30, ymm2, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm2
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm19
	vmovdqa64 ymm2, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm3, 224
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpaddq ymm11 {k6}, ymm11, ymm17
	vpermq ymm30, ymm3, 229
	vpsubq ymm11 {k6}, ymm11, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm3, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm3, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1776]{1to4}
	vpermq ymm30, ymm3, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm3
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm19
	vmovdqa64 ymm3, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm4, 224
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpaddq ymm12 {k6}, ymm12, ymm17
	vpermq ymm30, ymm4, 229
	vpsubq ymm12 {k6}, ymm12, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm4, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm4, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1808]{1to4}
	vpermq ymm30, ymm4, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm4
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm19
	vmovdqa64 ymm4, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm5, 224
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpaddq ymm13 {k6}, ymm13, ymm17
	vpermq ymm30, ymm5, 229
	vpsubq ymm13 {k6}, ymm13, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm5, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm5, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1840]{1to4}
	vpermq ymm30, ymm5, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm5
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm19
	vmovdqa64 ymm5, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm6, 224
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpaddq ymm14 {k6}, ymm14, ymm17
	vpermq ymm30, ymm6, 229
	vpsubq ymm14 {k6}, ymm14, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm6, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm6, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1872]{1to4}
	vpermq ymm30, ymm6, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm6
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm19
	vmovdqa64 ymm6, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm7, 224
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpaddq ymm15 {k6}, ymm15, ymm17
	vpermq ymm30, ymm7, 229
	vpsubq ymm15 {k6}, ymm15, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm7, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm7, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1904]{1to4}
	vpermq ymm30, ymm7, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm7
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm19
	vmovdqa64 ymm7, ymm20
	call {vg_p384_mulni_ifma}
	mov eax, 6
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpaddq ymm8 {k2}, ymm8, ymm16
	vpaddq ymm8 {k5}, ymm8, ymm16
	vpermq ymm30, ymm0, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpaddq ymm8 {k6}, ymm8, ymm17
	vpsubq ymm8 {k6}, ymm8, QWORD PTR [rdi+1688]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm0, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm0, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1688]{1to4}
	vmovdqa64 ymm0, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpaddq ymm9 {k2}, ymm9, ymm16
	vpaddq ymm9 {k5}, ymm9, ymm16
	vpermq ymm30, ymm1, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpaddq ymm9 {k6}, ymm9, ymm17
	vpsubq ymm9 {k6}, ymm9, QWORD PTR [rdi+1720]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm1, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm1, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1720]{1to4}
	vmovdqa64 ymm1, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpaddq ymm10 {k2}, ymm10, ymm16
	vpaddq ymm10 {k5}, ymm10, ymm16
	vpermq ymm30, ymm2, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpaddq ymm10 {k6}, ymm10, ymm17
	vpsubq ymm10 {k6}, ymm10, QWORD PTR [rdi+1752]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm2, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm2, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1752]{1to4}
	vmovdqa64 ymm2, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpaddq ymm11 {k2}, ymm11, ymm16
	vpaddq ymm11 {k5}, ymm11, ymm16
	vpermq ymm30, ymm3, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpaddq ymm11 {k6}, ymm11, ymm17
	vpsubq ymm11 {k6}, ymm11, QWORD PTR [rdi+1784]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm3, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm3, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1784]{1to4}
	vmovdqa64 ymm3, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpaddq ymm12 {k2}, ymm12, ymm16
	vpaddq ymm12 {k5}, ymm12, ymm16
	vpermq ymm30, ymm4, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpaddq ymm12 {k6}, ymm12, ymm17
	vpsubq ymm12 {k6}, ymm12, QWORD PTR [rdi+1816]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm4, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm4, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1816]{1to4}
	vmovdqa64 ymm4, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpaddq ymm13 {k2}, ymm13, ymm16
	vpaddq ymm13 {k5}, ymm13, ymm16
	vpermq ymm30, ymm5, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpaddq ymm13 {k6}, ymm13, ymm17
	vpsubq ymm13 {k6}, ymm13, QWORD PTR [rdi+1848]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm5, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm5, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1848]{1to4}
	vmovdqa64 ymm5, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpaddq ymm14 {k2}, ymm14, ymm16
	vpaddq ymm14 {k5}, ymm14, ymm16
	vpermq ymm30, ymm6, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpaddq ymm14 {k6}, ymm14, ymm17
	vpsubq ymm14 {k6}, ymm14, QWORD PTR [rdi+1880]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm6, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm6, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1880]{1to4}
	vmovdqa64 ymm6, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpaddq ymm15 {k2}, ymm15, ymm16
	vpaddq ymm15 {k5}, ymm15, ymm16
	vpermq ymm30, ymm7, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpaddq ymm15 {k6}, ymm15, ymm17
	vpsubq ymm15 {k6}, ymm15, QWORD PTR [rdi+1912]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm7, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm7, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1912]{1to4}
	vmovdqa64 ymm7, ymm19
	call {vg_p384_mulni_ifma}
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm7
	call {vg_p384_plane_dbl_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+640]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm0, 231
	vpaddq ymm17 {k2}, ymm17, ymm30
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpsubq ymm17 {k2}, ymm17, ymm0
	vpermq ymm30, ymm0, 230
	vpsubq ymm17 {k2}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+672]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm1, 231
	vpaddq ymm17 {k2}, ymm17, ymm30
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpsubq ymm17 {k2}, ymm17, ymm1
	vpermq ymm30, ymm1, 230
	vpsubq ymm17 {k2}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+704]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm2, 231
	vpaddq ymm17 {k2}, ymm17, ymm30
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpsubq ymm17 {k2}, ymm17, ymm2
	vpermq ymm30, ymm2, 230
	vpsubq ymm17 {k2}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+736]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm3, 231
	vpaddq ymm17 {k2}, ymm17, ymm30
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpsubq ymm17 {k2}, ymm17, ymm3
	vpermq ymm30, ymm3, 230
	vpsubq ymm17 {k2}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+768]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm4, 231
	vpaddq ymm17 {k2}, ymm17, ymm30
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpsubq ymm17 {k2}, ymm17, ymm4
	vpermq ymm30, ymm4, 230
	vpsubq ymm17 {k2}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+800]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm5, 231
	vpaddq ymm17 {k2}, ymm17, ymm30
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpsubq ymm17 {k2}, ymm17, ymm5
	vpermq ymm30, ymm5, 230
	vpsubq ymm17 {k2}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+832]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm6, 231
	vpaddq ymm17 {k2}, ymm17, ymm30
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpsubq ymm17 {k2}, ymm17, ymm6
	vpermq ymm30, ymm6, 230
	vpsubq ymm17 {k2}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+864]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm7, 231
	vpaddq ymm17 {k2}, ymm17, ymm30
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpsubq ymm17 {k2}, ymm17, ymm7
	vpermq ymm30, ymm7, 230
	vpsubq ymm17 {k2}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm17
	call {vg_p384_plane_dbl_ifma}
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm7
	mov ebx, 94
23:
	call {vg_p384_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 23b
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4800], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4832], ymm7
	call {vg_p384_plane_dbl_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpermq ymm30, ymm0, 236
	vpaddq ymm17 {k3}, ymm17, ymm30
	vpaddq ymm17 {k3}, ymm17, QWORD PTR [rdi+640]{1to4}
	vpermq ymm30, ymm0, 224
	vpsubq ymm17 {k3}, ymm17, ymm30
	vpermq ymm30, ymm0, 232
	vpsubq ymm17 {k3}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpermq ymm30, ymm1, 236
	vpaddq ymm17 {k3}, ymm17, ymm30
	vpaddq ymm17 {k3}, ymm17, QWORD PTR [rdi+672]{1to4}
	vpermq ymm30, ymm1, 224
	vpsubq ymm17 {k3}, ymm17, ymm30
	vpermq ymm30, ymm1, 232
	vpsubq ymm17 {k3}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpermq ymm30, ymm2, 236
	vpaddq ymm17 {k3}, ymm17, ymm30
	vpaddq ymm17 {k3}, ymm17, QWORD PTR [rdi+704]{1to4}
	vpermq ymm30, ymm2, 224
	vpsubq ymm17 {k3}, ymm17, ymm30
	vpermq ymm30, ymm2, 232
	vpsubq ymm17 {k3}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpermq ymm30, ymm3, 236
	vpaddq ymm17 {k3}, ymm17, ymm30
	vpaddq ymm17 {k3}, ymm17, QWORD PTR [rdi+736]{1to4}
	vpermq ymm30, ymm3, 224
	vpsubq ymm17 {k3}, ymm17, ymm30
	vpermq ymm30, ymm3, 232
	vpsubq ymm17 {k3}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpermq ymm30, ymm4, 236
	vpaddq ymm17 {k3}, ymm17, ymm30
	vpaddq ymm17 {k3}, ymm17, QWORD PTR [rdi+768]{1to4}
	vpermq ymm30, ymm4, 224
	vpsubq ymm17 {k3}, ymm17, ymm30
	vpermq ymm30, ymm4, 232
	vpsubq ymm17 {k3}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpermq ymm30, ymm5, 236
	vpaddq ymm17 {k3}, ymm17, ymm30
	vpaddq ymm17 {k3}, ymm17, QWORD PTR [rdi+800]{1to4}
	vpermq ymm30, ymm5, 224
	vpsubq ymm17 {k3}, ymm17, ymm30
	vpermq ymm30, ymm5, 232
	vpsubq ymm17 {k3}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpermq ymm30, ymm6, 236
	vpaddq ymm17 {k3}, ymm17, ymm30
	vpaddq ymm17 {k3}, ymm17, QWORD PTR [rdi+832]{1to4}
	vpermq ymm30, ymm6, 224
	vpsubq ymm17 {k3}, ymm17, ymm30
	vpermq ymm30, ymm6, 232
	vpsubq ymm17 {k3}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k2}, ymm17, ymm16
	vpermq ymm30, ymm7, 236
	vpaddq ymm17 {k3}, ymm17, ymm30
	vpaddq ymm17 {k3}, ymm17, QWORD PTR [rdi+864]{1to4}
	vpermq ymm30, ymm7, 224
	vpsubq ymm17 {k3}, ymm17, ymm30
	vpermq ymm30, ymm7, 232
	vpsubq ymm17 {k3}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm17
	call {vg_p384_plane_dbl_ifma}
	vmovdqu64 YMMWORD PTR [rdi+4864], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4896], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4928], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4960], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4992], ymm4
	vmovdqu64 YMMWORD PTR [rdi+5024], ymm5
	vmovdqu64 YMMWORD PTR [rdi+5056], ymm6
	vmovdqu64 YMMWORD PTR [rdi+5088], ymm7
	mov ebx, 94
24:
	call {vg_p384_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 24b
	vmovdqu64 YMMWORD PTR [rdi+5120], ymm0
	vmovdqu64 YMMWORD PTR [rdi+5152], ymm1
	vmovdqu64 YMMWORD PTR [rdi+5184], ymm2
	vmovdqu64 YMMWORD PTR [rdi+5216], ymm3
	vmovdqu64 YMMWORD PTR [rdi+5248], ymm4
	vmovdqu64 YMMWORD PTR [rdi+5280], ymm5
	vmovdqu64 YMMWORD PTR [rdi+5312], ymm6
	vmovdqu64 YMMWORD PTR [rdi+5344], ymm7
	call {vg_p384_plane_dbl_ifma}
	mov eax, 3
	kmovw k6, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpermq ymm30, ymm0, 244
	vpaddq ymm17 {k4}, ymm17, ymm30
	vpaddq ymm17 {k4}, ymm17, QWORD PTR [rdi+640]{1to4}
	vpermq ymm30, ymm0, 196
	vpsubq ymm17 {k4}, ymm17, ymm30
	vpsubq ymm17 {k4}, ymm17, ymm0
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpermq ymm30, ymm1, 244
	vpaddq ymm17 {k4}, ymm17, ymm30
	vpaddq ymm17 {k4}, ymm17, QWORD PTR [rdi+672]{1to4}
	vpermq ymm30, ymm1, 196
	vpsubq ymm17 {k4}, ymm17, ymm30
	vpsubq ymm17 {k4}, ymm17, ymm1
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpermq ymm30, ymm2, 244
	vpaddq ymm17 {k4}, ymm17, ymm30
	vpaddq ymm17 {k4}, ymm17, QWORD PTR [rdi+704]{1to4}
	vpermq ymm30, ymm2, 196
	vpsubq ymm17 {k4}, ymm17, ymm30
	vpsubq ymm17 {k4}, ymm17, ymm2
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpermq ymm30, ymm3, 244
	vpaddq ymm17 {k4}, ymm17, ymm30
	vpaddq ymm17 {k4}, ymm17, QWORD PTR [rdi+736]{1to4}
	vpermq ymm30, ymm3, 196
	vpsubq ymm17 {k4}, ymm17, ymm30
	vpsubq ymm17 {k4}, ymm17, ymm3
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpermq ymm30, ymm4, 244
	vpaddq ymm17 {k4}, ymm17, ymm30
	vpaddq ymm17 {k4}, ymm17, QWORD PTR [rdi+768]{1to4}
	vpermq ymm30, ymm4, 196
	vpsubq ymm17 {k4}, ymm17, ymm30
	vpsubq ymm17 {k4}, ymm17, ymm4
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpermq ymm30, ymm5, 244
	vpaddq ymm17 {k4}, ymm17, ymm30
	vpaddq ymm17 {k4}, ymm17, QWORD PTR [rdi+800]{1to4}
	vpermq ymm30, ymm5, 196
	vpsubq ymm17 {k4}, ymm17, ymm30
	vpsubq ymm17 {k4}, ymm17, ymm5
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpermq ymm30, ymm6, 244
	vpaddq ymm17 {k4}, ymm17, ymm30
	vpaddq ymm17 {k4}, ymm17, QWORD PTR [rdi+832]{1to4}
	vpermq ymm30, ymm6, 196
	vpsubq ymm17 {k4}, ymm17, ymm30
	vpsubq ymm17 {k4}, ymm17, ymm6
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpermq ymm30, ymm7, 244
	vpaddq ymm17 {k4}, ymm17, ymm30
	vpaddq ymm17 {k4}, ymm17, QWORD PTR [rdi+864]{1to4}
	vpermq ymm30, ymm7, 196
	vpsubq ymm17 {k4}, ymm17, ymm30
	vpsubq ymm17 {k4}, ymm17, ymm7
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm17
	call {vg_p384_plane_dbl_ifma}
	vmovdqu64 YMMWORD PTR [rdi+5376], ymm0
	vmovdqu64 YMMWORD PTR [rdi+5408], ymm1
	vmovdqu64 YMMWORD PTR [rdi+5440], ymm2
	vmovdqu64 YMMWORD PTR [rdi+5472], ymm3
	vmovdqu64 YMMWORD PTR [rdi+5504], ymm4
	vmovdqu64 YMMWORD PTR [rdi+5536], ymm5
	vmovdqu64 YMMWORD PTR [rdi+5568], ymm6
	vmovdqu64 YMMWORD PTR [rdi+5600], ymm7
	mov ebx, 94
25:
	call {vg_p384_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 25b
	vmovdqu64 YMMWORD PTR [rdi+5632], ymm0
	vmovdqu64 YMMWORD PTR [rdi+5664], ymm1
	vmovdqu64 YMMWORD PTR [rdi+5696], ymm2
	vmovdqu64 YMMWORD PTR [rdi+5728], ymm3
	vmovdqu64 YMMWORD PTR [rdi+5760], ymm4
	vmovdqu64 YMMWORD PTR [rdi+5792], ymm5
	vmovdqu64 YMMWORD PTR [rdi+5824], ymm6
	vmovdqu64 YMMWORD PTR [rdi+5856], ymm7
	call {vg_p384_plane_dbl_ifma}
	mov eax, 7
	kmovw k6, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpaddq ymm17 {k5}, ymm17, ymm0
	vpaddq ymm17 {k5}, ymm17, QWORD PTR [rdi+640]{1to4}
	vpermq ymm30, ymm0, 36
	vpsubq ymm17 {k5}, ymm17, ymm30
	vpermq ymm30, ymm0, 164
	vpsubq ymm17 {k5}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpaddq ymm17 {k5}, ymm17, ymm1
	vpaddq ymm17 {k5}, ymm17, QWORD PTR [rdi+672]{1to4}
	vpermq ymm30, ymm1, 36
	vpsubq ymm17 {k5}, ymm17, ymm30
	vpermq ymm30, ymm1, 164
	vpsubq ymm17 {k5}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpaddq ymm17 {k5}, ymm17, ymm2
	vpaddq ymm17 {k5}, ymm17, QWORD PTR [rdi+704]{1to4}
	vpermq ymm30, ymm2, 36
	vpsubq ymm17 {k5}, ymm17, ymm30
	vpermq ymm30, ymm2, 164
	vpsubq ymm17 {k5}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpaddq ymm17 {k5}, ymm17, ymm3
	vpaddq ymm17 {k5}, ymm17, QWORD PTR [rdi+736]{1to4}
	vpermq ymm30, ymm3, 36
	vpsubq ymm17 {k5}, ymm17, ymm30
	vpermq ymm30, ymm3, 164
	vpsubq ymm17 {k5}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpaddq ymm17 {k5}, ymm17, ymm4
	vpaddq ymm17 {k5}, ymm17, QWORD PTR [rdi+768]{1to4}
	vpermq ymm30, ymm4, 36
	vpsubq ymm17 {k5}, ymm17, ymm30
	vpermq ymm30, ymm4, 164
	vpsubq ymm17 {k5}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpaddq ymm17 {k5}, ymm17, ymm5
	vpaddq ymm17 {k5}, ymm17, QWORD PTR [rdi+800]{1to4}
	vpermq ymm30, ymm5, 36
	vpsubq ymm17 {k5}, ymm17, ymm30
	vpermq ymm30, ymm5, 164
	vpsubq ymm17 {k5}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpaddq ymm17 {k5}, ymm17, ymm6
	vpaddq ymm17 {k5}, ymm17, QWORD PTR [rdi+832]{1to4}
	vpermq ymm30, ymm6, 36
	vpsubq ymm17 {k5}, ymm17, ymm30
	vpermq ymm30, ymm6, 164
	vpsubq ymm17 {k5}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpaddq ymm17 {k5}, ymm17, ymm7
	vpaddq ymm17 {k5}, ymm17, QWORD PTR [rdi+864]{1to4}
	vpermq ymm30, ymm7, 36
	vpsubq ymm17 {k5}, ymm17, ymm30
	vpermq ymm30, ymm7, 164
	vpsubq ymm17 {k5}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm17
	call {vg_p384_plane_dbl_ifma}
	vmovdqu64 YMMWORD PTR [rdi+5888], ymm0
	vmovdqu64 YMMWORD PTR [rdi+5920], ymm1
	vmovdqu64 YMMWORD PTR [rdi+5952], ymm2
	vmovdqu64 YMMWORD PTR [rdi+5984], ymm3
	vmovdqu64 YMMWORD PTR [rdi+6016], ymm4
	vmovdqu64 YMMWORD PTR [rdi+6048], ymm5
	vmovdqu64 YMMWORD PTR [rdi+6080], ymm6
	vmovdqu64 YMMWORD PTR [rdi+6112], ymm7
	vmovdqu64 YMMWORD PTR [rdi+896], ymm0
	vmovdqu64 YMMWORD PTR [rdi+928], ymm1
	vmovdqu64 YMMWORD PTR [rdi+960], ymm2
	vmovdqu64 YMMWORD PTR [rdi+992], ymm3
	vmovdqu64 YMMWORD PTR [rdi+1024], ymm4
	vmovdqu64 YMMWORD PTR [rdi+1056], ymm5
	vmovdqu64 YMMWORD PTR [rdi+1088], ymm6
	vmovdqu64 YMMWORD PTR [rdi+1120], ymm7
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
26:
	vmovdqu64 ymm16, YMMWORD PTR [r11+640]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm18, YMMWORD PTR [r11+5120]
	vmovdqu64 ymm19, YMMWORD PTR [r11+5632]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+4120]{1to4}
	vpaddq ymm20, ymm20, ymm16
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+4632]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+5144]{1to4}
	vpaddq ymm20 {k5}, ymm20, ymm19
	vpsubq ymm20 {k2}, ymm20, ymm17
	vpsubq ymm20 {k2}, ymm20, QWORD PTR [r11+4112]{1to4}
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [r11+4608]{1to4}
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [r11+4624]{1to4}
	vpsubq ymm20 {k4}, ymm20, QWORD PTR [r11+5120]{1to4}
	vpsubq ymm20 {k4}, ymm20, ymm18
	vpsubq ymm20 {k5}, ymm20, QWORD PTR [r11+5632]{1to4}
	vpsubq ymm20 {k5}, ymm20, QWORD PTR [r11+5648]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2496], ymm20
	add r11, 32
	sub rcx, 1
	jne 26b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
27:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm18, YMMWORD PTR [r11+5376]
	vmovdqu64 ymm19, YMMWORD PTR [r11+5888]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, ymm16
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+4864]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+5376]{1to4}
	vpaddq ymm20 {k5}, ymm20, QWORD PTR [r11+5888]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+4368]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [r11+4880]{1to4}
	vpaddq ymm21 {k4}, ymm21, ymm18
	vpaddq ymm21 {k5}, ymm21, QWORD PTR [r11+5904]{1to4}
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [r11+4376]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [r11+4888]{1to4}
	vpaddq ymm22 {k4}, ymm22, QWORD PTR [r11+5400]{1to4}
	vpaddq ymm22 {k5}, ymm22, ymm19
	vpxorq ymm23, ymm23, ymm23
	vpaddq ymm23 {k2}, ymm23, QWORD PTR [r11+4360]{1to4}
	vpaddq ymm23 {k3}, ymm23, ymm17
	vpaddq ymm23 {k4}, ymm23, QWORD PTR [r11+5384]{1to4}
	vpaddq ymm23 {k5}, ymm23, QWORD PTR [r11+5896]{1to4}
	vmovdqu64 YMMWORD PTR [r11+896], ymm20
	vmovdqu64 YMMWORD PTR [r11+1152], ymm21
	vmovdqu64 YMMWORD PTR [r11+1664], ymm22
	vmovdqu64 YMMWORD PTR [r11+1920], ymm23
	add r11, 32
	sub rcx, 1
	jne 27b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+1920]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
28:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+640]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm19, YMMWORD PTR [r11+4608]
	vmovdqu64 ymm20, YMMWORD PTR [r11+5632]
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+4120]{1to4}
	vpaddq ymm21, ymm21, ymm17
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [r11+4632]{1to4}
	vpaddq ymm21 {k4}, ymm21, QWORD PTR [r11+5144]{1to4}
	vpaddq ymm21 {k5}, ymm21, ymm20
	vpsubq ymm21 {k2}, ymm21, ymm18
	vpsubq ymm21 {k3}, ymm21, QWORD PTR [r11+4608]{1to4}
	vpsubq ymm21 {k4}, ymm21, QWORD PTR [r11+5120]{1to4}
	vpsubq ymm21 {k5}, ymm21, QWORD PTR [r11+5632]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vpxorq ymm23, ymm23, ymm23
	vpaddq ymm23 {k2}, ymm23, QWORD PTR [r11+4104]{1to4}
	vpaddq ymm23 {k3}, ymm23, ymm19
	vpaddq ymm23 {k4}, ymm23, QWORD PTR [r11+5128]{1to4}
	vpaddq ymm23 {k5}, ymm23, QWORD PTR [r11+5640]{1to4}
	vmovdqu64 YMMWORD PTR [r11+3008], ymm21
	vmovdqu64 YMMWORD PTR [r11+2496], ymm23
	add r11, 32
	sub rcx, 1
	jne 28b
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
29:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5120]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k2}, ymm18, QWORD PTR [r11+4112]{1to4}
	vpaddq ymm18 {k3}, ymm18, QWORD PTR [r11+4624]{1to4}
	vpaddq ymm18 {k4}, ymm18, ymm17
	vpaddq ymm18 {k5}, ymm18, QWORD PTR [r11+5648]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	vmovdqu64 YMMWORD PTR [r11+4352], ymm18
	add r11, 32
	sub rcx, 1
	jne 29b
	lea r8, QWORD PTR [rdi+4352]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+4352]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
210:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4096]
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k2}, ymm19, ymm18
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [r11+4608]{1to4}
	vpaddq ymm19 {k4}, ymm19, QWORD PTR [r11+5120]{1to4}
	vpaddq ymm19 {k5}, ymm19, QWORD PTR [r11+5632]{1to4}
	vmovdqu64 YMMWORD PTR [r11+3008], ymm17
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+4864], ymm19
	add r11, 32
	sub rcx, 1
	jne 210b
	lea r8, QWORD PTR [rdi+4864]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+4864]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
211:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2752]
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm17, 2
	vpaddq ymm19, ymm19, ymm30
	vpaddq ymm20, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r11+3008], ymm16
	vmovdqu64 YMMWORD PTR [r11+4352], ymm19
	vmovdqu64 YMMWORD PTR [r11+4096], ymm20
	add r11, 32
	sub rcx, 1
	jne 211b
	lea r8, QWORD PTR [rdi+4352]
	lea r9, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4352]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
212:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
	vpxorq ymm18, ymm18, ymm18
	vpsllq ymm30, ymm17, 2
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+4096], ymm16
	vmovdqu64 YMMWORD PTR [r11+4608], ymm18
	add r11, 32
	sub rcx, 1
	jne 212b
	lea r8, QWORD PTR [rdi+4608]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+4608]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
213:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4608]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm19, YMMWORD PTR [r11+2752]
	vpaddq ymm20, ymm19, ymm17
	vpaddq ymm20, ymm20, ymm18
	vmovdqu64 YMMWORD PTR [r11+4352], ymm16
	vmovdqu64 YMMWORD PTR [r11+4864], ymm20
	add r11, 32
	sub rcx, 1
	jne 213b
	lea r8, QWORD PTR [rdi+4864]
	lea rdx, QWORD PTR [rdi+4864]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
214:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpxorq ymm21, ymm21, ymm21
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+5120], ymm19
	vpaddq ymm23, ymm16, ymm20
	vpsllq ymm30, ymm18, 1
	vpsubq ymm23, ymm23, ymm30
	vpsubq ymm23, ymm23, ymm17
	vpaddq ymm24, ymm16, ymm18
	vpaddq ymm24, ymm24, ymm20
	vpsubq ymm24, ymm24, ymm17
	vmovdqu64 YMMWORD PTR [r11+4608], ymm21
	vmovdqu64 YMMWORD PTR [r11+3008], ymm23
	vmovdqu64 YMMWORD PTR [r11+4352], ymm24
	add r11, 32
	sub rcx, 1
	jne 214b
	lea r8, QWORD PTR [rdi+4608]
	lea r9, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4608]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
215:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4608]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm19, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpxorq ymm21, ymm21, ymm21
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm22, ymm19, ymm20
	vpsubq ymm22, ymm22, ymm18
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+4864], ymm21
	vmovdqu64 YMMWORD PTR [r11+5120], ymm22
	add r11, 32
	sub rcx, 1
	jne 215b
	lea r8, QWORD PTR [rdi+4864]
	lea r9, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4864]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
216:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm17, YMMWORD PTR [r11+896]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpaddq ymm20, ymm18, ymm19
	vpsubq ymm20, ymm20, ymm17
	vmovdqu64 YMMWORD PTR [r11+1664], ymm16
	vmovdqu64 YMMWORD PTR [r11+2752], ymm20
	add r11, 32
	sub rcx, 1
	jne 216b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
217:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1152]
	vmovdqu64 YMMWORD PTR [r11+4096], ymm17
	vmovdqu64 YMMWORD PTR [r11+1152], ymm16
	add r11, 32
	sub rcx, 1
	jne 217b
	lea r8, QWORD PTR [rdi+4096]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+4096]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
218:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4096]
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	add r11, 32
	sub rcx, 1
	jne 218b
	lea r8, QWORD PTR [rdi+896]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+4608]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
219:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4608]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1152]
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm17, 2
	vpaddq ymm19, ymm19, ymm30
	vpaddq ymm20, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r11+4096], ymm16
	vmovdqu64 YMMWORD PTR [r11+4864], ymm19
	vmovdqu64 YMMWORD PTR [r11+5120], ymm20
	add r11, 32
	sub rcx, 1
	jne 219b
	lea r8, QWORD PTR [rdi+4864]
	lea r9, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4864]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
220:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vpxorq ymm18, ymm18, ymm18
	vpsllq ymm30, ymm17, 2
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+4608], ymm16
	vmovdqu64 YMMWORD PTR [r11+5120], ymm18
	add r11, 32
	sub rcx, 1
	jne 220b
	lea r8, QWORD PTR [rdi+5120]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+5120]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
221:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5120]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm19, YMMWORD PTR [r11+1152]
	vpaddq ymm20, ymm19, ymm17
	vpaddq ymm20, ymm20, ymm18
	vmovdqu64 YMMWORD PTR [r11+4864], ymm16
	vmovdqu64 YMMWORD PTR [r11+5376], ymm20
	add r11, 32
	sub rcx, 1
	jne 221b
	lea r8, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+5376]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
222:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4608]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpxorq ymm20, ymm20, ymm20
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20, ymm20, ymm30
	vpaddq ymm21, ymm16, ymm19
	vpsllq ymm30, ymm18, 1
	vpsubq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vpaddq ymm22, ymm16, ymm18
	vpaddq ymm22, ymm22, ymm19
	vpsubq ymm22, ymm22, ymm17
	vmovdqu64 YMMWORD PTR [r11+5632], ymm20
	vmovdqu64 YMMWORD PTR [r11+4864], ymm21
	vmovdqu64 YMMWORD PTR [r11+5120], ymm22
	add r11, 32
	sub rcx, 1
	jne 222b
	lea r8, QWORD PTR [rdi+5632]
	lea r9, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+5632]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
223:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4608]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm19, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpxorq ymm21, ymm21, ymm21
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm22, ymm19, ymm20
	vpsubq ymm22, ymm22, ymm18
	vmovdqu64 YMMWORD PTR [r11+4608], ymm16
	vmovdqu64 YMMWORD PTR [r11+5376], ymm21
	vmovdqu64 YMMWORD PTR [r11+5888], ymm22
	add r11, 32
	sub rcx, 1
	jne 223b
	lea r8, QWORD PTR [rdi+5376]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5376]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
224:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm19, YMMWORD PTR [r11+1152]
	vpaddq ymm20, ymm19, ymm17
	vpaddq ymm20, ymm20, ymm18
	vmovdqu64 YMMWORD PTR [r11+1152], ymm16
	vmovdqu64 YMMWORD PTR [r11+5632], ymm20
	add r11, 32
	sub rcx, 1
	jne 224b
	lea r8, QWORD PTR [rdi+5632]
	lea r9, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+5632]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
225:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 YMMWORD PTR [r11+2752], ymm17
	vmovdqu64 YMMWORD PTR [r11+1920], ymm16
	add r11, 32
	sub rcx, 1
	jne 225b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
226:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 YMMWORD PTR [r11+2496], ymm16
	add r11, 32
	sub rcx, 1
	jne 226b
	lea r8, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
227:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+4096], ymm17
	add r11, 32
	sub rcx, 1
	jne 227b
	lea r8, QWORD PTR [rdi+4096]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+4096]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
228:
	vmovdqu64 ymm16, YMMWORD PTR [r11+896]
	vpxorq ymm17, ymm17, ymm17
	vpsllq ymm30, ymm16, 2
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+2496], ymm17
	add r11, 32
	sub rcx, 1
	jne 228b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
229:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 YMMWORD PTR [r11+896], ymm16
	add r11, 32
	sub rcx, 1
	jne 229b
	lea r8, QWORD PTR [rdi+5120]
	lea r9, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
230:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm18, YMMWORD PTR [r11+5120]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm20, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm21, YMMWORD PTR [r11+640]
	vpaddq ymm22, ymm20, ymm21
	vpsubq ymm22, ymm22, ymm18
	vpaddq ymm23, ymm18, ymm21
	vpsubq ymm23, ymm23, ymm19
	vpaddq ymm24, ymm16, ymm21
	vpsllq ymm30, ymm17, 1
	vpsubq ymm24, ymm24, ymm30
	vmovdqu64 YMMWORD PTR [r11+2752], ymm22
	vmovdqu64 YMMWORD PTR [r11+4096], ymm23
	vmovdqu64 YMMWORD PTR [r11+1920], ymm24
	add r11, 32
	sub rcx, 1
	jne 230b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
231:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm19, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpaddq ymm21, ymm19, ymm20
	vpsubq ymm21, ymm21, ymm17
	vpaddq ymm22, ymm18, ymm20
	vpsubq ymm22, ymm22, ymm17
	vmovdqu64 YMMWORD PTR [r11+2496], ymm16
	vmovdqu64 YMMWORD PTR [r11+4096], ymm21
	vmovdqu64 YMMWORD PTR [r11+5376], ymm22
	add r11, 32
	sub rcx, 1
	jne 231b
	lea r8, QWORD PTR [rdi+4096]
	lea r9, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+4096]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
232:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4096]
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	add r11, 32
	sub rcx, 1
	jne 232b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4096]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
233:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 YMMWORD PTR [r11+5376], ymm17
	vmovdqu64 YMMWORD PTR [r11+1920], ymm16
	add r11, 32
	sub rcx, 1
	jne 233b
	lea r8, QWORD PTR [rdi+4096]
	lea r9, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+5376]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
234:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5376]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+4096], ymm16
	vmovdqu64 YMMWORD PTR [r11+5632], ymm17
	add r11, 32
	sub rcx, 1
	jne 234b
	lea r8, QWORD PTR [rdi+5376]
	lea r9, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+5376]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
235:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4096]
	vpermq ymm18, ymm17, 177
	vpermq ymm19, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+5632], ymm18
	vmovdqu64 YMMWORD PTR [r11+5888], ymm19
	add r11, 32
	sub rcx, 1
	jne 235b
	lea r8, QWORD PTR [rdi+5632]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5632]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
236:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4096]
	vmovdqu64 YMMWORD PTR [r11+5376], ymm17
	vmovdqu64 YMMWORD PTR [r11+4096], ymm16
	add r11, 32
	sub rcx, 1
	jne 236b
	lea r8, QWORD PTR [rdi+5376]
	lea r9, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+5376]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
237:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+896]
	vmovdqu64 YMMWORD PTR [r11+5632], ymm17
	vmovdqu64 YMMWORD PTR [r11+896], ymm16
	add r11, 32
	sub rcx, 1
	jne 237b
	lea r8, QWORD PTR [rdi+5632]
	lea r9, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+5632]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
238:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 YMMWORD PTR [r11+4096], ymm17
	vmovdqu64 YMMWORD PTR [r11+1920], ymm16
	add r11, 32
	sub rcx, 1
	jne 238b
	lea r8, QWORD PTR [rdi+5632]
	lea r9, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4096]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
239:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2752]
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+5632], ymm18
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	vmovdqu64 YMMWORD PTR [r11+5376], ymm19
	add r11, 32
	sub rcx, 1
	jne 239b
	lea r8, QWORD PTR [rdi+5376]
	lea r9, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+5376]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
240:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vpxorq ymm18, ymm18, ymm18
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+1920], ymm16
	vmovdqu64 YMMWORD PTR [r11+4096], ymm18
	add r11, 32
	sub rcx, 1
	jne 240b
	lea r8, QWORD PTR [rdi+4096]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+4096]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
241:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5120]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpaddq ymm20, ymm17, ymm19
	vpsubq ymm20, ymm20, ymm18
	vmovdqu64 YMMWORD PTR [r11+2496], ymm16
	vmovdqu64 YMMWORD PTR [r11+5376], ymm20
	add r11, 32
	sub rcx, 1
	jne 241b
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+4096]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
242:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm18, YMMWORD PTR [r11+5120]
	vmovdqu64 ymm19, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vmovdqu64 YMMWORD PTR [r11+5632], ymm17
	vpaddq ymm22, ymm19, ymm20
	vpsubq ymm22, ymm22, ymm18
	vmovdqu64 YMMWORD PTR [r11+1920], ymm16
	vmovdqu64 YMMWORD PTR [r11+5376], ymm22
	add r11, 32
	sub rcx, 1
	jne 242b
	lea r8, QWORD PTR [rdi+5632]
	lea r9, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+5632]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
243:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpaddq ymm20, ymm18, ymm19
	vpsubq ymm20, ymm20, ymm17
	vmovdqu64 YMMWORD PTR [r11+5376], ymm16
	vmovdqu64 YMMWORD PTR [r11+4096], ymm20
	add r11, 32
	sub rcx, 1
	jne 243b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4096]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
244:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vmovdqu64 YMMWORD PTR [r11+5888], ymm17
	vpaddq ymm22, ymm19, ymm20
	vpsubq ymm22, ymm22, ymm18
	vmovdqu64 YMMWORD PTR [r11+2496], ymm16
	vmovdqu64 YMMWORD PTR [r11+5632], ymm22
	add r11, 32
	sub rcx, 1
	jne 244b
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
245:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5888]
	vmovdqu64 YMMWORD PTR [r11+5632], ymm16
	add r11, 32
	sub rcx, 1
	jne 245b
	lea r8, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+4096]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
246:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vpxorq ymm18, ymm18, ymm18
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	vmovdqu64 YMMWORD PTR [r11+5888], ymm18
	vmovdqu64 YMMWORD PTR [r11+6144], ymm19
	add r11, 32
	sub rcx, 1
	jne 246b
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+6144]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
247:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5888]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4352]
	vmovdqu64 YMMWORD PTR [r11+6144], ymm18
	vpxorq ymm20, ymm20, ymm20
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+4352], ymm16
	vmovdqu64 YMMWORD PTR [r11+4096], ymm20
	add r11, 32
	sub rcx, 1
	jne 247b
	lea r8, QWORD PTR [rdi+6144]
	lea r9, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+6144]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
248:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6144]
	vmovdqu64 YMMWORD PTR [r11+4096], ymm16
	add r11, 32
	sub rcx, 1
	jne 248b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
249:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5888]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vpxorq ymm18, ymm18, ymm18
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+6144], ymm16
	vmovdqu64 YMMWORD PTR [r11+6400], ymm18
	add r11, 32
	sub rcx, 1
	jne 249b
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+6400]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
250:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4352]
	vmovdqu64 YMMWORD PTR [r11+5888], ymm17
	vmovdqu64 YMMWORD PTR [r11+4352], ymm16
	add r11, 32
	sub rcx, 1
	jne 250b
	lea r8, QWORD PTR [rdi+1664]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
251:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vpxorq ymm18, ymm18, ymm18
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+6400], ymm16
	vmovdqu64 YMMWORD PTR [r11+5888], ymm18
	add r11, 32
	sub rcx, 1
	jne 251b
	lea r8, QWORD PTR [rdi+5120]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
252:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vpxorq ymm18, ymm18, ymm18
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	vmovdqu64 YMMWORD PTR [r11+5120], ymm18
	add r11, 32
	sub rcx, 1
	jne 252b
	lea r8, QWORD PTR [rdi+4864]
	lea r9, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
253:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4608]
	vmovdqu64 ymm19, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpaddq ymm21, ymm18, ymm20
	vpsubq ymm21, ymm21, ymm19
	vmovdqu64 YMMWORD PTR [r11+5120], ymm17
	vmovdqu64 YMMWORD PTR [r11+1920], ymm16
	vmovdqu64 YMMWORD PTR [r11+4864], ymm21
	add r11, 32
	sub rcx, 1
	jne 253b
	lea r8, QWORD PTR [rdi+4864]
	lea r9, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4864]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
254:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4864]
	vmovdqu64 YMMWORD PTR [r11+3008], ymm16
	add r11, 32
	sub rcx, 1
	jne 254b
	lea r8, QWORD PTR [rdi+4864]
	lea rdx, QWORD PTR [rdi+4864]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
255:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm19, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpaddq ymm21, ymm16, ymm20
	vpsubq ymm21, ymm21, ymm18
	vpsllq ymm30, ymm19, 1
	vpsubq ymm21, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+5888], ymm17
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vpsubq ymm23, ymm23, ymm19
	vmovdqu64 YMMWORD PTR [r11+5120], ymm21
	vmovdqu64 YMMWORD PTR [r11+3008], ymm23
	add r11, 32
	sub rcx, 1
	jne 255b
	lea r8, QWORD PTR [rdi+5120]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5120]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
256:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5120]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6144]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4608]
	vmovdqu64 ymm19, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpaddq ymm21, ymm19, ymm20
	vpsubq ymm21, ymm21, ymm18
	vpaddq ymm22, ymm16, ymm20
	vpsubq ymm22, ymm22, ymm17
	vmovdqu64 YMMWORD PTR [r11+4864], ymm21
	vmovdqu64 YMMWORD PTR [r11+5888], ymm22
	add r11, 32
	sub rcx, 1
	jne 256b
	lea r8, QWORD PTR [rdi+4864]
	lea r9, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+4864]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
257:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4864]
	vmovdqu64 YMMWORD PTR [r11+4608], ymm16
	add r11, 32
	sub rcx, 1
	jne 257b
	lea r8, QWORD PTR [rdi+4864]
	lea rdx, QWORD PTR [rdi+4864]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
258:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4864]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpaddq ymm20, ymm16, ymm19
	vpsubq ymm20, ymm20, ymm17
	vpsllq ymm30, ymm18, 1
	vpsubq ymm20, ymm20, ymm30
	vpaddq ymm21, ymm16, ymm19
	vpsubq ymm21, ymm21, ymm17
	vpsubq ymm21, ymm21, ymm18
	vmovdqu64 YMMWORD PTR [r11+5120], ymm20
	vmovdqu64 YMMWORD PTR [r11+2752], ymm21
	add r11, 32
	sub rcx, 1
	jne 258b
	lea r8, QWORD PTR [rdi+5120]
	lea r9, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+5120]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
259:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5120]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6400]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm19, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpaddq ymm21, ymm18, ymm19
	vpaddq ymm22, ymm16, ymm20
	vpsubq ymm22, ymm22, ymm17
	vmovdqu64 YMMWORD PTR [r11+4864], ymm21
	vmovdqu64 YMMWORD PTR [r11+6656], ymm22
	add r11, 32
	sub rcx, 1
	jne 259b
	lea r8, QWORD PTR [rdi+4864]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+4864]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
260:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4864]
	vmovdqu64 YMMWORD PTR [r11+4608], ymm16
	add r11, 32
	sub rcx, 1
	jne 260b
	lea r8, QWORD PTR [rdi+4864]
	lea rdx, QWORD PTR [rdi+5120]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
261:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5120]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpaddq ymm20, ymm16, ymm19
	vpsubq ymm20, ymm20, ymm17
	vpsllq ymm30, ymm18, 1
	vpsubq ymm20, ymm20, ymm30
	vpaddq ymm21, ymm16, ymm19
	vpsubq ymm21, ymm21, ymm17
	vpsubq ymm21, ymm21, ymm18
	vmovdqu64 YMMWORD PTR [r11+5376], ymm20
	vmovdqu64 YMMWORD PTR [r11+4864], ymm21
	add r11, 32
	sub rcx, 1
	jne 261b
	lea r8, QWORD PTR [rdi+5376]
	lea r9, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+5376]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
262:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6400]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm19, YMMWORD PTR [r11+2240]
	vpaddq ymm20, ymm18, ymm19
	vpaddq ymm21, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+5120], ymm20
	vmovdqu64 YMMWORD PTR [r11+6912], ymm21
	add r11, 32
	sub rcx, 1
	jne 262b
	lea r8, QWORD PTR [rdi+5120]
	lea r9, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+5120]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
263:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5120]
	vmovdqu64 YMMWORD PTR [r11+4608], ymm16
	add r11, 32
	sub rcx, 1
	jne 263b
	lea r8, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+5376]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
264:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpaddq ymm20, ymm16, ymm19
	vpsubq ymm20, ymm20, ymm17
	vpsllq ymm30, ymm18, 1
	vpsubq ymm20, ymm20, ymm30
	vpaddq ymm21, ymm16, ymm19
	vpsubq ymm21, ymm21, ymm17
	vpsubq ymm21, ymm21, ymm18
	vmovdqu64 YMMWORD PTR [r11+7168], ymm20
	vmovdqu64 YMMWORD PTR [r11+5120], ymm21
	add r11, 32
	sub rcx, 1
	jne 264b
	lea r8, QWORD PTR [rdi+7168]
	lea r9, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+7168]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
265:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7168]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6144]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm19, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpaddq ymm21, ymm18, ymm20
	vpsubq ymm21, ymm21, ymm19
	vpaddq ymm22, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+5376], ymm21
	vmovdqu64 YMMWORD PTR [r11+2240], ymm22
	add r11, 32
	sub rcx, 1
	jne 265b
	lea r8, QWORD PTR [rdi+5376]
	lea r9, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+5376]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
266:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5376]
	vmovdqu64 YMMWORD PTR [r11+4608], ymm16
	add r11, 32
	sub rcx, 1
	jne 266b
	lea r8, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+5632]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
267:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpaddq ymm20, ymm16, ymm19
	vpsubq ymm20, ymm20, ymm17
	vpsllq ymm30, ymm18, 1
	vpsubq ymm20, ymm20, ymm30
	vpaddq ymm21, ymm16, ymm19
	vpsubq ymm21, ymm21, ymm17
	vpsubq ymm21, ymm21, ymm18
	vmovdqu64 YMMWORD PTR [r11+7168], ymm20
	vmovdqu64 YMMWORD PTR [r11+5376], ymm21
	add r11, 32
	sub rcx, 1
	jne 267b
	lea r8, QWORD PTR [rdi+7168]
	lea r9, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+7168]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
268:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7168]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6144]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm19, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpaddq ymm21, ymm18, ymm20
	vpsubq ymm21, ymm21, ymm19
	vpaddq ymm22, ymm16, ymm20
	vpsubq ymm22, ymm22, ymm17
	vmovdqu64 YMMWORD PTR [r11+4608], ymm21
	vmovdqu64 YMMWORD PTR [r11+1152], ymm22
	add r11, 32
	sub rcx, 1
	jne 268b
	lea r8, QWORD PTR [rdi+4608]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+4608]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
269:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4608]
	vmovdqu64 YMMWORD PTR [r11+1664], ymm16
	add r11, 32
	sub rcx, 1
	jne 269b
	lea r8, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
270:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm19, YMMWORD PTR [r11+4352]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpaddq ymm21, ymm16, ymm20
	vpsubq ymm21, ymm21, ymm18
	vpsllq ymm30, ymm19, 1
	vpsubq ymm21, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+5632], ymm17
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vpsubq ymm23, ymm23, ymm19
	vmovdqu64 YMMWORD PTR [r11+4608], ymm21
	vmovdqu64 YMMWORD PTR [r11+1664], ymm23
	add r11, 32
	sub rcx, 1
	jne 270b
	lea r8, QWORD PTR [rdi+4608]
	lea r9, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+4608]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
271:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4608]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6400]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vpaddq ymm19, ymm16, ymm18
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+1920], ymm19
	add r11, 32
	sub rcx, 1
	jne 271b
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
272:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 YMMWORD PTR [r11+4608], ymm16
	add r11, 32
	sub rcx, 1
	jne 272b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
273:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4864]
	vmovdqu64 YMMWORD PTR [r11+2752], ymm17
	vmovdqu64 YMMWORD PTR [r11+4864], ymm16
	add r11, 32
	sub rcx, 1
	jne 273b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
274:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5120]
	vmovdqu64 YMMWORD PTR [r11+2496], ymm17
	vmovdqu64 YMMWORD PTR [r11+5120], ymm16
	add r11, 32
	sub rcx, 1
	jne 274b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
275:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5376]
	vmovdqu64 YMMWORD PTR [r11+2752], ymm17
	vmovdqu64 YMMWORD PTR [r11+5376], ymm16
	add r11, 32
	sub rcx, 1
	jne 275b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
276:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 YMMWORD PTR [r11+5632], ymm16
	add r11, 32
	sub rcx, 1
	jne 276b
	lea r8, QWORD PTR [rdi+1664]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+1664]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
277:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5888]
	vmovdqu64 YMMWORD PTR [r11+2496], ymm17
	vmovdqu64 YMMWORD PTR [r11+5888], ymm16
	add r11, 32
	sub rcx, 1
	jne 277b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
278:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6656]
	vmovdqu64 YMMWORD PTR [r11+1664], ymm17
	vmovdqu64 YMMWORD PTR [r11+6656], ymm16
	add r11, 32
	sub rcx, 1
	jne 278b
	lea r8, QWORD PTR [rdi+1664]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+1664]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
279:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6912]
	vmovdqu64 YMMWORD PTR [r11+2496], ymm17
	vmovdqu64 YMMWORD PTR [r11+6912], ymm16
	add r11, 32
	sub rcx, 1
	jne 279b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
280:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 YMMWORD PTR [r11+7168], ymm16
	add r11, 32
	sub rcx, 1
	jne 280b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+1664]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
281:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1664]
	vmovdqu64 YMMWORD PTR [r11+7424], ymm16
	add r11, 32
	sub rcx, 1
	jne 281b
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+1152]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
282:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1152]
	vmovdqu64 YMMWORD PTR [r11+7680], ymm16
	add r11, 32
	sub rcx, 1
	jne 282b
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+1152]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
283:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1152]
	vmovdqu64 YMMWORD PTR [r11+7936], ymm16
	add r11, 32
	sub rcx, 1
	jne 283b
	mov rax, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3296], rax
	mov rax, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3304], rax
	mov rax, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3312], rax
	mov rax, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3320], rax
	call {vg_p384_group_ifma}
	mov eax, 3
	kmovw k6, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
	vpxorq ymm0, ymm0, ymm0
	vpaddq ymm0 {k2}, ymm0, QWORD PTR [rdi+1944]{1to4}
	vpaddq ymm0 {k3}, ymm0, QWORD PTR [rdi+1688]{1to4}
	vpermq ymm8, ymm0, 160
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
	vpxorq ymm1, ymm1, ymm1
	vpaddq ymm1 {k2}, ymm1, QWORD PTR [rdi+1976]{1to4}
	vpaddq ymm1 {k3}, ymm1, QWORD PTR [rdi+1720]{1to4}
	vpermq ymm9, ymm1, 160
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
	vpxorq ymm2, ymm2, ymm2
	vpaddq ymm2 {k2}, ymm2, QWORD PTR [rdi+2008]{1to4}
	vpaddq ymm2 {k3}, ymm2, QWORD PTR [rdi+1752]{1to4}
	vpermq ymm10, ymm2, 160
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
	vpxorq ymm3, ymm3, ymm3
	vpaddq ymm3 {k2}, ymm3, QWORD PTR [rdi+2040]{1to4}
	vpaddq ymm3 {k3}, ymm3, QWORD PTR [rdi+1784]{1to4}
	vpermq ymm11, ymm3, 160
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
	vpxorq ymm4, ymm4, ymm4
	vpaddq ymm4 {k2}, ymm4, QWORD PTR [rdi+2072]{1to4}
	vpaddq ymm4 {k3}, ymm4, QWORD PTR [rdi+1816]{1to4}
	vpermq ymm12, ymm4, 160
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
	vpxorq ymm5, ymm5, ymm5
	vpaddq ymm5 {k2}, ymm5, QWORD PTR [rdi+2104]{1to4}
	vpaddq ymm5 {k3}, ymm5, QWORD PTR [rdi+1848]{1to4}
	vpermq ymm13, ymm5, 160
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
	vpxorq ymm6, ymm6, ymm6
	vpaddq ymm6 {k2}, ymm6, QWORD PTR [rdi+2136]{1to4}
	vpaddq ymm6 {k3}, ymm6, QWORD PTR [rdi+1880]{1to4}
	vpermq ymm14, ymm6, 160
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
	vpxorq ymm7, ymm7, ymm7
	vpaddq ymm7 {k2}, ymm7, QWORD PTR [rdi+2168]{1to4}
	vpaddq ymm7 {k3}, ymm7, QWORD PTR [rdi+1912]{1to4}
	vpermq ymm15, ymm7, 160
	call {vg_p384_mulni_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
	vpermq ymm8, ymm0, 0
	vpaddq ymm8 {k4}, ymm8, QWORD PTR [rdi+1176]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [rdi+1176]{1to4}
	vpermq ymm30, ymm0, 36
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k4}, ymm19, ymm17
	vpermq ymm30, ymm0, 196
	vpsubq ymm19 {k4}, ymm19, ymm30
	vmovdqa64 ymm0, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
	vpermq ymm9, ymm1, 0
	vpaddq ymm9 {k4}, ymm9, QWORD PTR [rdi+1208]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [rdi+1208]{1to4}
	vpermq ymm30, ymm1, 36
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k4}, ymm19, ymm17
	vpermq ymm30, ymm1, 196
	vpsubq ymm19 {k4}, ymm19, ymm30
	vmovdqa64 ymm1, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
	vpermq ymm10, ymm2, 0
	vpaddq ymm10 {k4}, ymm10, QWORD PTR [rdi+1240]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [rdi+1240]{1to4}
	vpermq ymm30, ymm2, 36
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k4}, ymm19, ymm17
	vpermq ymm30, ymm2, 196
	vpsubq ymm19 {k4}, ymm19, ymm30
	vmovdqa64 ymm2, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
	vpermq ymm11, ymm3, 0
	vpaddq ymm11 {k4}, ymm11, QWORD PTR [rdi+1272]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [rdi+1272]{1to4}
	vpermq ymm30, ymm3, 36
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k4}, ymm19, ymm17
	vpermq ymm30, ymm3, 196
	vpsubq ymm19 {k4}, ymm19, ymm30
	vmovdqa64 ymm3, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
	vpermq ymm12, ymm4, 0
	vpaddq ymm12 {k4}, ymm12, QWORD PTR [rdi+1304]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [rdi+1304]{1to4}
	vpermq ymm30, ymm4, 36
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k4}, ymm19, ymm17
	vpermq ymm30, ymm4, 196
	vpsubq ymm19 {k4}, ymm19, ymm30
	vmovdqa64 ymm4, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
	vpermq ymm13, ymm5, 0
	vpaddq ymm13 {k4}, ymm13, QWORD PTR [rdi+1336]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [rdi+1336]{1to4}
	vpermq ymm30, ymm5, 36
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k4}, ymm19, ymm17
	vpermq ymm30, ymm5, 196
	vpsubq ymm19 {k4}, ymm19, ymm30
	vmovdqa64 ymm5, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
	vpermq ymm14, ymm6, 0
	vpaddq ymm14 {k4}, ymm14, QWORD PTR [rdi+1368]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [rdi+1368]{1to4}
	vpermq ymm30, ymm6, 36
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k4}, ymm19, ymm17
	vpermq ymm30, ymm6, 196
	vpsubq ymm19 {k4}, ymm19, ymm30
	vmovdqa64 ymm6, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
	vpermq ymm15, ymm7, 0
	vpaddq ymm15 {k4}, ymm15, QWORD PTR [rdi+1400]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [rdi+1400]{1to4}
	vpermq ymm30, ymm7, 36
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k4}, ymm19, ymm17
	vpermq ymm30, ymm7, 196
	vpsubq ymm19 {k4}, ymm19, ymm30
	vmovdqa64 ymm7, ymm19
	call {vg_p384_mulni_ifma}
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm0, 230
	vpaddq ymm8 {k2}, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm0, 231
	vpaddq ymm18 {k2}, ymm18, ymm30
	vmovdqa64 ymm0, ymm18
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm1, 230
	vpaddq ymm9 {k2}, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm1, 231
	vpaddq ymm18 {k2}, ymm18, ymm30
	vmovdqa64 ymm1, ymm18
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm2, 230
	vpaddq ymm10 {k2}, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm2, 231
	vpaddq ymm18 {k2}, ymm18, ymm30
	vmovdqa64 ymm2, ymm18
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm3, 230
	vpaddq ymm11 {k2}, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm3, 231
	vpaddq ymm18 {k2}, ymm18, ymm30
	vmovdqa64 ymm3, ymm18
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm4, 230
	vpaddq ymm12 {k2}, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm4, 231
	vpaddq ymm18 {k2}, ymm18, ymm30
	vmovdqa64 ymm4, ymm18
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm5, 230
	vpaddq ymm13 {k2}, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm5, 231
	vpaddq ymm18 {k2}, ymm18, ymm30
	vmovdqa64 ymm5, ymm18
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm6, 230
	vpaddq ymm14 {k2}, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm6, 231
	vpaddq ymm18 {k2}, ymm18, ymm30
	vmovdqa64 ymm6, ymm18
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm7, 230
	vpaddq ymm15 {k2}, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm7, 231
	vpaddq ymm18 {k2}, ymm18, ymm30
	vmovdqa64 ymm7, ymm18
	call {vg_p384_mulni_ifma}
	mov eax, 3
	kmovw k6, eax
	mov eax, 13
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+896]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [rdi+1944]{1to4}
	vpermq ymm30, ymm0, 36
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18 {k5}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [rdi+1944]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm18
	vmovdqu64 YMMWORD PTR [rdi+896], ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+928]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [rdi+1976]{1to4}
	vpermq ymm30, ymm1, 36
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18 {k5}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [rdi+1976]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm18
	vmovdqu64 YMMWORD PTR [rdi+928], ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+960]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [rdi+2008]{1to4}
	vpermq ymm30, ymm2, 36
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18 {k5}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [rdi+2008]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm18
	vmovdqu64 YMMWORD PTR [rdi+960], ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+992]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [rdi+2040]{1to4}
	vpermq ymm30, ymm3, 36
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18 {k5}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [rdi+2040]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm18
	vmovdqu64 YMMWORD PTR [rdi+992], ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1024]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [rdi+2072]{1to4}
	vpermq ymm30, ymm4, 36
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18 {k5}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [rdi+2072]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm18
	vmovdqu64 YMMWORD PTR [rdi+1024], ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1056]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [rdi+2104]{1to4}
	vpermq ymm30, ymm5, 36
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18 {k5}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [rdi+2104]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm18
	vmovdqu64 YMMWORD PTR [rdi+1056], ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1088]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [rdi+2136]{1to4}
	vpermq ymm30, ymm6, 36
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18 {k5}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [rdi+2136]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm18
	vmovdqu64 YMMWORD PTR [rdi+1088], ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1120]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [rdi+2168]{1to4}
	vpermq ymm30, ymm7, 36
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18 {k5}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [rdi+2168]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm18
	vmovdqu64 YMMWORD PTR [rdi+1120], ymm19
	call {vg_p384_chain_win2_ifma}
	call {vg_p384_chain_win1_ifma}
	call {vg_p384_chain_win0_ifma}
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+3296], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+3304], rax
	mov rax, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3312], rax
	mov rax, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3320], rax
	call {vg_p384_group_ifma}
	call {vg_p384_chain_win_ifma}
	call {vg_p384_chain_win2_ifma}
	call {vg_p384_chain_win1_ifma}
	call {vg_p384_chain_win0_ifma}
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+3296], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+3304], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+3312], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+3320], rax
	call {vg_p384_group_ifma}
	call {vg_p384_chain_win_ifma}
	call {vg_p384_chain_win2_ifma}
	call {vg_p384_chain_win1_ifma}
	call {vg_p384_chain_win0_ifma}
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+3296], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+3304], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+3312], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+3320], rax
	call {vg_p384_group_ifma}
	call {vg_p384_chain_win_ifma}
	call {vg_p384_chain_win2_ifma}
	call {vg_p384_chain_win1_ifma}
	call {vg_p384_chain_win0_ifma}
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+3296], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+3304], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+3312], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+3320], rax
	call {vg_p384_group_ifma}
	call {vg_p384_chain_win_ifma}
	call {vg_p384_chain_win2_ifma}
	call {vg_p384_chain_win1_ifma}
	call {vg_p384_chain_win0_ifma}
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+3296], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+3304], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+3312], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+3320], rax
	call {vg_p384_group_ifma}
	call {vg_p384_chain_win_ifma}
	call {vg_p384_chain_win2_ifma}
	call {vg_p384_chain_win1_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+1920]
	vpermq ymm19, ymm16, 36
	vpermq ymm20, ymm17, 36
	vpermq ymm21, ymm18, 36
	vmovdqu64 YMMWORD PTR [rdi+1152], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm20
	vmovdqu64 YMMWORD PTR [rdi+1920], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+1952]
	vpermq ymm19, ymm16, 36
	vpermq ymm20, ymm17, 36
	vpermq ymm21, ymm18, 36
	vmovdqu64 YMMWORD PTR [rdi+1184], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm20
	vmovdqu64 YMMWORD PTR [rdi+1952], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+1984]
	vpermq ymm19, ymm16, 36
	vpermq ymm20, ymm17, 36
	vpermq ymm21, ymm18, 36
	vmovdqu64 YMMWORD PTR [rdi+1216], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm20
	vmovdqu64 YMMWORD PTR [rdi+1984], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2016]
	vpermq ymm19, ymm16, 36
	vpermq ymm20, ymm17, 36
	vpermq ymm21, ymm18, 36
	vmovdqu64 YMMWORD PTR [rdi+1248], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm20
	vmovdqu64 YMMWORD PTR [rdi+2016], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2048]
	vpermq ymm19, ymm16, 36
	vpermq ymm20, ymm17, 36
	vpermq ymm21, ymm18, 36
	vmovdqu64 YMMWORD PTR [rdi+1280], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm20
	vmovdqu64 YMMWORD PTR [rdi+2048], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2080]
	vpermq ymm19, ymm16, 36
	vpermq ymm20, ymm17, 36
	vpermq ymm21, ymm18, 36
	vmovdqu64 YMMWORD PTR [rdi+1312], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm20
	vmovdqu64 YMMWORD PTR [rdi+2080], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2112]
	vpermq ymm19, ymm16, 36
	vpermq ymm20, ymm17, 36
	vpermq ymm21, ymm18, 36
	vmovdqu64 YMMWORD PTR [rdi+1344], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm20
	vmovdqu64 YMMWORD PTR [rdi+2112], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2144]
	vpermq ymm19, ymm16, 36
	vpermq ymm20, ymm17, 36
	vpermq ymm21, ymm18, 36
	vmovdqu64 YMMWORD PTR [rdi+1376], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm20
	vmovdqu64 YMMWORD PTR [rdi+2144], ymm21
	movabs rax, 99812821467343
	mov QWORD PTR [rdi+4096], rax
	mov eax, 3
	mov QWORD PTR [rdi+4104], rax
	movabs rax, 281470681743361
	mov QWORD PTR [rdi+4112], rax
	xor eax, eax
	mov QWORD PTR [rdi+4120], rax
	movabs rax, 174326092890001
	mov QWORD PTR [rdi+4128], rax
	xor eax, eax
	mov QWORD PTR [rdi+4136], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+4144], rax
	xor eax, eax
	mov QWORD PTR [rdi+4152], rax
	movabs rax, 165005446261930
	mov QWORD PTR [rdi+4160], rax
	xor eax, eax
	mov QWORD PTR [rdi+4168], rax
	movabs rax, 4294967296
	mov QWORD PTR [rdi+4176], rax
	xor eax, eax
	mov QWORD PTR [rdi+4184], rax
	movabs rax, 10153733517370
	mov QWORD PTR [rdi+4192], rax
	xor eax, eax
	mov QWORD PTR [rdi+4200], rax
	mov QWORD PTR [rdi+4208], rax
	mov QWORD PTR [rdi+4216], rax
	movabs rax, 234526613947190
	mov QWORD PTR [rdi+4224], rax
	xor eax, eax
	mov QWORD PTR [rdi+4232], rax
	mov QWORD PTR [rdi+4240], rax
	mov QWORD PTR [rdi+4248], rax
	movabs rax, 189015190620248
	mov QWORD PTR [rdi+4256], rax
	xor eax, eax
	mov QWORD PTR [rdi+4264], rax
	mov QWORD PTR [rdi+4272], rax
	mov QWORD PTR [rdi+4280], rax
	movabs rax, 201957040590915
	mov QWORD PTR [rdi+4288], rax
	xor eax, eax
	mov QWORD PTR [rdi+4296], rax
	mov QWORD PTR [rdi+4304], rax
	mov QWORD PTR [rdi+4312], rax
	movabs rax, 28121549481660
	mov QWORD PTR [rdi+4320], rax
	xor eax, eax
	mov QWORD PTR [rdi+4328], rax
	mov QWORD PTR [rdi+4336], rax
	mov QWORD PTR [rdi+4344], rax
	mov eax, 7
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
284:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3776]
	vpermq ymm17, ymm16, 189
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm16, 205
	vpaddq ymm18 {k6}, ymm18, ymm30
	vpaddq ymm18 {k5}, ymm18, QWORD PTR [r11+904]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2496], ymm17
	vmovdqu64 YMMWORD PTR [r11+2240], ymm18
	add r11, 32
	sub rcx, 1
	jne 284b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
285:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3776]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+2496]{1to4}
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+3800]{1to4}
	vpaddq ymm20 {k5}, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm17
	vpermq ymm30, ymm16, 196
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm19
	vpaddq ymm21 {k5}, ymm21, ymm18
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+2752], ymm20
	vmovdqu64 YMMWORD PTR [r11+3008], ymm21
	add r11, 32
	sub rcx, 1
	jne 285b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	mov eax, 6
	kmovw k6, eax
	mov eax, 9
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
286:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3520]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm17, 229
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [r11+3800]{1to4}
	vpaddq ymm19 {k4}, ymm19, ymm16
	vpermq ymm30, ymm16, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k4}, ymm19, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+2248]{1to4}
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+2768]{1to4}
	vpermq ymm30, ymm16, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k5}, ymm20, QWORD PTR [r11+3784]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm20 {k2}, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+2496], ymm16
	vmovdqu64 YMMWORD PTR [r11+3008], ymm19
	vmovdqu64 YMMWORD PTR [r11+384], ymm20
	add r11, 32
	sub rcx, 1
	jne 286b
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+384]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	mov eax, 6
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
287:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3520]
	vpermq ymm19, ymm16, 226
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+2248]{1to4}
	vpsllq ymm30, ymm18, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm16, 224
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm16
	vpaddq ymm20 {k5}, ymm20, QWORD PTR [r11+2512]{1to4}
	vpermq ymm30, ymm17, 100
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k5}, ymm20, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm20 {k2}, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	vmovdqu64 YMMWORD PTR [r11+3776], ymm19
	vmovdqu64 YMMWORD PTR [r11+384], ymm20
	add r11, 32
	sub rcx, 1
	jne 287b
	lea r8, QWORD PTR [rdi+3776]
	lea r9, QWORD PTR [rdi+384]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mulmm_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 7
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
288:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3776]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm19, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm20, YMMWORD PTR [r11+3520]
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+2752]{1to4}
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+2760]{1to4}
	vpaddq ymm21 {k3}, ymm21, ymm16
	vmovdqa64 ymm30, ymm20
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k5}, ymm21, ymm19
	vpermq ymm30, ymm16, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k3}, ymm21, ymm30
	vpxorq ymm22, ymm22, ymm22
	vpermq ymm30, ymm16, 229
	vpaddq ymm22 {k7}, ymm22, ymm30
	vmovdqa64 ymm30, ymm20
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22 {k2}, ymm22, ymm30
	vpaddq ymm22 {k3}, ymm22, ymm20
	vpaddq ymm22 {k5}, ymm22, ymm18
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm22 {k2}, ymm22, ymm30
	vpsubq ymm22 {k3}, ymm22, QWORD PTR [r11+3776]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+3008], ymm21
	vmovdqu64 YMMWORD PTR [r11+384], ymm22
	add r11, 32
	sub rcx, 1
	jne 288b
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+384]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	mov eax, 9
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
289:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3520]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm17, 230
	vpaddq ymm19 {k6}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, QWORD PTR [r11+3024]{1to4}
	vpermq ymm30, ymm16, 212
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+2256]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+2248]{1to4}
	vpermq ymm30, ymm16, 36
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+3024]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpsllq ymm30, ymm18, 1
	vpaddq ymm20 {k4}, ymm20, ymm30
	vpermq ymm30, ymm17, 196
	vpsllq ymm30, ymm30, 1
	vpsubq ymm20 {k4}, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+2496], ymm16
	vmovdqu64 YMMWORD PTR [r11+3776], ymm19
	vmovdqu64 YMMWORD PTR [r11+2752], ymm20
	add r11, 32
	sub rcx, 1
	jne 289b
	lea r8, QWORD PTR [rdi+3776]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mulmm_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
290:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3776]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vmovdqu64 ymm20, YMMWORD PTR [r11+3520]
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+3776]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [r11+2512]{1to4}
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [r11+2248]{1to4}
	vpsllq ymm30, ymm20, 1
	vpaddq ymm22 {k2}, ymm22, ymm30
	vpermq ymm30, ymm16, 196
	vpaddq ymm22 {k7}, ymm22, ymm30
	vpaddq ymm22 {k4}, ymm22, ymm19
	vpsllq ymm30, ymm18, 1
	vpsubq ymm22 {k2}, ymm22, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm22 {k4}, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	vmovdqu64 YMMWORD PTR [r11+3008], ymm21
	vmovdqu64 YMMWORD PTR [r11+384], ymm22
	add r11, 32
	sub rcx, 1
	jne 290b
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+384]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	mov eax, 14
	kmovw k6, eax
	mov eax, 9
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
291:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3520]
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm17, 229
	vpaddq ymm20 {k7}, ymm20, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+2512]{1to4}
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k4}, ymm20, ymm16
	vpermq ymm30, ymm16, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k4}, ymm20, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm20 {k2}, ymm20, ymm30
	vpermq ymm21, ymm20, 168
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+3776], ymm20
	vmovdqu64 YMMWORD PTR [r11+384], ymm21
	add r11, 32
	sub rcx, 1
	jne 291b
	lea r8, QWORD PTR [rdi+3776]
	lea r9, QWORD PTR [rdi+384]
	call {vg_p384_mulmr_ifma}
	mov eax, 14
	kmovw k6, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3520]
	vpxorq ymm8, ymm8, ymm8
	vpaddq ymm8 {k2}, ymm8, QWORD PTR [rdi+2760]{1to4}
	vpsllq ymm30, ymm17, 1
	vpaddq ymm8 {k2}, ymm8, ymm30
	vpermq ymm30, ymm0, 224
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpaddq ymm8 {k3}, ymm8, ymm0
	vpsllq ymm30, ymm16, 1
	vpsubq ymm8 {k2}, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vpermq ymm20, ymm8, 230
	vmovdqa64 ymm0, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3552]
	vpxorq ymm9, ymm9, ymm9
	vpaddq ymm9 {k2}, ymm9, QWORD PTR [rdi+2792]{1to4}
	vpsllq ymm30, ymm17, 1
	vpaddq ymm9 {k2}, ymm9, ymm30
	vpermq ymm30, ymm1, 224
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpaddq ymm9 {k3}, ymm9, ymm1
	vpsllq ymm30, ymm16, 1
	vpsubq ymm9 {k2}, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vpermq ymm20, ymm9, 230
	vmovdqa64 ymm1, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3584]
	vpxorq ymm10, ymm10, ymm10
	vpaddq ymm10 {k2}, ymm10, QWORD PTR [rdi+2824]{1to4}
	vpsllq ymm30, ymm17, 1
	vpaddq ymm10 {k2}, ymm10, ymm30
	vpermq ymm30, ymm2, 224
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpaddq ymm10 {k3}, ymm10, ymm2
	vpsllq ymm30, ymm16, 1
	vpsubq ymm10 {k2}, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vpermq ymm20, ymm10, 230
	vmovdqa64 ymm2, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3616]
	vpxorq ymm11, ymm11, ymm11
	vpaddq ymm11 {k2}, ymm11, QWORD PTR [rdi+2856]{1to4}
	vpsllq ymm30, ymm17, 1
	vpaddq ymm11 {k2}, ymm11, ymm30
	vpermq ymm30, ymm3, 224
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpaddq ymm11 {k3}, ymm11, ymm3
	vpsllq ymm30, ymm16, 1
	vpsubq ymm11 {k2}, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vpermq ymm20, ymm11, 230
	vmovdqa64 ymm3, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3648]
	vpxorq ymm12, ymm12, ymm12
	vpaddq ymm12 {k2}, ymm12, QWORD PTR [rdi+2888]{1to4}
	vpsllq ymm30, ymm17, 1
	vpaddq ymm12 {k2}, ymm12, ymm30
	vpermq ymm30, ymm4, 224
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpaddq ymm12 {k3}, ymm12, ymm4
	vpsllq ymm30, ymm16, 1
	vpsubq ymm12 {k2}, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vpermq ymm20, ymm12, 230
	vmovdqa64 ymm4, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3680]
	vpxorq ymm13, ymm13, ymm13
	vpaddq ymm13 {k2}, ymm13, QWORD PTR [rdi+2920]{1to4}
	vpsllq ymm30, ymm17, 1
	vpaddq ymm13 {k2}, ymm13, ymm30
	vpermq ymm30, ymm5, 224
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpaddq ymm13 {k3}, ymm13, ymm5
	vpsllq ymm30, ymm16, 1
	vpsubq ymm13 {k2}, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vpermq ymm20, ymm13, 230
	vmovdqa64 ymm5, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3712]
	vpxorq ymm14, ymm14, ymm14
	vpaddq ymm14 {k2}, ymm14, QWORD PTR [rdi+2952]{1to4}
	vpsllq ymm30, ymm17, 1
	vpaddq ymm14 {k2}, ymm14, ymm30
	vpermq ymm30, ymm6, 224
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpaddq ymm14 {k3}, ymm14, ymm6
	vpsllq ymm30, ymm16, 1
	vpsubq ymm14 {k2}, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vpermq ymm20, ymm14, 230
	vmovdqa64 ymm6, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3744]
	vpxorq ymm15, ymm15, ymm15
	vpaddq ymm15 {k2}, ymm15, QWORD PTR [rdi+2984]{1to4}
	vpsllq ymm30, ymm17, 1
	vpaddq ymm15 {k2}, ymm15, ymm30
	vpermq ymm30, ymm7, 224
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpaddq ymm15 {k3}, ymm15, ymm7
	vpsllq ymm30, ymm16, 1
	vpsubq ymm15 {k2}, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vpermq ymm20, ymm15, 230
	vmovdqa64 ymm7, ymm20
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulrm_ifma}
	mov eax, 6
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
292:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm19, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm20, YMMWORD PTR [r11+3520]
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm17
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+3016]{1to4}
	vpermq ymm30, ymm16, 244
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpsllq ymm30, ymm20, 1
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k5}, ymm21, ymm18
	vpermq ymm30, ymm16, 224
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k3}, ymm21, ymm30
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [r11+2760]{1to4}
	vmovdqa64 ymm30, ymm20
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22 {k2}, ymm22, ymm30
	vpaddq ymm22 {k6}, ymm22, QWORD PTR [r11+3032]{1to4}
	vpaddq ymm22 {k5}, ymm22, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm22 {k2}, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+3776], ymm21
	vmovdqu64 YMMWORD PTR [r11+384], ymm22
	add r11, 32
	sub rcx, 1
	jne 292b
	lea r8, QWORD PTR [rdi+3776]
	lea r9, QWORD PTR [rdi+384]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mulmm_ifma}
	mov eax, 10
	kmovw k6, eax
	mov eax, 9
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
293:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3776]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm19, YMMWORD PTR [r11+1664]
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm16, 97
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+2256]{1to4}
	vpermq ymm30, ymm16, 36
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k5}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 231
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+1688]{1to4}
	vpermq ymm30, ymm18, 244
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	vmovdqu64 YMMWORD PTR [r11+384], ymm20
	vmovdqu64 YMMWORD PTR [r11+3008], ymm21
	add r11, 32
	sub rcx, 1
	jne 293b
	lea r8, QWORD PTR [rdi+384]
	lea r9, QWORD PTR [rdi+3008]
	call {vg_p384_mulmr_ifma}
	mov eax, 3
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2496]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4096]
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm16, 231
	vpsllq ymm30, ymm30, 1
	vpaddq ymm8 {k2}, ymm8, ymm30
	vpermq ymm30, ymm17, 239
	vpsllq ymm30, ymm30, 1
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpaddq ymm8 {k3}, ymm8, QWORD PTR [rdi+1688]{1to4}
	vpermq ymm30, ymm0, 36
	vpaddq ymm8 {k7}, ymm8, ymm30
	vpermq ymm30, ymm0, 164
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm8 {k5}, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vpxorq ymm0, ymm0, ymm0
	vpermq ymm30, ymm16, 225
	vpsllq ymm30, ymm30, 1
	vpaddq ymm0 {k6}, ymm0, ymm30
	vpermq ymm30, ymm16, 234
	vpsllq ymm30, ymm30, 1
	vpaddq ymm0 {k6}, ymm0, ymm30
	vpaddq ymm0 {k3}, ymm0, QWORD PTR [rdi+2256]{1to4}
	vpermq ymm30, ymm18, 68
	vpaddq ymm0 {k7}, ymm0, ymm30
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4128]
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm16, 231
	vpsllq ymm30, ymm30, 1
	vpaddq ymm9 {k2}, ymm9, ymm30
	vpermq ymm30, ymm17, 239
	vpsllq ymm30, ymm30, 1
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpaddq ymm9 {k3}, ymm9, QWORD PTR [rdi+1720]{1to4}
	vpermq ymm30, ymm1, 36
	vpaddq ymm9 {k7}, ymm9, ymm30
	vpermq ymm30, ymm1, 164
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm9 {k5}, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vpxorq ymm1, ymm1, ymm1
	vpermq ymm30, ymm16, 225
	vpsllq ymm30, ymm30, 1
	vpaddq ymm1 {k6}, ymm1, ymm30
	vpermq ymm30, ymm16, 234
	vpsllq ymm30, ymm30, 1
	vpaddq ymm1 {k6}, ymm1, ymm30
	vpaddq ymm1 {k3}, ymm1, QWORD PTR [rdi+2288]{1to4}
	vpermq ymm30, ymm18, 68
	vpaddq ymm1 {k7}, ymm1, ymm30
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2560]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4160]
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm16, 231
	vpsllq ymm30, ymm30, 1
	vpaddq ymm10 {k2}, ymm10, ymm30
	vpermq ymm30, ymm17, 239
	vpsllq ymm30, ymm30, 1
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpaddq ymm10 {k3}, ymm10, QWORD PTR [rdi+1752]{1to4}
	vpermq ymm30, ymm2, 36
	vpaddq ymm10 {k7}, ymm10, ymm30
	vpermq ymm30, ymm2, 164
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm10 {k5}, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vpxorq ymm2, ymm2, ymm2
	vpermq ymm30, ymm16, 225
	vpsllq ymm30, ymm30, 1
	vpaddq ymm2 {k6}, ymm2, ymm30
	vpermq ymm30, ymm16, 234
	vpsllq ymm30, ymm30, 1
	vpaddq ymm2 {k6}, ymm2, ymm30
	vpaddq ymm2 {k3}, ymm2, QWORD PTR [rdi+2320]{1to4}
	vpermq ymm30, ymm18, 68
	vpaddq ymm2 {k7}, ymm2, ymm30
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2592]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4192]
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm16, 231
	vpsllq ymm30, ymm30, 1
	vpaddq ymm11 {k2}, ymm11, ymm30
	vpermq ymm30, ymm17, 239
	vpsllq ymm30, ymm30, 1
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpaddq ymm11 {k3}, ymm11, QWORD PTR [rdi+1784]{1to4}
	vpermq ymm30, ymm3, 36
	vpaddq ymm11 {k7}, ymm11, ymm30
	vpermq ymm30, ymm3, 164
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm11 {k5}, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vpxorq ymm3, ymm3, ymm3
	vpermq ymm30, ymm16, 225
	vpsllq ymm30, ymm30, 1
	vpaddq ymm3 {k6}, ymm3, ymm30
	vpermq ymm30, ymm16, 234
	vpsllq ymm30, ymm30, 1
	vpaddq ymm3 {k6}, ymm3, ymm30
	vpaddq ymm3 {k3}, ymm3, QWORD PTR [rdi+2352]{1to4}
	vpermq ymm30, ymm18, 68
	vpaddq ymm3 {k7}, ymm3, ymm30
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2624]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4224]
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm16, 231
	vpsllq ymm30, ymm30, 1
	vpaddq ymm12 {k2}, ymm12, ymm30
	vpermq ymm30, ymm17, 239
	vpsllq ymm30, ymm30, 1
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpaddq ymm12 {k3}, ymm12, QWORD PTR [rdi+1816]{1to4}
	vpermq ymm30, ymm4, 36
	vpaddq ymm12 {k7}, ymm12, ymm30
	vpermq ymm30, ymm4, 164
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm12 {k5}, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vpxorq ymm4, ymm4, ymm4
	vpermq ymm30, ymm16, 225
	vpsllq ymm30, ymm30, 1
	vpaddq ymm4 {k6}, ymm4, ymm30
	vpermq ymm30, ymm16, 234
	vpsllq ymm30, ymm30, 1
	vpaddq ymm4 {k6}, ymm4, ymm30
	vpaddq ymm4 {k3}, ymm4, QWORD PTR [rdi+2384]{1to4}
	vpermq ymm30, ymm18, 68
	vpaddq ymm4 {k7}, ymm4, ymm30
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2656]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4256]
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm16, 231
	vpsllq ymm30, ymm30, 1
	vpaddq ymm13 {k2}, ymm13, ymm30
	vpermq ymm30, ymm17, 239
	vpsllq ymm30, ymm30, 1
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpaddq ymm13 {k3}, ymm13, QWORD PTR [rdi+1848]{1to4}
	vpermq ymm30, ymm5, 36
	vpaddq ymm13 {k7}, ymm13, ymm30
	vpermq ymm30, ymm5, 164
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm13 {k5}, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vpxorq ymm5, ymm5, ymm5
	vpermq ymm30, ymm16, 225
	vpsllq ymm30, ymm30, 1
	vpaddq ymm5 {k6}, ymm5, ymm30
	vpermq ymm30, ymm16, 234
	vpsllq ymm30, ymm30, 1
	vpaddq ymm5 {k6}, ymm5, ymm30
	vpaddq ymm5 {k3}, ymm5, QWORD PTR [rdi+2416]{1to4}
	vpermq ymm30, ymm18, 68
	vpaddq ymm5 {k7}, ymm5, ymm30
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2688]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4288]
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm16, 231
	vpsllq ymm30, ymm30, 1
	vpaddq ymm14 {k2}, ymm14, ymm30
	vpermq ymm30, ymm17, 239
	vpsllq ymm30, ymm30, 1
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpaddq ymm14 {k3}, ymm14, QWORD PTR [rdi+1880]{1to4}
	vpermq ymm30, ymm6, 36
	vpaddq ymm14 {k7}, ymm14, ymm30
	vpermq ymm30, ymm6, 164
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm14 {k5}, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vpxorq ymm6, ymm6, ymm6
	vpermq ymm30, ymm16, 225
	vpsllq ymm30, ymm30, 1
	vpaddq ymm6 {k6}, ymm6, ymm30
	vpermq ymm30, ymm16, 234
	vpsllq ymm30, ymm30, 1
	vpaddq ymm6 {k6}, ymm6, ymm30
	vpaddq ymm6 {k3}, ymm6, QWORD PTR [rdi+2448]{1to4}
	vpermq ymm30, ymm18, 68
	vpaddq ymm6 {k7}, ymm6, ymm30
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2720]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4320]
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm16, 231
	vpsllq ymm30, ymm30, 1
	vpaddq ymm15 {k2}, ymm15, ymm30
	vpermq ymm30, ymm17, 239
	vpsllq ymm30, ymm30, 1
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpaddq ymm15 {k3}, ymm15, QWORD PTR [rdi+1912]{1to4}
	vpermq ymm30, ymm7, 36
	vpaddq ymm15 {k7}, ymm15, ymm30
	vpermq ymm30, ymm7, 164
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm15 {k5}, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vpxorq ymm7, ymm7, ymm7
	vpermq ymm30, ymm16, 225
	vpsllq ymm30, ymm30, 1
	vpaddq ymm7 {k6}, ymm7, ymm30
	vpermq ymm30, ymm16, 234
	vpsllq ymm30, ymm30, 1
	vpaddq ymm7 {k6}, ymm7, ymm30
	vpaddq ymm7 {k3}, ymm7, QWORD PTR [rdi+2480]{1to4}
	vpermq ymm30, ymm18, 68
	vpaddq ymm7 {k7}, ymm7, ymm30
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulrm_ifma}
	mov eax, 10
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
294:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vmovdqu64 ymm19, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm20, YMMWORD PTR [r11+3520]
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+2496]{1to4}
	vpaddq ymm21 {k4}, ymm21, QWORD PTR [r11+2504]{1to4}
	vpsllq ymm30, ymm20, 1
	vpaddq ymm21 {k2}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+3016]{1to4}
	vpermq ymm30, ymm16, 32
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k6}, ymm21, ymm18
	vpsubq ymm21 {k2}, ymm21, QWORD PTR [r11+3008]{1to4}
	vpsubq ymm21 {k4}, ymm21, QWORD PTR [r11+3016]{1to4}
	vpsubq ymm21 {k2}, ymm21, QWORD PTR [r11+3024]{1to4}
	vpsubq ymm21 {k4}, ymm21, QWORD PTR [r11+3024]{1to4}
	vpsubq ymm21 {k6}, ymm21, QWORD PTR [r11+2512]{1to4}
	vpermq ymm30, ymm17, 32
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k6}, ymm21, ymm30
	vpermq ymm30, ymm17, 168
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k6}, ymm21, ymm30
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, ymm19
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [r11+3032]{1to4}
	vpaddq ymm22 {k7}, ymm22, QWORD PTR [r11+3016]{1to4}
	vpsllq ymm30, ymm20, 1
	vpaddq ymm22 {k3}, ymm22, ymm30
	vpaddq ymm22 {k7}, ymm22, QWORD PTR [r11+2512]{1to4}
	vpermq ymm30, ymm17, 4
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22 {k7}, ymm22, ymm30
	vpermq ymm30, ymm17, 164
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22 {k7}, ymm22, ymm30
	vmovdqa64 ymm30, ymm20
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22 {k7}, ymm22, ymm30
	vpsubq ymm22 {k3}, ymm22, QWORD PTR [r11+3008]{1to4}
	vpsubq ymm22 {k3}, ymm22, ymm17
	vpermq ymm30, ymm16, 4
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm22 {k7}, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+2752], ymm21
	vmovdqu64 YMMWORD PTR [r11+3776], ymm22
	add r11, 32
	sub rcx, 1
	jne 294b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	mov eax, 6
	kmovw k6, eax
	mov eax, 3
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
295:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3520]
	vpxorq ymm20, ymm20, ymm20
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k2}, ymm20, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsllq ymm30, ymm19, 1
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+3032]{1to4}
	vpermq ymm30, ymm18, 230
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm18, 196
	vpsubq ymm20 {k6}, ymm20, ymm30
	vpermq ymm30, ymm18, 216
	vpsubq ymm20 {k6}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k7}, ymm21, QWORD PTR [r11+2752]{1to4}
	vpaddq ymm21 {k7}, ymm21, ymm19
	vpermq ymm30, ymm18, 196
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpsubq ymm21 {k7}, ymm21, QWORD PTR [r11+2264]{1to4}
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+2496], ymm16
	vmovdqu64 YMMWORD PTR [r11+3776], ymm20
	vmovdqu64 YMMWORD PTR [r11+384], ymm21
	add r11, 32
	sub rcx, 1
	jne 295b
	lea r8, QWORD PTR [rdi+3776]
	lea r9, QWORD PTR [rdi+384]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mulmm_ifma}
	mov eax, 7
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
296:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3776]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4096]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3520]
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm17, 237
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k2}, ymm20, ymm19
	vpermq ymm30, ymm16, 224
	vpaddq ymm20 {k7}, ymm20, ymm30
	vpsubq ymm20 {k2}, ymm20, QWORD PTR [r11+3784]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+4112]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2240], ymm20
	vmovdqu64 YMMWORD PTR [r11+2752], ymm21
	add r11, 32
	sub rcx, 1
	jne 296b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+2240]
	call {vg_p384_mulmm_ifma}
	mov eax, 7
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
297:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vmovdqu64 YMMWORD PTR [r11+3008], ymm17
	add r11, 32
	sub rcx, 1
	jne 297b
	lea r11, {VG_P384_ECDH_FIX}
	vmovdqu ymm0, YMMWORD PTR [r11]
	vmovdqu ymm1, YMMWORD PTR [r11+32]
	vmovdqu ymm2, YMMWORD PTR [r11+64]
	vmovdqu ymm3, YMMWORD PTR [r11+96]
	vmovdqu ymm4, YMMWORD PTR [r11+128]
	vmovdqu ymm5, YMMWORD PTR [r11+160]
	vmovdqu ymm6, YMMWORD PTR [r11+192]
	vmovdqu ymm7, YMMWORD PTR [r11+224]
	lea r11, QWORD PTR [rdi+384]
	vmovdqu64 YMMWORD PTR [r11], ymm0
	vmovdqu64 YMMWORD PTR [r11+32], ymm1
	vmovdqu64 YMMWORD PTR [r11+64], ymm2
	vmovdqu64 YMMWORD PTR [r11+96], ymm3
	vmovdqu64 YMMWORD PTR [r11+128], ymm4
	vmovdqu64 YMMWORD PTR [r11+160], ymm5
	vmovdqu64 YMMWORD PTR [r11+192], ymm6
	vmovdqu64 YMMWORD PTR [r11+224], ymm7
	vzeroupper
	movq xmm10, rsi
	mov rax, QWORD PTR [rdi+3040]
	mov rcx, QWORD PTR [rdi+3104]
	mov rdx, QWORD PTR [rdi+3168]
	mov r14, QWORD PTR [rdi+3232]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], rdx
	mov QWORD PTR [rdi+776], r11
	mov r8, QWORD PTR [rdi+3008]
	mov r9, QWORD PTR [rdi+3072]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3136]
	mov r12, QWORD PTR [rdi+3200]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+736]
	adc r9, QWORD PTR [rdi+744]
	adc r10, QWORD PTR [rdi+752]
	adc r11, QWORD PTR [rdi+760]
	adc r12, QWORD PTR [rdi+768]
	adc r13, QWORD PTR [rdi+776]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov rax, QWORD PTR [rdi+3048]
	mov rcx, QWORD PTR [rdi+3112]
	mov rdx, QWORD PTR [rdi+3176]
	mov r14, QWORD PTR [rdi+3240]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], rax
	mov QWORD PTR [rdi+800], r9
	mov QWORD PTR [rdi+808], r10
	mov QWORD PTR [rdi+816], rdx
	mov QWORD PTR [rdi+824], r11
	mov r8, QWORD PTR [rdi+3016]
	mov r9, QWORD PTR [rdi+3080]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3144]
	mov r12, QWORD PTR [rdi+3208]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	mov rax, QWORD PTR [rdi+3056]
	mov rcx, QWORD PTR [rdi+3120]
	mov rdx, QWORD PTR [rdi+3184]
	mov r14, QWORD PTR [rdi+3248]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov QWORD PTR [rdi+864], rdx
	mov QWORD PTR [rdi+872], r11
	mov r8, QWORD PTR [rdi+3024]
	mov r9, QWORD PTR [rdi+3088]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3152]
	mov r12, QWORD PTR [rdi+3216]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+832]
	adc r9, QWORD PTR [rdi+840]
	adc r10, QWORD PTR [rdi+848]
	adc r11, QWORD PTR [rdi+856]
	adc r12, QWORD PTR [rdi+864]
	adc r13, QWORD PTR [rdi+872]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+784]
	sbb r9, QWORD PTR [rdi+792]
	sbb r10, QWORD PTR [rdi+800]
	sbb r11, QWORD PTR [rdi+808]
	sbb r12, QWORD PTR [rdi+816]
	sbb r13, QWORD PTR [rdi+824]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1504], r8
	mov QWORD PTR [rdi+1512], r9
	mov QWORD PTR [rdi+1520], r10
	mov QWORD PTR [rdi+1528], r11
	mov QWORD PTR [rdi+1536], r12
	mov QWORD PTR [rdi+1544], r13
	movzx ecx, BYTE PTR [rdi+2224]
	sub rcx, 1
	mov rax, QWORD PTR [rdi+784]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+792]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+800]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+808]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+816]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+824]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r12, rsi
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+1600]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1608]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1616]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1624]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1632]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1640]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2176]
	mov rax, QWORD PTR [rdi+1744]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+1752]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1760]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1768]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1776]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 24
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	kxorw k6, k6, k6
	kxorw k7, k7, k7
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_ecdh_p384_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_p384_setup}
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+1552]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2224], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2225], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2226], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2227], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2228], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2229], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2230], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2231], dl
	add rbx, 1
	cmp rbx, 48
	jne 20b
	call {vg_p384_peer}
	call {vg_p384_check_point}
	movabs rax, -1374695839762142861
	mov QWORD PTR [rdi+3472], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rdi+3480], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rdi+3488], rax
	mov rax, -1
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov r8, QWORD PTR [rdi+3472]
	sub r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3472], r8
	mov r8, QWORD PTR [rdi+3480]
	sbb r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3480], r8
	mov r8, QWORD PTR [rdi+3488]
	sbb r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3488], r8
	mov r8, QWORD PTR [rdi+3496]
	sbb r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3496], r8
	mov r8, QWORD PTR [rdi+3504]
	sbb r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3504], r8
	mov r8, QWORD PTR [rdi+3512]
	sbb r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3512], r8
	mov rcx, QWORD PTR [rdi+1552]
	and rcx, 1
	sub rcx, 1
	mov rax, QWORD PTR [rdi+1552]
	mov rdx, QWORD PTR [rdi+3472]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1552], rax
	mov rax, QWORD PTR [rdi+1560]
	mov rdx, QWORD PTR [rdi+3480]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1560], rax
	mov rax, QWORD PTR [rdi+1568]
	mov rdx, QWORD PTR [rdi+3488]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1568], rax
	mov rax, QWORD PTR [rdi+1576]
	mov rdx, QWORD PTR [rdi+3496]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+1584]
	mov rdx, QWORD PTR [rdi+3504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+1592]
	mov rdx, QWORD PTR [rdi+3512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1592], rax
	movabs rax, -2749391679524285723
	mov QWORD PTR [rdi+3472], rax
	movabs rax, -5749940705495527691
	mov QWORD PTR [rdi+3480], rax
	movabs rax, -8158663233848321090
	mov QWORD PTR [rdi+3488], rax
	mov rax, -1
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov eax, 65
	mov QWORD PTR [rdi+3520], rax
	mov r8, QWORD PTR [rdi+3472]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3472], r8
	mov r8, QWORD PTR [rdi+3480]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3480], r8
	mov r8, QWORD PTR [rdi+3488]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3488], r8
	mov r8, QWORD PTR [rdi+3496]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3496], r8
	mov r8, QWORD PTR [rdi+3504]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3504], r8
	mov r8, QWORD PTR [rdi+3512]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, 0
	mov QWORD PTR [rdi+3520], r8
	xor ebx, ebx
21:
	movzx eax, BYTE PTR [rdi+rbx*1+3472]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3568], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3569], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3570], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3571], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3572], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3573], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3574], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3575], dl
	add rbx, 1
	cmp rbx, 56
	jne 21b
	mov eax, 1
	mov QWORD PTR [rdi+928], rax
	xor eax, eax
	mov QWORD PTR [rdi+936], rax
	mov QWORD PTR [rdi+944], rax
	mov QWORD PTR [rdi+952], rax
	mov QWORD PTR [rdi+960], rax
	mov QWORD PTR [rdi+968], rax
	mov r12, rsi
	mov esi, 736
	mov edx, 1888
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 2128
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	call {vg_p384_consts_avx2}
	mov r10, rdi
	add r10, 3296
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm0
	vmovdqu YMMWORD PTR [rdi+2304], ymm0
	vmovdqu YMMWORD PTR [rdi+2336], ymm0
	vmovdqu YMMWORD PTR [rdi+2368], ymm0
	vmovdqu YMMWORD PTR [rdi+2400], ymm0
	vmovdqu YMMWORD PTR [rdi+2432], ymm0
	vmovdqu YMMWORD PTR [rdi+2464], ymm0
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+736]
	mov rcx, QWORD PTR [rdi+744]
	mov rdx, QWORD PTR [rdi+752]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2240], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2272], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2304], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2336], rdx
	mov rax, QWORD PTR [rdi+760]
	mov rcx, QWORD PTR [rdi+768]
	mov rdx, QWORD PTR [rdi+776]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2368], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2400], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2432], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2464], rdx
	mov rax, QWORD PTR [rdi+784]
	mov rcx, QWORD PTR [rdi+792]
	mov rdx, QWORD PTR [rdi+800]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2248], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2280], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2312], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2344], rdx
	mov rax, QWORD PTR [rdi+808]
	mov rcx, QWORD PTR [rdi+816]
	mov rdx, QWORD PTR [rdi+824]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2376], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2408], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2440], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2472], rdx
	mov eax, 1
	mov QWORD PTR [rdi+2264], rax
	vmovdqu ymm0, YMMWORD PTR [rdi+2240]
	vmovdqu ymm1, YMMWORD PTR [rdi+2272]
	vmovdqu ymm2, YMMWORD PTR [rdi+2304]
	vmovdqu ymm3, YMMWORD PTR [rdi+2336]
	vmovdqu ymm4, YMMWORD PTR [rdi+2368]
	vmovdqu ymm5, YMMWORD PTR [rdi+2400]
	vmovdqu ymm6, YMMWORD PTR [rdi+2432]
	vmovdqu ymm7, YMMWORD PTR [rdi+2464]
	call {vg_p384_table_double_avx2}
	xor ebx, ebx
22:
	call {vg_p384_table_add_avx2}
	mov rdx, rbx
	shl rdx, 8
	add rdx, rdi
	add rdx, 4096
	vmovdqu ymm15, YMMWORD PTR [rdi+3008]
	vmovdqu YMMWORD PTR [rdx], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3040]
	vmovdqu YMMWORD PTR [rdx+32], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3072]
	vmovdqu YMMWORD PTR [rdx+64], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3104]
	vmovdqu YMMWORD PTR [rdx+96], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3136]
	vmovdqu YMMWORD PTR [rdx+128], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3168]
	vmovdqu YMMWORD PTR [rdx+160], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3200]
	vmovdqu YMMWORD PTR [rdx+192], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3232]
	vmovdqu YMMWORD PTR [rdx+224], ymm15
	add rbx, 1
	cmp rbx, 15
	jne 22b
	call {vg_p384_table_z_avx2}
	mov rax, QWORD PTR [rdi+3568]
	mov QWORD PTR [rdi+3008], rax
	mov rax, QWORD PTR [rdi+3576]
	mov QWORD PTR [rdi+3016], rax
	mov rax, QWORD PTR [rdi+3584]
	mov QWORD PTR [rdi+3024], rax
	mov rax, QWORD PTR [rdi+3592]
	mov QWORD PTR [rdi+3032], rax
	mov rax, QWORD PTR [rdi+3600]
	mov QWORD PTR [rdi+3040], rax
	mov rax, QWORD PTR [rdi+3608]
	mov QWORD PTR [rdi+3048], rax
	mov rax, QWORD PTR [rdi+3616]
	mov QWORD PTR [rdi+3056], rax
	mov rax, QWORD PTR [rdi+3624]
	mov QWORD PTR [rdi+3064], rax
	mov rax, QWORD PTR [rdi+3632]
	mov QWORD PTR [rdi+3072], rax
	mov rax, QWORD PTR [rdi+3640]
	mov QWORD PTR [rdi+3080], rax
	mov rax, QWORD PTR [rdi+3648]
	mov QWORD PTR [rdi+3088], rax
	mov rax, QWORD PTR [rdi+3656]
	mov QWORD PTR [rdi+3096], rax
	mov rax, QWORD PTR [rdi+3664]
	mov QWORD PTR [rdi+3104], rax
	mov rax, QWORD PTR [rdi+3672]
	mov QWORD PTR [rdi+3112], rax
	mov rax, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3120], rax
	mov rax, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3128], rax
	mov rax, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3136], rax
	mov rax, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3144], rax
	mov rax, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3152], rax
	mov rax, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3160], rax
	mov rax, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3168], rax
	mov rax, QWORD PTR [rdi+3736]
	mov QWORD PTR [rdi+3176], rax
	mov rax, QWORD PTR [rdi+3744]
	mov QWORD PTR [rdi+3184], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3192], rax
	mov rax, QWORD PTR [rdi+3760]
	mov QWORD PTR [rdi+3200], rax
	mov rax, QWORD PTR [rdi+3768]
	mov QWORD PTR [rdi+3208], rax
	mov rax, QWORD PTR [rdi+3776]
	mov QWORD PTR [rdi+3216], rax
	mov rax, QWORD PTR [rdi+3784]
	mov QWORD PTR [rdi+3224], rax
	mov rax, QWORD PTR [rdi+3792]
	mov QWORD PTR [rdi+3232], rax
	mov rax, QWORD PTR [rdi+3800]
	mov QWORD PTR [rdi+3240], rax
	mov rax, QWORD PTR [rdi+3808]
	mov QWORD PTR [rdi+3248], rax
	mov rax, QWORD PTR [rdi+3816]
	mov QWORD PTR [rdi+3256], rax
	mov rax, QWORD PTR [rdi+3824]
	mov QWORD PTR [rdi+3264], rax
	mov rax, QWORD PTR [rdi+3832]
	mov QWORD PTR [rdi+3272], rax
	mov rax, QWORD PTR [rdi+3840]
	mov QWORD PTR [rdi+3280], rax
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+3288], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+3296], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+3304], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+3312], rax
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+3320], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+3328], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7936], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7944], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7952], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7960], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7968], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7976], rax
	mov rax, QWORD PTR [rdi+3288]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+3296]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+3304]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+3312]
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [rdi+3320]
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [rdi+3328]
	mov QWORD PTR [rdi+1544], rax
	mov rax, QWORD PTR [rdi+3008]
	mov QWORD PTR [rdi+3568], rax
	mov rax, QWORD PTR [rdi+3016]
	mov QWORD PTR [rdi+3576], rax
	mov rax, QWORD PTR [rdi+3024]
	mov QWORD PTR [rdi+3584], rax
	mov rax, QWORD PTR [rdi+3032]
	mov QWORD PTR [rdi+3592], rax
	mov rax, QWORD PTR [rdi+3040]
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+3048]
	mov QWORD PTR [rdi+3608], rax
	mov rax, QWORD PTR [rdi+3056]
	mov QWORD PTR [rdi+3616], rax
	mov rax, QWORD PTR [rdi+3064]
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+3072]
	mov QWORD PTR [rdi+3632], rax
	mov rax, QWORD PTR [rdi+3080]
	mov QWORD PTR [rdi+3640], rax
	mov rax, QWORD PTR [rdi+3088]
	mov QWORD PTR [rdi+3648], rax
	mov rax, QWORD PTR [rdi+3096]
	mov QWORD PTR [rdi+3656], rax
	mov rax, QWORD PTR [rdi+3104]
	mov QWORD PTR [rdi+3664], rax
	mov rax, QWORD PTR [rdi+3112]
	mov QWORD PTR [rdi+3672], rax
	mov rax, QWORD PTR [rdi+3120]
	mov QWORD PTR [rdi+3680], rax
	mov rax, QWORD PTR [rdi+3128]
	mov QWORD PTR [rdi+3688], rax
	mov rax, QWORD PTR [rdi+3136]
	mov QWORD PTR [rdi+3696], rax
	mov rax, QWORD PTR [rdi+3144]
	mov QWORD PTR [rdi+3704], rax
	mov rax, QWORD PTR [rdi+3152]
	mov QWORD PTR [rdi+3712], rax
	mov rax, QWORD PTR [rdi+3160]
	mov QWORD PTR [rdi+3720], rax
	mov rax, QWORD PTR [rdi+3168]
	mov QWORD PTR [rdi+3728], rax
	mov rax, QWORD PTR [rdi+3176]
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3184]
	mov QWORD PTR [rdi+3744], rax
	mov rax, QWORD PTR [rdi+3192]
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3200]
	mov QWORD PTR [rdi+3760], rax
	mov rax, QWORD PTR [rdi+3208]
	mov QWORD PTR [rdi+3768], rax
	mov rax, QWORD PTR [rdi+3216]
	mov QWORD PTR [rdi+3776], rax
	mov rax, QWORD PTR [rdi+3224]
	mov QWORD PTR [rdi+3784], rax
	mov rax, QWORD PTR [rdi+3232]
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3240]
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3248]
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3256]
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3264]
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3272]
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3280]
	mov QWORD PTR [rdi+3840], rax
	movabs rax, -133143986170
	mov QWORD PTR [rdi+928], rax
	movabs rax, -85899345960
	mov QWORD PTR [rdi+936], rax
	movabs rax, -17179869187
	mov QWORD PTR [rdi+944], rax
	movabs rax, -12884901894
	mov QWORD PTR [rdi+952], rax
	movabs rax, 51539607554
	mov QWORD PTR [rdi+960], rax
	movabs rax, 85899345940
	mov QWORD PTR [rdi+968], rax
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	call {vg_p384_consts_avx2}
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+7936]
	mov rcx, QWORD PTR [rdi+7944]
	mov rdx, QWORD PTR [rdi+7952]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2240], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2272], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2304], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2336], rdx
	mov rax, QWORD PTR [rdi+7960]
	mov rcx, QWORD PTR [rdi+7968]
	mov rdx, QWORD PTR [rdi+7976]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2368], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2400], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2432], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2464], rdx
	mov ebx, 15
23:
	call {vg_p384_table_entry_avx2}
	jne 23b
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+4096], rax
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+4104], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+4112], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+4120], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+4128], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+4136], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+4144], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+4152], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+4160], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+4168], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+4176], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+4184], rax
	mov r10, rdi
	add r10, 3296
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm0
	vmovdqu YMMWORD PTR [rdi+2304], ymm0
	vmovdqu YMMWORD PTR [rdi+2336], ymm0
	vmovdqu YMMWORD PTR [rdi+2368], ymm0
	vmovdqu YMMWORD PTR [rdi+2400], ymm0
	vmovdqu YMMWORD PTR [rdi+2432], ymm0
	vmovdqu YMMWORD PTR [rdi+2464], ymm0
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+4096]
	mov rcx, QWORD PTR [rdi+4104]
	mov rdx, QWORD PTR [rdi+4112]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2240], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2272], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2304], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2336], rdx
	mov rax, QWORD PTR [rdi+4120]
	mov rcx, QWORD PTR [rdi+4128]
	mov rdx, QWORD PTR [rdi+4136]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2368], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2400], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2432], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2464], rdx
	mov rax, QWORD PTR [rdi+4144]
	mov rcx, QWORD PTR [rdi+4152]
	mov rdx, QWORD PTR [rdi+4160]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2248], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2280], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2312], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2344], rdx
	mov rax, QWORD PTR [rdi+4168]
	mov rcx, QWORD PTR [rdi+4176]
	mov rdx, QWORD PTR [rdi+4184]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2376], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2408], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2440], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2472], rdx
	mov eax, 1
	mov QWORD PTR [rdi+2264], rax
	vmovdqu ymm0, YMMWORD PTR [rdi+2240]
	vmovdqu ymm1, YMMWORD PTR [rdi+2272]
	vmovdqu ymm2, YMMWORD PTR [rdi+2304]
	vmovdqu ymm3, YMMWORD PTR [rdi+2336]
	vmovdqu ymm4, YMMWORD PTR [rdi+2368]
	vmovdqu ymm5, YMMWORD PTR [rdi+2400]
	vmovdqu ymm6, YMMWORD PTR [rdi+2432]
	vmovdqu ymm7, YMMWORD PTR [rdi+2464]
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2240]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm0, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vpsubq ymm0, ymm0, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2496], ymm12
	vpaddq ymm10, ymm0, ymm0
	vpaddq ymm10, ymm10, ymm0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2752], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2272]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm1, ymm1, 0
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vpsubq ymm1, ymm1, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2528], ymm12
	vpaddq ymm10, ymm1, ymm1
	vpaddq ymm10, ymm10, ymm1
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2784], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2304]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm2, ymm2, 0
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vpsubq ymm2, ymm2, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2560], ymm12
	vpaddq ymm10, ymm2, ymm2
	vpaddq ymm10, ymm10, ymm2
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2816], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2336]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm3, ymm3, 0
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vpsubq ymm3, ymm3, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2592], ymm12
	vpaddq ymm10, ymm3, ymm3
	vpaddq ymm10, ymm10, ymm3
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2848], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2368]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm4, ymm4, 0
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vpsubq ymm4, ymm4, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2624], ymm12
	vpaddq ymm10, ymm4, ymm4
	vpaddq ymm10, ymm10, ymm4
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2880], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2400]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm5, ymm5, 0
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vpsubq ymm5, ymm5, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2656], ymm12
	vpaddq ymm10, ymm5, ymm5
	vpaddq ymm10, ymm10, ymm5
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2912], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2432]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm6, ymm6, 0
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vpsubq ymm6, ymm6, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2688], ymm12
	vpaddq ymm10, ymm6, ymm6
	vpaddq ymm10, ymm10, ymm6
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2944], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2464]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm7, ymm7, 0
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vpsubq ymm7, ymm7, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2720], ymm12
	vpaddq ymm10, ymm7, ymm7
	vpaddq ymm10, ymm10, ymm7
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2976], ymm11
	xor eax, eax
	mov QWORD PTR [rdi+2264], rax
	mov ebx, 77
24:
	call {vg_p384_win_select}
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+7984]
	sbb r9, QWORD PTR [rdi+7992]
	sbb r10, QWORD PTR [rdi+8000]
	sbb r11, QWORD PTR [rdi+8008]
	sbb r12, QWORD PTR [rdi+8016]
	sbb r13, QWORD PTR [rdi+8024]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1504], r8
	mov QWORD PTR [rdi+1512], r9
	mov QWORD PTR [rdi+1520], r10
	mov QWORD PTR [rdi+1528], r11
	mov QWORD PTR [rdi+1536], r12
	mov QWORD PTR [rdi+1544], r13
	mov rax, rbx
	mov ecx, 5
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+3573]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+7984]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+7984], rax
	mov rax, QWORD PTR [rdi+7992]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+7992], rax
	mov rax, QWORD PTR [rdi+8000]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8000], rax
	mov rax, QWORD PTR [rdi+8008]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8008], rax
	mov rax, QWORD PTR [rdi+8016]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8016], rax
	mov rax, QWORD PTR [rdi+8024]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8024], rax
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+7936]
	mov rcx, QWORD PTR [rdi+7944]
	mov rdx, QWORD PTR [rdi+7952]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2240], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2272], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2304], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2336], rdx
	mov rax, QWORD PTR [rdi+7960]
	mov rcx, QWORD PTR [rdi+7968]
	mov rdx, QWORD PTR [rdi+7976]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2368], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2400], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2432], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2464], rdx
	mov rax, QWORD PTR [rdi+7984]
	mov rcx, QWORD PTR [rdi+7992]
	mov rdx, QWORD PTR [rdi+8000]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2248], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2280], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2312], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2344], rdx
	mov rax, QWORD PTR [rdi+8008]
	mov rcx, QWORD PTR [rdi+8016]
	mov rdx, QWORD PTR [rdi+8024]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2376], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2408], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2440], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2472], rdx
	mov r10, rdi
	add r10, 3296
	vmovdqu ymm0, YMMWORD PTR [rdi+2752]
	vmovq xmm8, QWORD PTR [rdi+2496]
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm8
	vmovdqu ymm1, YMMWORD PTR [rdi+2784]
	vmovq xmm8, QWORD PTR [rdi+2528]
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+2816]
	vmovq xmm8, QWORD PTR [rdi+2560]
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm8
	vmovdqu ymm3, YMMWORD PTR [rdi+2848]
	vmovq xmm8, QWORD PTR [rdi+2592]
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm8
	vmovdqu ymm4, YMMWORD PTR [rdi+2880]
	vmovq xmm8, QWORD PTR [rdi+2624]
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm8
	vmovdqu ymm5, YMMWORD PTR [rdi+2912]
	vmovq xmm8, QWORD PTR [rdi+2656]
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm8
	vmovdqu ymm6, YMMWORD PTR [rdi+2944]
	vmovq xmm8, QWORD PTR [rdi+2688]
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm8
	vmovdqu ymm7, YMMWORD PTR [rdi+2976]
	vmovq xmm8, QWORD PTR [rdi+2720]
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm8
	mov r11d, 5
25:
	call {vg_p384_double_avx2}
	sub r11, 1
	jne 25b
	call {vg_p384_add_avx2}
	test rbx, rbx
	jne 24b
	call {vg_p384_result_avx2}
	mov r12, rsi
	mov esi, 736
	mov edx, 736
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 784
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+832]
	or rax, QWORD PTR [rdi+840]
	or rax, QWORD PTR [rdi+848]
	or rax, QWORD PTR [rdi+856]
	or rax, QWORD PTR [rdi+864]
	or rax, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+216]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+232]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+248]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	xor rcx, -1
	movabs rax, -4294967295
	and rax, rcx
	or rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+784], rax
	mov eax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+792], rax
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+800], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+808], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+816], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+824], rax
	mov r12, rsi
	mov esi, 736
	mov edx, 736
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 1168
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+784]
	sbb r9, QWORD PTR [rdi+792]
	sbb r10, QWORD PTR [rdi+800]
	sbb r11, QWORD PTR [rdi+808]
	sbb r12, QWORD PTR [rdi+816]
	sbb r13, QWORD PTR [rdi+824]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1504], r8
	mov QWORD PTR [rdi+1512], r9
	mov QWORD PTR [rdi+1520], r10
	mov QWORD PTR [rdi+1528], r11
	mov QWORD PTR [rdi+1536], r12
	mov QWORD PTR [rdi+1544], r13
	movzx ecx, BYTE PTR [rdi+2224]
	sub rcx, 1
	mov rax, QWORD PTR [rdi+784]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+792]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+800]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+808]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+816]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+824]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r12, rsi
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+1600]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1608]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1616]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1624]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1632]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1640]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2176]
	mov rax, QWORD PTR [rdi+1744]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+1752]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1760]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1768]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1776]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 16
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 16
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_ecdh_p384:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_p384_setup}
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+1552]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2224], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2225], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2226], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2227], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2228], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2229], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2230], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2231], dl
	add rbx, 1
	cmp rbx, 48
	jne 20b
	call {vg_p384_peer}
	call {vg_p384_check_point}
	movabs rax, 595056260442243600
	mov QWORD PTR [rdi+3472], rax
	movabs rax, 1190112520884487201
	mov QWORD PTR [rdi+3480], rax
	movabs rax, 2380225041768974402
	mov QWORD PTR [rdi+3488], rax
	movabs rax, 4760450083537948804
	mov QWORD PTR [rdi+3496], rax
	movabs rax, -8925843906633654008
	mov QWORD PTR [rdi+3504], rax
	movabs rax, 595056260442243600
	mov QWORD PTR [rdi+3512], rax
	mov eax, 33
	mov QWORD PTR [rdi+3520], rax
	mov r8, QWORD PTR [rdi+3472]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3472], r8
	mov r8, QWORD PTR [rdi+3480]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3480], r8
	mov r8, QWORD PTR [rdi+3488]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3488], r8
	mov r8, QWORD PTR [rdi+3496]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3496], r8
	mov r8, QWORD PTR [rdi+3504]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3504], r8
	mov r8, QWORD PTR [rdi+3512]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, 0
	mov QWORD PTR [rdi+3520], r8
	xor ebx, ebx
21:
	movzx eax, BYTE PTR [rdi+rbx*1+3472]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3568], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3569], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3570], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3571], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3572], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3573], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3574], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3575], dl
	add rbx, 1
	cmp rbx, 56
	jne 21b
	mov rax, QWORD PTR [rdi+1888]
	mov QWORD PTR [rdi+7936], rax
	mov rax, QWORD PTR [rdi+1896]
	mov QWORD PTR [rdi+7944], rax
	mov rax, QWORD PTR [rdi+1904]
	mov QWORD PTR [rdi+7952], rax
	mov rax, QWORD PTR [rdi+1912]
	mov QWORD PTR [rdi+7960], rax
	mov rax, QWORD PTR [rdi+1920]
	mov QWORD PTR [rdi+7968], rax
	mov rax, QWORD PTR [rdi+1928]
	mov QWORD PTR [rdi+7976], rax
	mov rax, QWORD PTR [rdi+2128]
	mov QWORD PTR [rdi+7984], rax
	mov rax, QWORD PTR [rdi+2136]
	mov QWORD PTR [rdi+7992], rax
	mov rax, QWORD PTR [rdi+2144]
	mov QWORD PTR [rdi+8000], rax
	mov rax, QWORD PTR [rdi+2152]
	mov QWORD PTR [rdi+8008], rax
	mov rax, QWORD PTR [rdi+2160]
	mov QWORD PTR [rdi+8016], rax
	mov rax, QWORD PTR [rdi+2168]
	mov QWORD PTR [rdi+8024], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+8032], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+8040], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+8048], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+8056], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+8064], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+8072], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+8080], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+8088], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+8096], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+8104], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+8112], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+8120], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+8128], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+8136], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+8144], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+8152], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+8160], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+8168], rax
	mov ebx, 1
	mov rax, rbx
	sub rax, 1
	mov ecx, 240
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdx+88], rax
	mov rax, QWORD PTR [rdi+8032]
	mov QWORD PTR [rdx+96], rax
	mov rax, QWORD PTR [rdi+8040]
	mov QWORD PTR [rdx+104], rax
	mov rax, QWORD PTR [rdi+8048]
	mov QWORD PTR [rdx+112], rax
	mov rax, QWORD PTR [rdi+8056]
	mov QWORD PTR [rdx+120], rax
	mov rax, QWORD PTR [rdi+8064]
	mov QWORD PTR [rdx+128], rax
	mov rax, QWORD PTR [rdi+8072]
	mov QWORD PTR [rdx+136], rax
	mov rax, QWORD PTR [rdi+8080]
	mov QWORD PTR [rdx+144], rax
	mov rax, QWORD PTR [rdi+8088]
	mov QWORD PTR [rdx+152], rax
	mov rax, QWORD PTR [rdi+8096]
	mov QWORD PTR [rdx+160], rax
	mov rax, QWORD PTR [rdi+8104]
	mov QWORD PTR [rdx+168], rax
	mov rax, QWORD PTR [rdi+8112]
	mov QWORD PTR [rdx+176], rax
	mov rax, QWORD PTR [rdi+8120]
	mov QWORD PTR [rdx+184], rax
	mov rax, QWORD PTR [rdi+8128]
	mov QWORD PTR [rdx+192], rax
	mov rax, QWORD PTR [rdi+8136]
	mov QWORD PTR [rdx+200], rax
	mov rax, QWORD PTR [rdi+8144]
	mov QWORD PTR [rdx+208], rax
	mov rax, QWORD PTR [rdi+8152]
	mov QWORD PTR [rdx+216], rax
	mov rax, QWORD PTR [rdi+8160]
	mov QWORD PTR [rdx+224], rax
	mov rax, QWORD PTR [rdi+8168]
	mov QWORD PTR [rdx+232], rax
	mov r12, rsi
	mov esi, 1168
	mov edx, 1888
	mov ecx, 1888
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 2128
	mov ecx, 2128
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 1888
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1312]
	adc r9, QWORD PTR [rdi+1320]
	adc r10, QWORD PTR [rdi+1328]
	adc r11, QWORD PTR [rdi+1336]
	adc r12, QWORD PTR [rdi+1344]
	adc r13, QWORD PTR [rdi+1352]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1312]
	adc r9, QWORD PTR [rdi+1320]
	adc r10, QWORD PTR [rdi+1328]
	adc r11, QWORD PTR [rdi+1336]
	adc r12, QWORD PTR [rdi+1344]
	adc r13, QWORD PTR [rdi+1352]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+1168]
	mov r9, QWORD PTR [rdi+1176]
	mov r10, QWORD PTR [rdi+1184]
	mov r11, QWORD PTR [rdi+1192]
	mov r12, QWORD PTR [rdi+1200]
	mov r13, QWORD PTR [rdi+1208]
	sub r8, QWORD PTR [rdi+304]
	sbb r9, QWORD PTR [rdi+312]
	sbb r10, QWORD PTR [rdi+320]
	sbb r11, QWORD PTR [rdi+328]
	sbb r12, QWORD PTR [rdi+336]
	sbb r13, QWORD PTR [rdi+344]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov QWORD PTR [rdi+1376], r10
	mov QWORD PTR [rdi+1384], r11
	mov QWORD PTR [rdi+1392], r12
	mov QWORD PTR [rdi+1400], r13
	mov r8, QWORD PTR [rdi+1360]
	mov r9, QWORD PTR [rdi+1368]
	mov r10, QWORD PTR [rdi+1376]
	mov r11, QWORD PTR [rdi+1384]
	mov r12, QWORD PTR [rdi+1392]
	mov r13, QWORD PTR [rdi+1400]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1360]
	adc r9, QWORD PTR [rdi+1368]
	adc r10, QWORD PTR [rdi+1376]
	adc r11, QWORD PTR [rdi+1384]
	adc r12, QWORD PTR [rdi+1392]
	adc r13, QWORD PTR [rdi+1400]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1360]
	adc r9, QWORD PTR [rdi+1368]
	adc r10, QWORD PTR [rdi+1376]
	adc r11, QWORD PTR [rdi+1384]
	adc r12, QWORD PTR [rdi+1392]
	adc r13, QWORD PTR [rdi+1400]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov QWORD PTR [rdi+1376], r10
	mov QWORD PTR [rdi+1384], r11
	mov QWORD PTR [rdi+1392], r12
	mov QWORD PTR [rdi+1400], r13
	mov r12, rsi
	mov esi, 7936
	mov edx, 1360
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+7936]
	mov r9, QWORD PTR [rdi+7944]
	mov r10, QWORD PTR [rdi+7952]
	mov r11, QWORD PTR [rdi+7960]
	mov r12, QWORD PTR [rdi+7968]
	mov r13, QWORD PTR [rdi+7976]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+7936], r8
	mov QWORD PTR [rdi+7944], r9
	mov QWORD PTR [rdi+7952], r10
	mov QWORD PTR [rdi+7960], r11
	mov QWORD PTR [rdi+7968], r12
	mov QWORD PTR [rdi+7976], r13
	mov r8, QWORD PTR [rdi+7936]
	mov r9, QWORD PTR [rdi+7944]
	mov r10, QWORD PTR [rdi+7952]
	mov r11, QWORD PTR [rdi+7960]
	mov r12, QWORD PTR [rdi+7968]
	mov r13, QWORD PTR [rdi+7976]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+7936], r8
	mov QWORD PTR [rdi+7944], r9
	mov QWORD PTR [rdi+7952], r10
	mov QWORD PTR [rdi+7960], r11
	mov QWORD PTR [rdi+7968], r12
	mov QWORD PTR [rdi+7976], r13
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	sub r8, QWORD PTR [rdi+7936]
	sbb r9, QWORD PTR [rdi+7944]
	sbb r10, QWORD PTR [rdi+7952]
	sbb r11, QWORD PTR [rdi+7960]
	sbb r12, QWORD PTR [rdi+7968]
	sbb r13, QWORD PTR [rdi+7976]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov r12, rsi
	mov esi, 7984
	mov edx, 1360
	mov ecx, 1408
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1264]
	adc r9, QWORD PTR [rdi+1272]
	adc r10, QWORD PTR [rdi+1280]
	adc r11, QWORD PTR [rdi+1288]
	adc r12, QWORD PTR [rdi+1296]
	adc r13, QWORD PTR [rdi+1304]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1264]
	adc r9, QWORD PTR [rdi+1272]
	adc r10, QWORD PTR [rdi+1280]
	adc r11, QWORD PTR [rdi+1288]
	adc r12, QWORD PTR [rdi+1296]
	adc r13, QWORD PTR [rdi+1304]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1264]
	adc r9, QWORD PTR [rdi+1272]
	adc r10, QWORD PTR [rdi+1280]
	adc r11, QWORD PTR [rdi+1288]
	adc r12, QWORD PTR [rdi+1296]
	adc r13, QWORD PTR [rdi+1304]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r8, QWORD PTR [rdi+7984]
	mov r9, QWORD PTR [rdi+7992]
	mov r10, QWORD PTR [rdi+8000]
	mov r11, QWORD PTR [rdi+8008]
	mov r12, QWORD PTR [rdi+8016]
	mov r13, QWORD PTR [rdi+8024]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+7984], r8
	mov QWORD PTR [rdi+7992], r9
	mov QWORD PTR [rdi+8000], r10
	mov QWORD PTR [rdi+8008], r11
	mov QWORD PTR [rdi+8016], r12
	mov QWORD PTR [rdi+8024], r13
	mov r8, QWORD PTR [rdi+2128]
	mov r9, QWORD PTR [rdi+2136]
	mov r10, QWORD PTR [rdi+2144]
	mov r11, QWORD PTR [rdi+2152]
	mov r12, QWORD PTR [rdi+2160]
	mov r13, QWORD PTR [rdi+2168]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+2128]
	adc r9, QWORD PTR [rdi+2136]
	adc r10, QWORD PTR [rdi+2144]
	adc r11, QWORD PTR [rdi+2152]
	adc r12, QWORD PTR [rdi+2160]
	adc r13, QWORD PTR [rdi+2168]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+8032], r8
	mov QWORD PTR [rdi+8040], r9
	mov QWORD PTR [rdi+8048], r10
	mov QWORD PTR [rdi+8056], r11
	mov QWORD PTR [rdi+8064], r12
	mov QWORD PTR [rdi+8072], r13
	mov r12, rsi
	mov esi, 8080
	mov edx, 8032
	mov ecx, 8032
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8128
	mov edx, 8080
	mov ecx, 8032
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+968], rax
	mov ebx, 2
	mov rax, rbx
	sub rax, 1
	mov ecx, 240
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdx+88], rax
	mov rax, QWORD PTR [rdi+8032]
	mov QWORD PTR [rdx+96], rax
	mov rax, QWORD PTR [rdi+8040]
	mov QWORD PTR [rdx+104], rax
	mov rax, QWORD PTR [rdi+8048]
	mov QWORD PTR [rdx+112], rax
	mov rax, QWORD PTR [rdi+8056]
	mov QWORD PTR [rdx+120], rax
	mov rax, QWORD PTR [rdi+8064]
	mov QWORD PTR [rdx+128], rax
	mov rax, QWORD PTR [rdi+8072]
	mov QWORD PTR [rdx+136], rax
	mov rax, QWORD PTR [rdi+8080]
	mov QWORD PTR [rdx+144], rax
	mov rax, QWORD PTR [rdi+8088]
	mov QWORD PTR [rdx+152], rax
	mov rax, QWORD PTR [rdi+8096]
	mov QWORD PTR [rdx+160], rax
	mov rax, QWORD PTR [rdi+8104]
	mov QWORD PTR [rdx+168], rax
	mov rax, QWORD PTR [rdi+8112]
	mov QWORD PTR [rdx+176], rax
	mov rax, QWORD PTR [rdi+8120]
	mov QWORD PTR [rdx+184], rax
	mov rax, QWORD PTR [rdi+8128]
	mov QWORD PTR [rdx+192], rax
	mov rax, QWORD PTR [rdi+8136]
	mov QWORD PTR [rdx+200], rax
	mov rax, QWORD PTR [rdi+8144]
	mov QWORD PTR [rdx+208], rax
	mov rax, QWORD PTR [rdi+8152]
	mov QWORD PTR [rdx+216], rax
	mov rax, QWORD PTR [rdi+8160]
	mov QWORD PTR [rdx+224], rax
	mov rax, QWORD PTR [rdi+8168]
	mov QWORD PTR [rdx+232], rax
22:
	add rbx, 1
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+7936]
	sbb r9, QWORD PTR [rdi+7944]
	sbb r10, QWORD PTR [rdi+7952]
	sbb r11, QWORD PTR [rdi+7960]
	sbb r12, QWORD PTR [rdi+7968]
	sbb r13, QWORD PTR [rdi+7976]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1168], r8
	mov QWORD PTR [rdi+1176], r9
	mov QWORD PTR [rdi+1184], r10
	mov QWORD PTR [rdi+1192], r11
	mov QWORD PTR [rdi+1200], r12
	mov QWORD PTR [rdi+1208], r13
	mov r12, rsi
	mov esi, 1216
	mov edx, 1168
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8032
	mov edx, 8032
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 880
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 7936
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+928]
	mov r9, QWORD PTR [rdi+936]
	mov r10, QWORD PTR [rdi+944]
	mov r11, QWORD PTR [rdi+952]
	mov r12, QWORD PTR [rdi+960]
	mov r13, QWORD PTR [rdi+968]
	sub r8, QWORD PTR [rdi+7984]
	sbb r9, QWORD PTR [rdi+7992]
	sbb r10, QWORD PTR [rdi+8000]
	sbb r11, QWORD PTR [rdi+8008]
	sbb r12, QWORD PTR [rdi+8016]
	sbb r13, QWORD PTR [rdi+8024]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov QWORD PTR [rdi+1376], r10
	mov QWORD PTR [rdi+1384], r11
	mov QWORD PTR [rdi+1392], r12
	mov QWORD PTR [rdi+1400], r13
	mov r12, rsi
	mov esi, 1408
	mov edx, 1360
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r12, rsi
	mov esi, 928
	mov edx, 928
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	sub r8, QWORD PTR [rdi+880]
	sbb r9, QWORD PTR [rdi+888]
	sbb r10, QWORD PTR [rdi+896]
	sbb r11, QWORD PTR [rdi+904]
	sbb r12, QWORD PTR [rdi+912]
	sbb r13, QWORD PTR [rdi+920]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+7936], r8
	mov QWORD PTR [rdi+7944], r9
	mov QWORD PTR [rdi+7952], r10
	mov QWORD PTR [rdi+7960], r11
	mov QWORD PTR [rdi+7968], r12
	mov QWORD PTR [rdi+7976], r13
	mov r8, QWORD PTR [rdi+7936]
	mov r9, QWORD PTR [rdi+7944]
	mov r10, QWORD PTR [rdi+7952]
	mov r11, QWORD PTR [rdi+7960]
	mov r12, QWORD PTR [rdi+7968]
	mov r13, QWORD PTR [rdi+7976]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+7936], r8
	mov QWORD PTR [rdi+7944], r9
	mov QWORD PTR [rdi+7952], r10
	mov QWORD PTR [rdi+7960], r11
	mov QWORD PTR [rdi+7968], r12
	mov QWORD PTR [rdi+7976], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+7936]
	sbb r9, QWORD PTR [rdi+7944]
	sbb r10, QWORD PTR [rdi+7952]
	sbb r11, QWORD PTR [rdi+7960]
	sbb r12, QWORD PTR [rdi+7968]
	sbb r13, QWORD PTR [rdi+7976]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+7984], r8
	mov QWORD PTR [rdi+7992], r9
	mov QWORD PTR [rdi+8000], r10
	mov QWORD PTR [rdi+8008], r11
	mov QWORD PTR [rdi+8016], r12
	mov QWORD PTR [rdi+8024], r13
	mov r12, rsi
	mov esi, 7984
	mov edx, 1360
	mov ecx, 7984
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+7984]
	mov r9, QWORD PTR [rdi+7992]
	mov r10, QWORD PTR [rdi+8000]
	mov r11, QWORD PTR [rdi+8008]
	mov r12, QWORD PTR [rdi+8016]
	mov r13, QWORD PTR [rdi+8024]
	sub r8, QWORD PTR [rdi+928]
	sbb r9, QWORD PTR [rdi+936]
	sbb r10, QWORD PTR [rdi+944]
	sbb r11, QWORD PTR [rdi+952]
	sbb r12, QWORD PTR [rdi+960]
	sbb r13, QWORD PTR [rdi+968]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+7984], r8
	mov QWORD PTR [rdi+7992], r9
	mov QWORD PTR [rdi+8000], r10
	mov QWORD PTR [rdi+8008], r11
	mov QWORD PTR [rdi+8016], r12
	mov QWORD PTR [rdi+8024], r13
	mov r12, rsi
	mov esi, 8080
	mov edx, 8080
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8128
	mov edx, 8080
	mov ecx, 8032
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rax, rbx
	sub rax, 1
	mov ecx, 240
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdx+88], rax
	mov rax, QWORD PTR [rdi+8032]
	mov QWORD PTR [rdx+96], rax
	mov rax, QWORD PTR [rdi+8040]
	mov QWORD PTR [rdx+104], rax
	mov rax, QWORD PTR [rdi+8048]
	mov QWORD PTR [rdx+112], rax
	mov rax, QWORD PTR [rdi+8056]
	mov QWORD PTR [rdx+120], rax
	mov rax, QWORD PTR [rdi+8064]
	mov QWORD PTR [rdx+128], rax
	mov rax, QWORD PTR [rdi+8072]
	mov QWORD PTR [rdx+136], rax
	mov rax, QWORD PTR [rdi+8080]
	mov QWORD PTR [rdx+144], rax
	mov rax, QWORD PTR [rdi+8088]
	mov QWORD PTR [rdx+152], rax
	mov rax, QWORD PTR [rdi+8096]
	mov QWORD PTR [rdx+160], rax
	mov rax, QWORD PTR [rdi+8104]
	mov QWORD PTR [rdx+168], rax
	mov rax, QWORD PTR [rdi+8112]
	mov QWORD PTR [rdx+176], rax
	mov rax, QWORD PTR [rdi+8120]
	mov QWORD PTR [rdx+184], rax
	mov rax, QWORD PTR [rdi+8128]
	mov QWORD PTR [rdx+192], rax
	mov rax, QWORD PTR [rdi+8136]
	mov QWORD PTR [rdx+200], rax
	mov rax, QWORD PTR [rdi+8144]
	mov QWORD PTR [rdx+208], rax
	mov rax, QWORD PTR [rdi+8152]
	mov QWORD PTR [rdx+216], rax
	mov rax, QWORD PTR [rdi+8160]
	mov QWORD PTR [rdx+224], rax
	mov rax, QWORD PTR [rdi+8168]
	mov QWORD PTR [rdx+232], rax
	cmp rbx, 16
	jne 22b
	mov r12, rsi
	mov esi, 4480
	mov edx, 4192
	mov ecx, 4432
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4720
	mov edx, 4480
	mov ecx, 4672
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4960
	mov edx, 4720
	mov ecx, 4912
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5200
	mov edx, 4960
	mov ecx, 5152
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5440
	mov edx, 5200
	mov ecx, 5392
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5680
	mov edx, 5440
	mov ecx, 5632
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5920
	mov edx, 5680
	mov ecx, 5872
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6160
	mov edx, 5920
	mov ecx, 6112
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6400
	mov edx, 6160
	mov ecx, 6352
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6640
	mov edx, 6400
	mov ecx, 6592
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6880
	mov edx, 6640
	mov ecx, 6832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7120
	mov edx, 6880
	mov ecx, 7072
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7360
	mov edx, 7120
	mov ecx, 7312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7600
	mov edx, 7360
	mov ecx, 7552
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 7600
	mov ecx, 7792
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+3568]
	mov QWORD PTR [rdi+3008], rax
	mov rax, QWORD PTR [rdi+3576]
	mov QWORD PTR [rdi+3016], rax
	mov rax, QWORD PTR [rdi+3584]
	mov QWORD PTR [rdi+3024], rax
	mov rax, QWORD PTR [rdi+3592]
	mov QWORD PTR [rdi+3032], rax
	mov rax, QWORD PTR [rdi+3600]
	mov QWORD PTR [rdi+3040], rax
	mov rax, QWORD PTR [rdi+3608]
	mov QWORD PTR [rdi+3048], rax
	mov rax, QWORD PTR [rdi+3616]
	mov QWORD PTR [rdi+3056], rax
	mov rax, QWORD PTR [rdi+3624]
	mov QWORD PTR [rdi+3064], rax
	mov rax, QWORD PTR [rdi+3632]
	mov QWORD PTR [rdi+3072], rax
	mov rax, QWORD PTR [rdi+3640]
	mov QWORD PTR [rdi+3080], rax
	mov rax, QWORD PTR [rdi+3648]
	mov QWORD PTR [rdi+3088], rax
	mov rax, QWORD PTR [rdi+3656]
	mov QWORD PTR [rdi+3096], rax
	mov rax, QWORD PTR [rdi+3664]
	mov QWORD PTR [rdi+3104], rax
	mov rax, QWORD PTR [rdi+3672]
	mov QWORD PTR [rdi+3112], rax
	mov rax, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3120], rax
	mov rax, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3128], rax
	mov rax, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3136], rax
	mov rax, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3144], rax
	mov rax, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3152], rax
	mov rax, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3160], rax
	mov rax, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3168], rax
	mov rax, QWORD PTR [rdi+3736]
	mov QWORD PTR [rdi+3176], rax
	mov rax, QWORD PTR [rdi+3744]
	mov QWORD PTR [rdi+3184], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3192], rax
	mov rax, QWORD PTR [rdi+3760]
	mov QWORD PTR [rdi+3200], rax
	mov rax, QWORD PTR [rdi+3768]
	mov QWORD PTR [rdi+3208], rax
	mov rax, QWORD PTR [rdi+3776]
	mov QWORD PTR [rdi+3216], rax
	mov rax, QWORD PTR [rdi+3784]
	mov QWORD PTR [rdi+3224], rax
	mov rax, QWORD PTR [rdi+3792]
	mov QWORD PTR [rdi+3232], rax
	mov rax, QWORD PTR [rdi+3800]
	mov QWORD PTR [rdi+3240], rax
	mov rax, QWORD PTR [rdi+3808]
	mov QWORD PTR [rdi+3248], rax
	mov rax, QWORD PTR [rdi+3816]
	mov QWORD PTR [rdi+3256], rax
	mov rax, QWORD PTR [rdi+3824]
	mov QWORD PTR [rdi+3264], rax
	mov rax, QWORD PTR [rdi+3832]
	mov QWORD PTR [rdi+3272], rax
	mov rax, QWORD PTR [rdi+3840]
	mov QWORD PTR [rdi+3280], rax
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+3288], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+3296], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+3304], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+3312], rax
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+3320], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+3328], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7936], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7944], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7952], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7960], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7968], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7976], rax
	mov rax, QWORD PTR [rdi+3288]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+3296]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+3304]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+3312]
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [rdi+3320]
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [rdi+3328]
	mov QWORD PTR [rdi+1544], rax
	mov rax, QWORD PTR [rdi+3008]
	mov QWORD PTR [rdi+3568], rax
	mov rax, QWORD PTR [rdi+3016]
	mov QWORD PTR [rdi+3576], rax
	mov rax, QWORD PTR [rdi+3024]
	mov QWORD PTR [rdi+3584], rax
	mov rax, QWORD PTR [rdi+3032]
	mov QWORD PTR [rdi+3592], rax
	mov rax, QWORD PTR [rdi+3040]
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+3048]
	mov QWORD PTR [rdi+3608], rax
	mov rax, QWORD PTR [rdi+3056]
	mov QWORD PTR [rdi+3616], rax
	mov rax, QWORD PTR [rdi+3064]
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+3072]
	mov QWORD PTR [rdi+3632], rax
	mov rax, QWORD PTR [rdi+3080]
	mov QWORD PTR [rdi+3640], rax
	mov rax, QWORD PTR [rdi+3088]
	mov QWORD PTR [rdi+3648], rax
	mov rax, QWORD PTR [rdi+3096]
	mov QWORD PTR [rdi+3656], rax
	mov rax, QWORD PTR [rdi+3104]
	mov QWORD PTR [rdi+3664], rax
	mov rax, QWORD PTR [rdi+3112]
	mov QWORD PTR [rdi+3672], rax
	mov rax, QWORD PTR [rdi+3120]
	mov QWORD PTR [rdi+3680], rax
	mov rax, QWORD PTR [rdi+3128]
	mov QWORD PTR [rdi+3688], rax
	mov rax, QWORD PTR [rdi+3136]
	mov QWORD PTR [rdi+3696], rax
	mov rax, QWORD PTR [rdi+3144]
	mov QWORD PTR [rdi+3704], rax
	mov rax, QWORD PTR [rdi+3152]
	mov QWORD PTR [rdi+3712], rax
	mov rax, QWORD PTR [rdi+3160]
	mov QWORD PTR [rdi+3720], rax
	mov rax, QWORD PTR [rdi+3168]
	mov QWORD PTR [rdi+3728], rax
	mov rax, QWORD PTR [rdi+3176]
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3184]
	mov QWORD PTR [rdi+3744], rax
	mov rax, QWORD PTR [rdi+3192]
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3200]
	mov QWORD PTR [rdi+3760], rax
	mov rax, QWORD PTR [rdi+3208]
	mov QWORD PTR [rdi+3768], rax
	mov rax, QWORD PTR [rdi+3216]
	mov QWORD PTR [rdi+3776], rax
	mov rax, QWORD PTR [rdi+3224]
	mov QWORD PTR [rdi+3784], rax
	mov rax, QWORD PTR [rdi+3232]
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3240]
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3248]
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3256]
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3264]
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3272]
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3280]
	mov QWORD PTR [rdi+3840], rax
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 7600
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7792
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7696
	mov edx, 7696
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7744
	mov edx, 7744
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 7360
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7552
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7456
	mov edx, 7456
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7504
	mov edx, 7504
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 7120
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7216
	mov edx, 7216
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7264
	mov edx, 7264
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7072
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6976
	mov edx, 6976
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7024
	mov edx, 7024
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6640
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6736
	mov edx, 6736
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6784
	mov edx, 6784
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6400
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6592
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6496
	mov edx, 6496
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6544
	mov edx, 6544
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6160
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6352
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6256
	mov edx, 6256
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6304
	mov edx, 6304
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5920
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6112
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6016
	mov edx, 6016
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6064
	mov edx, 6064
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5680
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5872
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5776
	mov edx, 5776
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5824
	mov edx, 5824
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5440
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5632
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5536
	mov edx, 5536
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5584
	mov edx, 5584
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5200
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5392
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5296
	mov edx, 5296
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5344
	mov edx, 5344
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4960
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5152
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5056
	mov edx, 5056
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5104
	mov edx, 5104
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4720
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4912
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4816
	mov edx, 4816
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4864
	mov edx, 4864
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4480
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4672
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4576
	mov edx, 4576
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4624
	mov edx, 4624
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4192
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4432
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4336
	mov edx, 4336
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4384
	mov edx, 4384
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 7936
	mov ecx, 7936
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4096
	mov edx, 4096
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 7936
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4144
	mov edx, 4144
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rdx, rdi
	add rdx, 4096
	mov ecx, 16
23:
	movabs rax, -4294967295
	mov QWORD PTR [rdx+96], rax
	mov eax, -1
	mov QWORD PTR [rdx+104], rax
	mov eax, 1
	mov QWORD PTR [rdx+112], rax
	xor eax, eax
	mov QWORD PTR [rdx+120], rax
	mov QWORD PTR [rdx+128], rax
	mov QWORD PTR [rdx+136], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdx+144], rax
	mov eax, -1
	mov QWORD PTR [rdx+152], rax
	mov eax, 1
	mov QWORD PTR [rdx+160], rax
	xor eax, eax
	mov QWORD PTR [rdx+168], rax
	mov QWORD PTR [rdx+176], rax
	mov QWORD PTR [rdx+184], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdx+192], rax
	mov eax, -1
	mov QWORD PTR [rdx+200], rax
	mov eax, 1
	mov QWORD PTR [rdx+208], rax
	xor eax, eax
	mov QWORD PTR [rdx+216], rax
	mov QWORD PTR [rdx+224], rax
	mov QWORD PTR [rdx+232], rax
	add rdx, 240
	sub rcx, 1
	jne 23b
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+872], rax
	mov ebx, 78
24:
	sub rbx, 1
	cmp rbx, 77
	je 25f
	add rbx, 20480
26:
	call {vg_p384_double_in}
	sub rbx, 4096
	cmp rbx, 4096
	jae 26b
25:
	mov rax, rbx
	mov ecx, 5
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3572]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3571]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3570]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3569]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3568]
	add rax, rdx
	sub rax, 16
	mov rdx, rax
	shr rdx, 63
	xor r8d, r8d
	sub r8, rdx
	xor rax, r8
	sub rax, r8
	mov r8, rax
	mov rdx, rdi
	add rdx, 4096
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	mov ecx, 1
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+16]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+32]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+48]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+64]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+80]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 2
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+240]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+256]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+272]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+288]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+304]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+320]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 3
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+480]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+496]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+512]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+528]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+544]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+560]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 4
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+720]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+736]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+752]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+768]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+784]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+800]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 5
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+960]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+976]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+992]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1008]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1024]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1040]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 6
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1200]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1216]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1232]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1248]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1264]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1280]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 7
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1440]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1456]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1472]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1488]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1504]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1520]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 8
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1680]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1696]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1712]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1728]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1744]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1760]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 9
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1920]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1936]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1952]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1968]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1984]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2000]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 10
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2160]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2176]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2192]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2208]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2224]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2240]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 11
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2400]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2416]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2432]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2448]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2464]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2480]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 12
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2640]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2656]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2672]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2688]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2704]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2720]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 13
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2880]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2896]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2912]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2928]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2944]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2960]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 14
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+3120]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3136]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3152]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3168]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3184]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3200]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 15
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+3360]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3376]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3392]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3408]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3424]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3440]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 16
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+3600]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3616]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3632]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3648]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3664]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3680]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu XMMWORD PTR [rdi+7936], xmm0
	movdqu XMMWORD PTR [rdi+7952], xmm1
	movdqu XMMWORD PTR [rdi+7968], xmm2
	movdqu XMMWORD PTR [rdi+7984], xmm3
	movdqu XMMWORD PTR [rdi+8000], xmm4
	movdqu XMMWORD PTR [rdi+8016], xmm5
	movabs rax, -4294967295
	mov QWORD PTR [rdi+8032], rax
	mov eax, -1
	mov QWORD PTR [rdi+8040], rax
	mov eax, 1
	mov QWORD PTR [rdi+8048], rax
	xor eax, eax
	mov QWORD PTR [rdi+8056], rax
	mov QWORD PTR [rdi+8064], rax
	mov QWORD PTR [rdi+8072], rax
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+7984]
	sbb r9, QWORD PTR [rdi+7992]
	sbb r10, QWORD PTR [rdi+8000]
	sbb r11, QWORD PTR [rdi+8008]
	sbb r12, QWORD PTR [rdi+8016]
	sbb r13, QWORD PTR [rdi+8024]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1504], r8
	mov QWORD PTR [rdi+1512], r9
	mov QWORD PTR [rdi+1520], r10
	mov QWORD PTR [rdi+1528], r11
	mov QWORD PTR [rdi+1536], r12
	mov QWORD PTR [rdi+1544], r13
	mov rax, rbx
	mov ecx, 5
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+3572]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+7984]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+7984], rax
	mov rax, QWORD PTR [rdi+7992]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+7992], rax
	mov rax, QWORD PTR [rdi+8000]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8000], rax
	mov rax, QWORD PTR [rdi+8008]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8008], rax
	mov rax, QWORD PTR [rdi+8016]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8016], rax
	mov rax, QWORD PTR [rdi+8024]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8024], rax
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 7936
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 832
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 7984
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1216]
	mov r9, QWORD PTR [rdi+1224]
	mov r10, QWORD PTR [rdi+1232]
	mov r11, QWORD PTR [rdi+1240]
	mov r12, QWORD PTR [rdi+1248]
	mov r13, QWORD PTR [rdi+1256]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	sub r8, QWORD PTR [rdi+784]
	sbb r9, QWORD PTR [rdi+792]
	sbb r10, QWORD PTR [rdi+800]
	sbb r11, QWORD PTR [rdi+808]
	sbb r12, QWORD PTR [rdi+816]
	sbb r13, QWORD PTR [rdi+824]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r12, rsi
	mov esi, 1312
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 1216
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 736
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1312]
	adc r9, QWORD PTR [rdi+1320]
	adc r10, QWORD PTR [rdi+1328]
	adc r11, QWORD PTR [rdi+1336]
	adc r12, QWORD PTR [rdi+1344]
	adc r13, QWORD PTR [rdi+1352]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1408]
	sbb r9, QWORD PTR [rdi+1416]
	sbb r10, QWORD PTR [rdi+1424]
	sbb r11, QWORD PTR [rdi+1432]
	sbb r12, QWORD PTR [rdi+1440]
	sbb r13, QWORD PTR [rdi+1448]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	sub r8, QWORD PTR [rdi+880]
	sbb r9, QWORD PTR [rdi+888]
	sbb r10, QWORD PTR [rdi+896]
	sbb r11, QWORD PTR [rdi+904]
	sbb r12, QWORD PTR [rdi+912]
	sbb r13, QWORD PTR [rdi+920]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r12, rsi
	mov esi, 1312
	mov edx, 1264
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 784
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov r12, rsi
	mov esi, 976
	mov edx, 832
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+832]
	or rax, QWORD PTR [rdi+840]
	or rax, QWORD PTR [rdi+848]
	or rax, QWORD PTR [rdi+856]
	or rax, QWORD PTR [rdi+864]
	or rax, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+7936]
	mov rdx, QWORD PTR [rdi+880]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+7944]
	mov rdx, QWORD PTR [rdi+888]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+7952]
	mov rdx, QWORD PTR [rdi+896]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+7960]
	mov rdx, QWORD PTR [rdi+904]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+7968]
	mov rdx, QWORD PTR [rdi+912]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+7976]
	mov rdx, QWORD PTR [rdi+920]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+7984]
	mov rdx, QWORD PTR [rdi+928]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+7992]
	mov rdx, QWORD PTR [rdi+936]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+8000]
	mov rdx, QWORD PTR [rdi+944]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+8008]
	mov rdx, QWORD PTR [rdi+952]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+8016]
	mov rdx, QWORD PTR [rdi+960]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+8024]
	mov rdx, QWORD PTR [rdi+968]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+8032]
	mov rdx, QWORD PTR [rdi+976]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+8040]
	mov rdx, QWORD PTR [rdi+984]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+8048]
	mov rdx, QWORD PTR [rdi+992]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+8056]
	mov rdx, QWORD PTR [rdi+1000]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+8064]
	mov rdx, QWORD PTR [rdi+1008]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+8072]
	mov rdx, QWORD PTR [rdi+1016]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1016], rax
	mov rax, rbx
	mov ecx, 5
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3572]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3571]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3570]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3569]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3568]
	add rax, rdx
	sub rax, 16
	mov rdx, rax
	shr rdx, 63
	xor r8d, r8d
	sub r8, rdx
	xor rax, r8
	sub rax, r8
	mov r8, rax
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+880]
	mov rdx, QWORD PTR [rdi+736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+888]
	mov rdx, QWORD PTR [rdi+744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+896]
	mov rdx, QWORD PTR [rdi+752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+904]
	mov rdx, QWORD PTR [rdi+760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+912]
	mov rdx, QWORD PTR [rdi+768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+920]
	mov rdx, QWORD PTR [rdi+776]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+928]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+936]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+944]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+952]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+960]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+968]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+976]
	mov rdx, QWORD PTR [rdi+832]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+984]
	mov rdx, QWORD PTR [rdi+840]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+992]
	mov rdx, QWORD PTR [rdi+848]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1000]
	mov rdx, QWORD PTR [rdi+856]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1008]
	mov rdx, QWORD PTR [rdi+864]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1016]
	mov rdx, QWORD PTR [rdi+872]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+872], rax
	test rbx, rbx
	jne 24b
	mov rax, QWORD PTR [rdi+832]
	or rax, QWORD PTR [rdi+840]
	or rax, QWORD PTR [rdi+848]
	or rax, QWORD PTR [rdi+856]
	or rax, QWORD PTR [rdi+864]
	or rax, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+216]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+232]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+248]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	xor rcx, -1
	movabs rax, -4294967295
	and rax, rcx
	or rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+784], rax
	mov eax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+792], rax
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+800], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+808], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+816], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+824], rax
	mov r12, rsi
	mov esi, 736
	mov edx, 736
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 1168
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r12, rsi
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+1600]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1608]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1616]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1624]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1632]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1640]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2176]
	mov rax, QWORD PTR [rdi+1744]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+1752]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1760]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1768]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1776]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	add rsp, 8
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	ret
	.p2align 6
