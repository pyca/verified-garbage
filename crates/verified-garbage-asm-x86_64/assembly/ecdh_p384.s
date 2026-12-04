// The functions of `src/ecdh_p384.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_p384_ifma:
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
	call {vg_p384_bits_p}
	call {vg_p384_bits_n}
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 2128
	mov ecx, 2128
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 1888
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8128
	mov edx, 8080
	mov ecx, 8032
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+7936], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+7944], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+7952], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+7960], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+7968], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+7976], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+7984], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+7992], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+8000], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+8008], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+8016], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+8024], rax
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8032
	mov edx, 8032
	mov ecx, 1168
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 880
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 7936
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8128
	mov edx, 8080
	mov ecx, 8032
	call {vg_p384_mul_mod_p_adx}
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4720
	mov edx, 4480
	mov ecx, 4672
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4960
	mov edx, 4720
	mov ecx, 4912
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5200
	mov edx, 4960
	mov ecx, 5152
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5440
	mov edx, 5200
	mov ecx, 5392
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5680
	mov edx, 5440
	mov ecx, 5632
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5920
	mov edx, 5680
	mov ecx, 5872
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6160
	mov edx, 5920
	mov ecx, 6112
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6400
	mov edx, 6160
	mov ecx, 6352
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6640
	mov edx, 6400
	mov ecx, 6592
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6880
	mov edx, 6640
	mov ecx, 6832
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7120
	mov edx, 6880
	mov ecx, 7072
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7360
	mov edx, 7120
	mov ecx, 7312
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7600
	mov edx, 7360
	mov ecx, 7552
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 7600
	mov ecx, 7792
	call {vg_p384_mul_mod_p_adx}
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7792
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7696
	mov edx, 7696
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7744
	mov edx, 7744
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 7360
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7552
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7456
	mov edx, 7456
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7504
	mov edx, 7504
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 7120
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7312
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7216
	mov edx, 7216
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7264
	mov edx, 7264
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7072
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6976
	mov edx, 6976
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7024
	mov edx, 7024
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6640
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6832
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6736
	mov edx, 6736
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6784
	mov edx, 6784
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6400
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6592
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6496
	mov edx, 6496
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6544
	mov edx, 6544
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6160
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6352
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6256
	mov edx, 6256
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6304
	mov edx, 6304
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5920
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6112
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6016
	mov edx, 6016
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6064
	mov edx, 6064
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5680
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5872
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5776
	mov edx, 5776
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5824
	mov edx, 5824
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5440
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5632
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5536
	mov edx, 5536
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5584
	mov edx, 5584
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5200
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5392
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5296
	mov edx, 5296
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5344
	mov edx, 5344
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4960
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5152
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5056
	mov edx, 5056
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5104
	mov edx, 5104
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4720
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4912
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4816
	mov edx, 4816
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4864
	mov edx, 4864
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4480
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4672
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4576
	mov edx, 4576
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4624
	mov edx, 4624
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4192
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4432
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4336
	mov edx, 4336
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4384
	mov edx, 4384
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 7936
	mov ecx, 7936
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4096
	mov edx, 4096
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 7936
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4144
	mov edx, 4144
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov eax, 1
	mov QWORD PTR [rdi+928], rax
	xor eax, eax
	mov QWORD PTR [rdi+936], rax
	mov QWORD PTR [rdi+944], rax
	mov QWORD PTR [rdi+952], rax
	mov QWORD PTR [rdi+960], rax
	mov QWORD PTR [rdi+968], rax
	mov r12, rsi
	mov esi, 4096
	mov edx, 4096
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4144
	mov edx, 4144
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4336
	mov edx, 4336
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4384
	mov edx, 4384
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4576
	mov edx, 4576
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4624
	mov edx, 4624
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4816
	mov edx, 4816
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4864
	mov edx, 4864
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5056
	mov edx, 5056
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5104
	mov edx, 5104
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5296
	mov edx, 5296
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5344
	mov edx, 5344
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5536
	mov edx, 5536
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5584
	mov edx, 5584
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5776
	mov edx, 5776
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5824
	mov edx, 5824
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6016
	mov edx, 6016
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6064
	mov edx, 6064
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6256
	mov edx, 6256
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6304
	mov edx, 6304
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6496
	mov edx, 6496
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6544
	mov edx, 6544
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6736
	mov edx, 6736
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6784
	mov edx, 6784
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6976
	mov edx, 6976
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7024
	mov edx, 7024
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7216
	mov edx, 7216
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7264
	mov edx, 7264
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7456
	mov edx, 7456
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7504
	mov edx, 7504
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7696
	mov edx, 7696
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7744
	mov edx, 7744
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	movabs rax, 4611756387171549184
	mov QWORD PTR [rdi+3296], rax
	mov QWORD PTR [rdi+3304], rax
	mov QWORD PTR [rdi+3312], rax
	mov QWORD PTR [rdi+3320], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+3328], rax
	mov QWORD PTR [rdi+3336], rax
	mov QWORD PTR [rdi+3344], rax
	mov QWORD PTR [rdi+3352], rax
	movabs rax, 4611615649683177472
	mov QWORD PTR [rdi+3360], rax
	mov QWORD PTR [rdi+3368], rax
	mov QWORD PTR [rdi+3376], rax
	mov QWORD PTR [rdi+3384], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3392], rax
	mov QWORD PTR [rdi+3400], rax
	mov QWORD PTR [rdi+3408], rax
	mov QWORD PTR [rdi+3416], rax
	mov rax, -1
	mov QWORD PTR [rdi+3424], rax
	mov QWORD PTR [rdi+3432], rax
	xor eax, eax
	mov QWORD PTR [rdi+3440], rax
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3456], rax
	mov rax, -1
	mov QWORD PTR [rdi+3464], rax
	mov QWORD PTR [rdi+3472], rax
	xor eax, eax
	mov QWORD PTR [rdi+3480], rax
	mov rax, -1
	mov QWORD PTR [rdi+3488], rax
	xor eax, eax
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov rax, -1
	mov QWORD PTR [rdi+3520], rax
	xor eax, eax
	mov QWORD PTR [rdi+3528], rax
	mov r10, rdi
	add r10, 3296
	vpxorq ymm0, ymm0, ymm0
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm0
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
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
	call {vg_p384_sqr4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm17
	vpermq ymm20, ymm0, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
	vpermq ymm20, ymm1, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm17
	vpermq ymm20, ymm2, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm17
	vpermq ymm20, ymm3, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm17
	vpermq ymm20, ymm4, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm17
	vpermq ymm20, ymm5, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm17
	vpermq ymm20, ymm6, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm17
	vpermq ymm20, ymm7, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm21
	xor eax, eax
	mov QWORD PTR [rdi+2264], rax
	mov ebx, 77
23:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 5
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3573]
	add rax, rdx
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
	mov rdx, rax
	shr rdx, 4
	sub rdx, 1
	xor rax, rdx
	and rax, 15
	add rax, 1
	mov r8, rax
	mov rdx, rdi
	add rdx, 4096
	vmovq xmm13, r8
	vpbroadcastd ymm13, xmm13
	mov ecx, 1
	vmovq xmm12, rcx
	vpbroadcastd ymm12, xmm12
	vmovdqa ymm14, ymm12
	vpxor ymm0, ymm0, ymm0
	vpxor ymm1, ymm1, ymm1
	vpxor ymm2, ymm2, ymm2
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+32]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+64]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+240]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+272]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+304]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+480]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+512]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+544]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+720]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+752]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+784]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+960]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+992]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1024]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1200]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1232]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1264]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1440]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1472]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1504]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1680]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1712]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1744]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1920]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1952]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1984]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2160]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2192]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2224]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2400]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2432]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2464]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2640]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2672]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2704]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2880]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2912]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2944]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3120]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3152]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3184]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3360]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3392]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3424]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3600]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3632]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3664]
	vpor ymm2, ymm2, ymm11
	vmovdqu YMMWORD PTR [rdi+7936], ymm0
	vmovdqu YMMWORD PTR [rdi+7968], ymm1
	vmovdqu YMMWORD PTR [rdi+8000], ymm2
	vzeroupper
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2752]
	vpermq ymm0, ymm0, 212
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2784]
	vpermq ymm1, ymm1, 212
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2816]
	vpermq ymm2, ymm2, 212
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2848]
	vpermq ymm3, ymm3, 212
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2880]
	vpermq ymm4, ymm4, 212
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2912]
	vpermq ymm5, ymm5, 212
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2944]
	vpermq ymm6, ymm6, 212
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2976]
	vpermq ymm7, ymm7, 212
	mov r11d, 5
24:
	call {vg_p384_sqr4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+152]
	vpermq ymm10, ymm0, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2496]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vpandq ymm10, ymm10, ymm30
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm0, ymm0, ymm10
	vpsubq ymm0, ymm0, ymm11
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm10, ymm1, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2528]
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vpandq ymm10, ymm10, ymm30
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm1, ymm1, ymm10
	vpsubq ymm1, ymm1, ymm11
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm10, ymm2, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2560]
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vpandq ymm10, ymm10, ymm30
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm2, ymm2, ymm10
	vpsubq ymm2, ymm2, ymm11
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm10, ymm3, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2592]
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vpandq ymm10, ymm10, ymm30
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm3, ymm3, ymm10
	vpsubq ymm3, ymm3, ymm11
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm10, ymm4, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2624]
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vpandq ymm10, ymm10, ymm30
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm4, ymm4, ymm10
	vpsubq ymm4, ymm4, ymm11
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm10, ymm5, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2656]
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vpandq ymm10, ymm10, ymm30
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm5, ymm5, ymm10
	vpsubq ymm5, ymm5, ymm11
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm10, ymm6, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2688]
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vpandq ymm10, ymm10, ymm30
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm6, ymm6, ymm10
	vpsubq ymm6, ymm6, ymm11
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm10, ymm7, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2720]
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vpandq ymm10, ymm10, ymm30
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm7, ymm7, ymm10
	vpsubq ymm7, ymm7, ymm11
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	call {vg_p384_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vpermq ymm12, ymm0, 85
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3008]
	vpsubq ymm10, ymm0, ymm16
	vpermq ymm13, ymm13, 0
	vpermq ymm10, ymm10, 170
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2496]
	vpsllq ymm15, ymm12, 3
	vpsubq ymm10, ymm10, ymm12
	vpandq ymm14, ymm14, ymm30
	vpaddq ymm15, ymm15, ymm13
	vpaddq ymm11, ymm10, ymm10
	vpsubq ymm15, ymm15, ymm14
	vpaddq ymm10, ymm11, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm15
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm10, ymm10, ymm13
	vpandq ymm16, ymm16, ymm29
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm10, ymm10, ymm16
	vpternlogq ymm10, ymm0, ymm30, 216
	vmovdqa64 ymm0, ymm10
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm10
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vpermq ymm12, ymm1, 85
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3040]
	vpsubq ymm10, ymm1, ymm16
	vpermq ymm13, ymm13, 0
	vpermq ymm10, ymm10, 170
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2528]
	vpsllq ymm15, ymm12, 3
	vpsubq ymm10, ymm10, ymm12
	vpandq ymm14, ymm14, ymm30
	vpaddq ymm15, ymm15, ymm13
	vpaddq ymm11, ymm10, ymm10
	vpsubq ymm15, ymm15, ymm14
	vpaddq ymm10, ymm11, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm15
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm10, ymm10, ymm13
	vpandq ymm16, ymm16, ymm29
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm10, ymm10, ymm16
	vpternlogq ymm10, ymm1, ymm30, 216
	vmovdqa64 ymm1, ymm10
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm10
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vpermq ymm12, ymm2, 85
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3072]
	vpsubq ymm10, ymm2, ymm16
	vpermq ymm13, ymm13, 0
	vpermq ymm10, ymm10, 170
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2560]
	vpsllq ymm15, ymm12, 3
	vpsubq ymm10, ymm10, ymm12
	vpandq ymm14, ymm14, ymm30
	vpaddq ymm15, ymm15, ymm13
	vpaddq ymm11, ymm10, ymm10
	vpsubq ymm15, ymm15, ymm14
	vpaddq ymm10, ymm11, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm15
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm10, ymm10, ymm13
	vpandq ymm16, ymm16, ymm29
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm10, ymm10, ymm16
	vpternlogq ymm10, ymm2, ymm30, 216
	vmovdqa64 ymm2, ymm10
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm10
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vpermq ymm12, ymm3, 85
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3104]
	vpsubq ymm10, ymm3, ymm16
	vpermq ymm13, ymm13, 0
	vpermq ymm10, ymm10, 170
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2592]
	vpsllq ymm15, ymm12, 3
	vpsubq ymm10, ymm10, ymm12
	vpandq ymm14, ymm14, ymm30
	vpaddq ymm15, ymm15, ymm13
	vpaddq ymm11, ymm10, ymm10
	vpsubq ymm15, ymm15, ymm14
	vpaddq ymm10, ymm11, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm15
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm10, ymm10, ymm13
	vpandq ymm16, ymm16, ymm29
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm10, ymm10, ymm16
	vpternlogq ymm10, ymm3, ymm30, 216
	vmovdqa64 ymm3, ymm10
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm10
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vpermq ymm12, ymm4, 85
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3136]
	vpsubq ymm10, ymm4, ymm16
	vpermq ymm13, ymm13, 0
	vpermq ymm10, ymm10, 170
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2624]
	vpsllq ymm15, ymm12, 3
	vpsubq ymm10, ymm10, ymm12
	vpandq ymm14, ymm14, ymm30
	vpaddq ymm15, ymm15, ymm13
	vpaddq ymm11, ymm10, ymm10
	vpsubq ymm15, ymm15, ymm14
	vpaddq ymm10, ymm11, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm15
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm10, ymm10, ymm13
	vpandq ymm16, ymm16, ymm29
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm10, ymm10, ymm16
	vpternlogq ymm10, ymm4, ymm30, 216
	vmovdqa64 ymm4, ymm10
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm10
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vpermq ymm12, ymm5, 85
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3168]
	vpsubq ymm10, ymm5, ymm16
	vpermq ymm13, ymm13, 0
	vpermq ymm10, ymm10, 170
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2656]
	vpsllq ymm15, ymm12, 3
	vpsubq ymm10, ymm10, ymm12
	vpandq ymm14, ymm14, ymm30
	vpaddq ymm15, ymm15, ymm13
	vpaddq ymm11, ymm10, ymm10
	vpsubq ymm15, ymm15, ymm14
	vpaddq ymm10, ymm11, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm15
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm10, ymm10, ymm13
	vpandq ymm16, ymm16, ymm29
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm10, ymm10, ymm16
	vpternlogq ymm10, ymm5, ymm30, 216
	vmovdqa64 ymm5, ymm10
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm10
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vpermq ymm12, ymm6, 85
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3200]
	vpsubq ymm10, ymm6, ymm16
	vpermq ymm13, ymm13, 0
	vpermq ymm10, ymm10, 170
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2688]
	vpsllq ymm15, ymm12, 3
	vpsubq ymm10, ymm10, ymm12
	vpandq ymm14, ymm14, ymm30
	vpaddq ymm15, ymm15, ymm13
	vpaddq ymm11, ymm10, ymm10
	vpsubq ymm15, ymm15, ymm14
	vpaddq ymm10, ymm11, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm15
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm10, ymm10, ymm13
	vpandq ymm16, ymm16, ymm29
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm10, ymm10, ymm16
	vpternlogq ymm10, ymm6, ymm30, 216
	vmovdqa64 ymm6, ymm10
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm10
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vpermq ymm12, ymm7, 85
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3232]
	vpsubq ymm10, ymm7, ymm16
	vpermq ymm13, ymm13, 0
	vpermq ymm10, ymm10, 170
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2720]
	vpsllq ymm15, ymm12, 3
	vpsubq ymm10, ymm10, ymm12
	vpandq ymm14, ymm14, ymm30
	vpaddq ymm15, ymm15, ymm13
	vpaddq ymm11, ymm10, ymm10
	vpsubq ymm15, ymm15, ymm14
	vpaddq ymm10, ymm11, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm15
	vpandq ymm11, ymm11, ymm31
	vpsubq ymm10, ymm10, ymm13
	vpandq ymm16, ymm16, ymm29
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm10, ymm10, ymm16
	vpternlogq ymm10, ymm7, ymm30, 216
	vmovdqa64 ymm7, ymm10
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm10
	call {vg_p384_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+168]
	vpermq ymm10, ymm0, 2
	vpermq ymm11, ymm0, 87
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3008]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm13, ymm10, ymm12
	vpaddq ymm12, ymm10, ymm10
	vpaddq ymm10, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm10
	vpternlogq ymm13, ymm12, ymm29, 216
	vpternlogq ymm0, ymm13, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqa64 ymm0, ymm13
	vpermq ymm10, ymm1, 2
	vpermq ymm11, ymm1, 87
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3040]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm13, ymm10, ymm12
	vpaddq ymm12, ymm10, ymm10
	vpaddq ymm10, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm10
	vpternlogq ymm13, ymm12, ymm29, 216
	vpternlogq ymm1, ymm13, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vmovdqa64 ymm1, ymm13
	vpermq ymm10, ymm2, 2
	vpermq ymm11, ymm2, 87
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3072]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm13, ymm10, ymm12
	vpaddq ymm12, ymm10, ymm10
	vpaddq ymm10, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm10
	vpternlogq ymm13, ymm12, ymm29, 216
	vpternlogq ymm2, ymm13, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vmovdqa64 ymm2, ymm13
	vpermq ymm10, ymm3, 2
	vpermq ymm11, ymm3, 87
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3104]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm13, ymm10, ymm12
	vpaddq ymm12, ymm10, ymm10
	vpaddq ymm10, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm10
	vpternlogq ymm13, ymm12, ymm29, 216
	vpternlogq ymm3, ymm13, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vmovdqa64 ymm3, ymm13
	vpermq ymm10, ymm4, 2
	vpermq ymm11, ymm4, 87
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3136]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm13, ymm10, ymm12
	vpaddq ymm12, ymm10, ymm10
	vpaddq ymm10, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm10
	vpternlogq ymm13, ymm12, ymm29, 216
	vpternlogq ymm4, ymm13, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vmovdqa64 ymm4, ymm13
	vpermq ymm10, ymm5, 2
	vpermq ymm11, ymm5, 87
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3168]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm13, ymm10, ymm12
	vpaddq ymm12, ymm10, ymm10
	vpaddq ymm10, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm10
	vpternlogq ymm13, ymm12, ymm29, 216
	vpternlogq ymm5, ymm13, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vmovdqa64 ymm5, ymm13
	vpermq ymm10, ymm6, 2
	vpermq ymm11, ymm6, 87
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3200]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm13, ymm10, ymm12
	vpaddq ymm12, ymm10, ymm10
	vpaddq ymm10, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm10
	vpternlogq ymm13, ymm12, ymm29, 216
	vpternlogq ymm6, ymm13, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vmovdqa64 ymm6, ymm13
	vpermq ymm10, ymm7, 2
	vpermq ymm11, ymm7, 87
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3232]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm13, ymm10, ymm12
	vpaddq ymm12, ymm10, ymm10
	vpaddq ymm10, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm10
	vpternlogq ymm13, ymm12, ymm29, 216
	vpternlogq ymm7, ymm13, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	vmovdqa64 ymm7, ymm13
	sub r11, 1
	jne 24b
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2496]
	vpsubq ymm0, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm8, YMMWORD PTR [rdi+2240]
	vpternlogq ymm0, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2528]
	vpsubq ymm1, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2272]
	vpternlogq ymm1, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
	vpsubq ymm2, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm10, YMMWORD PTR [rdi+2304]
	vpternlogq ymm2, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2592]
	vpsubq ymm3, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2336]
	vpternlogq ymm3, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2624]
	vpsubq ymm4, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2368]
	vpternlogq ymm4, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2656]
	vpsubq ymm5, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm13, YMMWORD PTR [rdi+2400]
	vpternlogq ymm5, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2688]
	vpsubq ymm6, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2432]
	vpternlogq ymm6, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2720]
	vpsubq ymm7, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm15, YMMWORD PTR [rdi+2464]
	vpternlogq ymm7, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm0, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm0, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm8, ymm17
	vpternlogq ymm8, ymm18, ymm29, 216
	vmovdqa64 ymm0, ymm17
	vpternlogq ymm0, ymm19, ymm29, 216
	vpternlogq ymm0, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm1, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm1, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm9, ymm17
	vpternlogq ymm9, ymm18, ymm29, 216
	vmovdqa64 ymm1, ymm17
	vpternlogq ymm1, ymm19, ymm29, 216
	vpternlogq ymm1, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm2, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm2, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm10, ymm17
	vpternlogq ymm10, ymm18, ymm29, 216
	vmovdqa64 ymm2, ymm17
	vpternlogq ymm2, ymm19, ymm29, 216
	vpternlogq ymm2, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm3, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm3, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm11, ymm17
	vpternlogq ymm11, ymm18, ymm29, 216
	vmovdqa64 ymm3, ymm17
	vpternlogq ymm3, ymm19, ymm29, 216
	vpternlogq ymm3, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm4, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm4, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm12, ymm17
	vpternlogq ymm12, ymm18, ymm29, 216
	vmovdqa64 ymm4, ymm17
	vpternlogq ymm4, ymm19, ymm29, 216
	vpternlogq ymm4, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm5, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm5, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm13, ymm17
	vpternlogq ymm13, ymm18, ymm29, 216
	vmovdqa64 ymm5, ymm17
	vpternlogq ymm5, ymm19, ymm29, 216
	vpternlogq ymm5, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm6, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm6, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm14, ymm17
	vpternlogq ymm14, ymm18, ymm29, 216
	vmovdqa64 ymm6, ymm17
	vpternlogq ymm6, ymm19, ymm29, 216
	vpternlogq ymm6, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm7, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm7, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm15, ymm17
	vpternlogq ymm15, ymm18, ymm29, 216
	vmovdqa64 ymm7, ymm17
	vpternlogq ymm7, ymm19, ymm29, 216
	vpternlogq ymm7, ymm20, ymm30, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpaddq ymm16, ymm0, ymm0
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm0, 170
	vpermq ymm19, ymm0, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2496]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3008]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm0, ymm22
	vmovdqa64 ymm8, ymm19
	vpaddq ymm16, ymm1, ymm1
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm1, 170
	vpermq ymm19, ymm1, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2528]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3040]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm1, ymm22
	vmovdqa64 ymm9, ymm19
	vpaddq ymm16, ymm2, ymm2
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm2, 170
	vpermq ymm19, ymm2, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2560]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3072]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm2, ymm22
	vmovdqa64 ymm10, ymm19
	vpaddq ymm16, ymm3, ymm3
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm3, 170
	vpermq ymm19, ymm3, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2592]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3104]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm3, ymm22
	vmovdqa64 ymm11, ymm19
	vpaddq ymm16, ymm4, ymm4
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm4, 170
	vpermq ymm19, ymm4, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3136]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm4, ymm22
	vmovdqa64 ymm12, ymm19
	vpaddq ymm16, ymm5, ymm5
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm5, 170
	vpermq ymm19, ymm5, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2656]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3168]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm5, ymm22
	vmovdqa64 ymm13, ymm19
	vpaddq ymm16, ymm6, ymm6
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm6, 170
	vpermq ymm19, ymm6, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2688]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3200]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm6, ymm22
	vmovdqa64 ymm14, ymm19
	vpaddq ymm16, ymm7, ymm7
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm7, 170
	vpermq ymm19, ymm7, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2720]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3232]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm7, ymm22
	vmovdqa64 ymm15, ymm19
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm16, ymm0, 85
	vpsubq ymm17, ymm0, ymm16
	vpermq ymm18, ymm0, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm0, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm8, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3008]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm0, ymm22
	vpermq ymm16, ymm1, 85
	vpsubq ymm17, ymm1, ymm16
	vpermq ymm18, ymm1, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm1, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm9, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3040]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm1, ymm22
	vpermq ymm16, ymm2, 85
	vpsubq ymm17, ymm2, ymm16
	vpermq ymm18, ymm2, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm2, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm10, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3072]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm2, ymm22
	vpermq ymm16, ymm3, 85
	vpsubq ymm17, ymm3, ymm16
	vpermq ymm18, ymm3, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm3, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm11, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3104]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm3, ymm22
	vpermq ymm16, ymm4, 85
	vpsubq ymm17, ymm4, ymm16
	vpermq ymm18, ymm4, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm4, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm12, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3136]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm4, ymm22
	vpermq ymm16, ymm5, 85
	vpsubq ymm17, ymm5, ymm16
	vpermq ymm18, ymm5, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm5, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm13, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3168]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm5, ymm22
	vpermq ymm16, ymm6, 85
	vpsubq ymm17, ymm6, ymm16
	vpermq ymm18, ymm6, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm6, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm14, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3200]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm6, ymm22
	vpermq ymm16, ymm7, 85
	vpsubq ymm17, ymm7, ymm16
	vpermq ymm18, ymm7, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm7, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm15, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3232]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm7, ymm22
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm16, ymm0, 255
	vpermq ymm17, ymm0, 85
	vpsubq ymm17, ymm0, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm0, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm0, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm17
	vpermq ymm16, ymm1, 255
	vpermq ymm17, ymm1, 85
	vpsubq ymm17, ymm1, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm1, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm1, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm17
	vpermq ymm16, ymm2, 255
	vpermq ymm17, ymm2, 85
	vpsubq ymm17, ymm2, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm2, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm2, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm17
	vpermq ymm16, ymm3, 255
	vpermq ymm17, ymm3, 85
	vpsubq ymm17, ymm3, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm3, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm3, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm17
	vpermq ymm16, ymm4, 255
	vpermq ymm17, ymm4, 85
	vpsubq ymm17, ymm4, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm4, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm4, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm17
	vpermq ymm16, ymm5, 255
	vpermq ymm17, ymm5, 85
	vpsubq ymm17, ymm5, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm5, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm5, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm17
	vpermq ymm16, ymm6, 255
	vpermq ymm17, ymm6, 85
	vpsubq ymm17, ymm6, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm6, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm6, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm17
	vpermq ymm16, ymm7, 255
	vpermq ymm17, ymm7, 85
	vpsubq ymm17, ymm7, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm7, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm7, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm17
	test rbx, rbx
	jne 23b
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm19, ymm19, ymm20
	vpaddq ymm0, ymm19, ymm19
	vpaddq ymm20, ymm20, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm0, ymm17, ymm29, 216
	vpternlogq ymm0, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm19, ymm19, ymm20
	vpaddq ymm1, ymm19, ymm19
	vpaddq ymm20, ymm20, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm1, ymm17, ymm29, 216
	vpternlogq ymm1, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm19, ymm19, ymm20
	vpaddq ymm2, ymm19, ymm19
	vpaddq ymm20, ymm20, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm2, ymm17, ymm29, 216
	vpternlogq ymm2, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm19, ymm19, ymm20
	vpaddq ymm3, ymm19, ymm19
	vpaddq ymm20, ymm20, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm3, ymm17, ymm29, 216
	vpternlogq ymm3, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm19, ymm19, ymm20
	vpaddq ymm4, ymm19, ymm19
	vpaddq ymm20, ymm20, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm4, ymm17, ymm29, 216
	vpternlogq ymm4, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm19, ymm19, ymm20
	vpaddq ymm5, ymm19, ymm19
	vpaddq ymm20, ymm20, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm5, ymm17, ymm29, 216
	vpternlogq ymm5, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm19, ymm19, ymm20
	vpaddq ymm6, ymm19, ymm19
	vpaddq ymm20, ymm20, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm6, ymm17, ymm29, 216
	vpternlogq ymm6, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm19, ymm19, ymm20
	vpaddq ymm7, ymm19, ymm19
	vpaddq ymm20, ymm20, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm7, ymm17, ymm29, 216
	vpternlogq ymm7, ymm20, ymm30, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+32]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+32]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+32]
	vpaddq ymm24, ymm7, ymm24
	vpsrlq ymm23, ymm24, 48
	vpsllq ymm22, ymm23, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm24, ymm21
	vpsubq ymm31, ymm31, ymm22
	vpaddq ymm31, ymm31, ymm23
	vpaddq ymm29, ymm29, ymm22
	vpaddq ymm29, ymm29, ymm23
	vmovdqu64 ymm0, YMMWORD PTR [r10+96]
	vpandq ymm0, ymm31, ymm0
	vmovdqu64 ymm24, YMMWORD PTR [r10+96]
	vpandq ymm24, ymm30, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+96]
	vpandq ymm23, ymm29, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+96]
	vpandq ymm22, ymm28, ymm22
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm27, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+96]
	vpandq ymm19, ymm26, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm25, ymm18
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 48
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 48
	vpsrlq ymm27, ymm27, 48
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 48
	vpaddq ymm1, ymm24, ymm31
	vpaddq ymm2, ymm23, ymm30
	vpaddq ymm3, ymm22, ymm29
	vpaddq ymm4, ymm20, ymm28
	vpaddq ymm5, ymm19, ymm27
	vpaddq ymm6, ymm18, ymm26
	vpaddq ymm7, ymm21, ymm25
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vzeroupper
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	movabs rax, -8589934591
	mov QWORD PTR [rdi+928], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+936], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+944], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+952], rax
	mov eax, 1
	mov QWORD PTR [rdi+960], rax
	xor eax, eax
	mov QWORD PTR [rdi+968], rax
	mov r12, rsi
	mov esi, 736
	mov edx, 736
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 784
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 1168
	mov ecx, 832
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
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
	mov rbp, QWORD PTR [rdi+8]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ecdh_p384:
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
	call {vg_p384_bits_p}
	call {vg_p384_bits_n}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4192], rax
	mov eax, -1
	mov QWORD PTR [rdi+4200], rax
	mov eax, 1
	mov QWORD PTR [rdi+4208], rax
	xor eax, eax
	mov QWORD PTR [rdi+4216], rax
	mov QWORD PTR [rdi+4224], rax
	mov QWORD PTR [rdi+4232], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4240], rax
	mov eax, -1
	mov QWORD PTR [rdi+4248], rax
	mov eax, 1
	mov QWORD PTR [rdi+4256], rax
	xor eax, eax
	mov QWORD PTR [rdi+4264], rax
	mov QWORD PTR [rdi+4272], rax
	mov QWORD PTR [rdi+4280], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4288], rax
	mov eax, -1
	mov QWORD PTR [rdi+4296], rax
	mov eax, 1
	mov QWORD PTR [rdi+4304], rax
	xor eax, eax
	mov QWORD PTR [rdi+4312], rax
	mov QWORD PTR [rdi+4320], rax
	mov QWORD PTR [rdi+4328], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4432], rax
	mov eax, -1
	mov QWORD PTR [rdi+4440], rax
	mov eax, 1
	mov QWORD PTR [rdi+4448], rax
	xor eax, eax
	mov QWORD PTR [rdi+4456], rax
	mov QWORD PTR [rdi+4464], rax
	mov QWORD PTR [rdi+4472], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4480], rax
	mov eax, -1
	mov QWORD PTR [rdi+4488], rax
	mov eax, 1
	mov QWORD PTR [rdi+4496], rax
	xor eax, eax
	mov QWORD PTR [rdi+4504], rax
	mov QWORD PTR [rdi+4512], rax
	mov QWORD PTR [rdi+4520], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4528], rax
	mov eax, -1
	mov QWORD PTR [rdi+4536], rax
	mov eax, 1
	mov QWORD PTR [rdi+4544], rax
	xor eax, eax
	mov QWORD PTR [rdi+4552], rax
	mov QWORD PTR [rdi+4560], rax
	mov QWORD PTR [rdi+4568], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4672], rax
	mov eax, -1
	mov QWORD PTR [rdi+4680], rax
	mov eax, 1
	mov QWORD PTR [rdi+4688], rax
	xor eax, eax
	mov QWORD PTR [rdi+4696], rax
	mov QWORD PTR [rdi+4704], rax
	mov QWORD PTR [rdi+4712], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4720], rax
	mov eax, -1
	mov QWORD PTR [rdi+4728], rax
	mov eax, 1
	mov QWORD PTR [rdi+4736], rax
	xor eax, eax
	mov QWORD PTR [rdi+4744], rax
	mov QWORD PTR [rdi+4752], rax
	mov QWORD PTR [rdi+4760], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4768], rax
	mov eax, -1
	mov QWORD PTR [rdi+4776], rax
	mov eax, 1
	mov QWORD PTR [rdi+4784], rax
	xor eax, eax
	mov QWORD PTR [rdi+4792], rax
	mov QWORD PTR [rdi+4800], rax
	mov QWORD PTR [rdi+4808], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4912], rax
	mov eax, -1
	mov QWORD PTR [rdi+4920], rax
	mov eax, 1
	mov QWORD PTR [rdi+4928], rax
	xor eax, eax
	mov QWORD PTR [rdi+4936], rax
	mov QWORD PTR [rdi+4944], rax
	mov QWORD PTR [rdi+4952], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4960], rax
	mov eax, -1
	mov QWORD PTR [rdi+4968], rax
	mov eax, 1
	mov QWORD PTR [rdi+4976], rax
	xor eax, eax
	mov QWORD PTR [rdi+4984], rax
	mov QWORD PTR [rdi+4992], rax
	mov QWORD PTR [rdi+5000], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5008], rax
	mov eax, -1
	mov QWORD PTR [rdi+5016], rax
	mov eax, 1
	mov QWORD PTR [rdi+5024], rax
	xor eax, eax
	mov QWORD PTR [rdi+5032], rax
	mov QWORD PTR [rdi+5040], rax
	mov QWORD PTR [rdi+5048], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5152], rax
	mov eax, -1
	mov QWORD PTR [rdi+5160], rax
	mov eax, 1
	mov QWORD PTR [rdi+5168], rax
	xor eax, eax
	mov QWORD PTR [rdi+5176], rax
	mov QWORD PTR [rdi+5184], rax
	mov QWORD PTR [rdi+5192], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5200], rax
	mov eax, -1
	mov QWORD PTR [rdi+5208], rax
	mov eax, 1
	mov QWORD PTR [rdi+5216], rax
	xor eax, eax
	mov QWORD PTR [rdi+5224], rax
	mov QWORD PTR [rdi+5232], rax
	mov QWORD PTR [rdi+5240], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5248], rax
	mov eax, -1
	mov QWORD PTR [rdi+5256], rax
	mov eax, 1
	mov QWORD PTR [rdi+5264], rax
	xor eax, eax
	mov QWORD PTR [rdi+5272], rax
	mov QWORD PTR [rdi+5280], rax
	mov QWORD PTR [rdi+5288], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5392], rax
	mov eax, -1
	mov QWORD PTR [rdi+5400], rax
	mov eax, 1
	mov QWORD PTR [rdi+5408], rax
	xor eax, eax
	mov QWORD PTR [rdi+5416], rax
	mov QWORD PTR [rdi+5424], rax
	mov QWORD PTR [rdi+5432], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5440], rax
	mov eax, -1
	mov QWORD PTR [rdi+5448], rax
	mov eax, 1
	mov QWORD PTR [rdi+5456], rax
	xor eax, eax
	mov QWORD PTR [rdi+5464], rax
	mov QWORD PTR [rdi+5472], rax
	mov QWORD PTR [rdi+5480], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5488], rax
	mov eax, -1
	mov QWORD PTR [rdi+5496], rax
	mov eax, 1
	mov QWORD PTR [rdi+5504], rax
	xor eax, eax
	mov QWORD PTR [rdi+5512], rax
	mov QWORD PTR [rdi+5520], rax
	mov QWORD PTR [rdi+5528], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5632], rax
	mov eax, -1
	mov QWORD PTR [rdi+5640], rax
	mov eax, 1
	mov QWORD PTR [rdi+5648], rax
	xor eax, eax
	mov QWORD PTR [rdi+5656], rax
	mov QWORD PTR [rdi+5664], rax
	mov QWORD PTR [rdi+5672], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5680], rax
	mov eax, -1
	mov QWORD PTR [rdi+5688], rax
	mov eax, 1
	mov QWORD PTR [rdi+5696], rax
	xor eax, eax
	mov QWORD PTR [rdi+5704], rax
	mov QWORD PTR [rdi+5712], rax
	mov QWORD PTR [rdi+5720], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5728], rax
	mov eax, -1
	mov QWORD PTR [rdi+5736], rax
	mov eax, 1
	mov QWORD PTR [rdi+5744], rax
	xor eax, eax
	mov QWORD PTR [rdi+5752], rax
	mov QWORD PTR [rdi+5760], rax
	mov QWORD PTR [rdi+5768], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5872], rax
	mov eax, -1
	mov QWORD PTR [rdi+5880], rax
	mov eax, 1
	mov QWORD PTR [rdi+5888], rax
	xor eax, eax
	mov QWORD PTR [rdi+5896], rax
	mov QWORD PTR [rdi+5904], rax
	mov QWORD PTR [rdi+5912], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5920], rax
	mov eax, -1
	mov QWORD PTR [rdi+5928], rax
	mov eax, 1
	mov QWORD PTR [rdi+5936], rax
	xor eax, eax
	mov QWORD PTR [rdi+5944], rax
	mov QWORD PTR [rdi+5952], rax
	mov QWORD PTR [rdi+5960], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5968], rax
	mov eax, -1
	mov QWORD PTR [rdi+5976], rax
	mov eax, 1
	mov QWORD PTR [rdi+5984], rax
	xor eax, eax
	mov QWORD PTR [rdi+5992], rax
	mov QWORD PTR [rdi+6000], rax
	mov QWORD PTR [rdi+6008], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6112], rax
	mov eax, -1
	mov QWORD PTR [rdi+6120], rax
	mov eax, 1
	mov QWORD PTR [rdi+6128], rax
	xor eax, eax
	mov QWORD PTR [rdi+6136], rax
	mov QWORD PTR [rdi+6144], rax
	mov QWORD PTR [rdi+6152], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6160], rax
	mov eax, -1
	mov QWORD PTR [rdi+6168], rax
	mov eax, 1
	mov QWORD PTR [rdi+6176], rax
	xor eax, eax
	mov QWORD PTR [rdi+6184], rax
	mov QWORD PTR [rdi+6192], rax
	mov QWORD PTR [rdi+6200], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6208], rax
	mov eax, -1
	mov QWORD PTR [rdi+6216], rax
	mov eax, 1
	mov QWORD PTR [rdi+6224], rax
	xor eax, eax
	mov QWORD PTR [rdi+6232], rax
	mov QWORD PTR [rdi+6240], rax
	mov QWORD PTR [rdi+6248], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6352], rax
	mov eax, -1
	mov QWORD PTR [rdi+6360], rax
	mov eax, 1
	mov QWORD PTR [rdi+6368], rax
	xor eax, eax
	mov QWORD PTR [rdi+6376], rax
	mov QWORD PTR [rdi+6384], rax
	mov QWORD PTR [rdi+6392], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6400], rax
	mov eax, -1
	mov QWORD PTR [rdi+6408], rax
	mov eax, 1
	mov QWORD PTR [rdi+6416], rax
	xor eax, eax
	mov QWORD PTR [rdi+6424], rax
	mov QWORD PTR [rdi+6432], rax
	mov QWORD PTR [rdi+6440], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6448], rax
	mov eax, -1
	mov QWORD PTR [rdi+6456], rax
	mov eax, 1
	mov QWORD PTR [rdi+6464], rax
	xor eax, eax
	mov QWORD PTR [rdi+6472], rax
	mov QWORD PTR [rdi+6480], rax
	mov QWORD PTR [rdi+6488], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6592], rax
	mov eax, -1
	mov QWORD PTR [rdi+6600], rax
	mov eax, 1
	mov QWORD PTR [rdi+6608], rax
	xor eax, eax
	mov QWORD PTR [rdi+6616], rax
	mov QWORD PTR [rdi+6624], rax
	mov QWORD PTR [rdi+6632], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6640], rax
	mov eax, -1
	mov QWORD PTR [rdi+6648], rax
	mov eax, 1
	mov QWORD PTR [rdi+6656], rax
	xor eax, eax
	mov QWORD PTR [rdi+6664], rax
	mov QWORD PTR [rdi+6672], rax
	mov QWORD PTR [rdi+6680], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6688], rax
	mov eax, -1
	mov QWORD PTR [rdi+6696], rax
	mov eax, 1
	mov QWORD PTR [rdi+6704], rax
	xor eax, eax
	mov QWORD PTR [rdi+6712], rax
	mov QWORD PTR [rdi+6720], rax
	mov QWORD PTR [rdi+6728], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6832], rax
	mov eax, -1
	mov QWORD PTR [rdi+6840], rax
	mov eax, 1
	mov QWORD PTR [rdi+6848], rax
	xor eax, eax
	mov QWORD PTR [rdi+6856], rax
	mov QWORD PTR [rdi+6864], rax
	mov QWORD PTR [rdi+6872], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6880], rax
	mov eax, -1
	mov QWORD PTR [rdi+6888], rax
	mov eax, 1
	mov QWORD PTR [rdi+6896], rax
	xor eax, eax
	mov QWORD PTR [rdi+6904], rax
	mov QWORD PTR [rdi+6912], rax
	mov QWORD PTR [rdi+6920], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6928], rax
	mov eax, -1
	mov QWORD PTR [rdi+6936], rax
	mov eax, 1
	mov QWORD PTR [rdi+6944], rax
	xor eax, eax
	mov QWORD PTR [rdi+6952], rax
	mov QWORD PTR [rdi+6960], rax
	mov QWORD PTR [rdi+6968], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7072], rax
	mov eax, -1
	mov QWORD PTR [rdi+7080], rax
	mov eax, 1
	mov QWORD PTR [rdi+7088], rax
	xor eax, eax
	mov QWORD PTR [rdi+7096], rax
	mov QWORD PTR [rdi+7104], rax
	mov QWORD PTR [rdi+7112], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7120], rax
	mov eax, -1
	mov QWORD PTR [rdi+7128], rax
	mov eax, 1
	mov QWORD PTR [rdi+7136], rax
	xor eax, eax
	mov QWORD PTR [rdi+7144], rax
	mov QWORD PTR [rdi+7152], rax
	mov QWORD PTR [rdi+7160], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7168], rax
	mov eax, -1
	mov QWORD PTR [rdi+7176], rax
	mov eax, 1
	mov QWORD PTR [rdi+7184], rax
	xor eax, eax
	mov QWORD PTR [rdi+7192], rax
	mov QWORD PTR [rdi+7200], rax
	mov QWORD PTR [rdi+7208], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7312], rax
	mov eax, -1
	mov QWORD PTR [rdi+7320], rax
	mov eax, 1
	mov QWORD PTR [rdi+7328], rax
	xor eax, eax
	mov QWORD PTR [rdi+7336], rax
	mov QWORD PTR [rdi+7344], rax
	mov QWORD PTR [rdi+7352], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7360], rax
	mov eax, -1
	mov QWORD PTR [rdi+7368], rax
	mov eax, 1
	mov QWORD PTR [rdi+7376], rax
	xor eax, eax
	mov QWORD PTR [rdi+7384], rax
	mov QWORD PTR [rdi+7392], rax
	mov QWORD PTR [rdi+7400], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7408], rax
	mov eax, -1
	mov QWORD PTR [rdi+7416], rax
	mov eax, 1
	mov QWORD PTR [rdi+7424], rax
	xor eax, eax
	mov QWORD PTR [rdi+7432], rax
	mov QWORD PTR [rdi+7440], rax
	mov QWORD PTR [rdi+7448], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7552], rax
	mov eax, -1
	mov QWORD PTR [rdi+7560], rax
	mov eax, 1
	mov QWORD PTR [rdi+7568], rax
	xor eax, eax
	mov QWORD PTR [rdi+7576], rax
	mov QWORD PTR [rdi+7584], rax
	mov QWORD PTR [rdi+7592], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7600], rax
	mov eax, -1
	mov QWORD PTR [rdi+7608], rax
	mov eax, 1
	mov QWORD PTR [rdi+7616], rax
	xor eax, eax
	mov QWORD PTR [rdi+7624], rax
	mov QWORD PTR [rdi+7632], rax
	mov QWORD PTR [rdi+7640], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7648], rax
	mov eax, -1
	mov QWORD PTR [rdi+7656], rax
	mov eax, 1
	mov QWORD PTR [rdi+7664], rax
	xor eax, eax
	mov QWORD PTR [rdi+7672], rax
	mov QWORD PTR [rdi+7680], rax
	mov QWORD PTR [rdi+7688], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7792], rax
	mov eax, -1
	mov QWORD PTR [rdi+7800], rax
	mov eax, 1
	mov QWORD PTR [rdi+7808], rax
	xor eax, eax
	mov QWORD PTR [rdi+7816], rax
	mov QWORD PTR [rdi+7824], rax
	mov QWORD PTR [rdi+7832], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7840], rax
	mov eax, -1
	mov QWORD PTR [rdi+7848], rax
	mov eax, 1
	mov QWORD PTR [rdi+7856], rax
	xor eax, eax
	mov QWORD PTR [rdi+7864], rax
	mov QWORD PTR [rdi+7872], rax
	mov QWORD PTR [rdi+7880], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7888], rax
	mov eax, -1
	mov QWORD PTR [rdi+7896], rax
	mov eax, 1
	mov QWORD PTR [rdi+7904], rax
	xor eax, eax
	mov QWORD PTR [rdi+7912], rax
	mov QWORD PTR [rdi+7920], rax
	mov QWORD PTR [rdi+7928], rax
	mov ebx, 77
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
	pxor xmm6, xmm6
	pxor xmm7, xmm7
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
	movdqu xmm14, XMMWORD PTR [rdx+96]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+112]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+336]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+352]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+576]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+592]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+816]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+832]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+1056]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1072]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+1296]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1312]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+1536]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1552]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+1776]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1792]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+2016]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2032]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+2256]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2272]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+2496]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2512]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+2736]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2752]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+2976]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2992]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+3216]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3232]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+3456]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3472]
	pand xmm14, xmm15
	por xmm7, xmm14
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
	movdqu xmm14, XMMWORD PTR [rdx+3696]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3712]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu XMMWORD PTR [rdi+7936], xmm0
	movdqu XMMWORD PTR [rdi+7952], xmm1
	movdqu XMMWORD PTR [rdi+7968], xmm2
	movdqu XMMWORD PTR [rdi+7984], xmm3
	movdqu XMMWORD PTR [rdi+8000], xmm4
	movdqu XMMWORD PTR [rdi+8016], xmm5
	movdqu XMMWORD PTR [rdi+8032], xmm6
	movdqu XMMWORD PTR [rdi+8048], xmm7
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	mov ecx, 1
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+128]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+144]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+160]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+176]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+192]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+208]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+224]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 2
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+368]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+384]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+400]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+416]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+432]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+448]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+464]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 3
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+608]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+624]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+640]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+656]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+672]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+688]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+704]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 4
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+848]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+864]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+880]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+896]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+912]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+928]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+944]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 5
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1088]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1104]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1120]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1136]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1152]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1168]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1184]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 6
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1328]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1344]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1360]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1376]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1392]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1408]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1424]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 7
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1568]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1584]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1600]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1616]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1632]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1648]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1664]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 8
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1808]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1824]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1840]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1856]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1872]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1888]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1904]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 9
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2048]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2064]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2080]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2096]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2112]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2128]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2144]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 10
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2288]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2304]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2320]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2336]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2352]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2368]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2384]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 11
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2528]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2544]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2560]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2576]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2592]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2608]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2624]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 12
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2768]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2784]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2800]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2816]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2832]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2848]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2864]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 13
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+3008]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3024]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3040]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3056]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3072]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3088]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3104]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 14
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+3248]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3264]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3280]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3296]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3312]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3328]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3344]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 15
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+3488]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3504]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3520]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3536]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3552]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3568]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3584]
	pand xmm14, xmm15
	por xmm6, xmm14
	mov ecx, 16
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+3728]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3744]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3760]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3776]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3792]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3808]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3824]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu XMMWORD PTR [rdi+8064], xmm0
	movdqu XMMWORD PTR [rdi+8080], xmm1
	movdqu XMMWORD PTR [rdi+8096], xmm2
	movdqu XMMWORD PTR [rdi+8112], xmm3
	movdqu XMMWORD PTR [rdi+8128], xmm4
	movdqu XMMWORD PTR [rdi+8144], xmm5
	movdqu XMMWORD PTR [rdi+8160], xmm6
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+8032]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+8040]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+8048]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+8056]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+8064]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+8072]
	mov QWORD PTR [rdi+872], rax
23:
	sub rbx, 1
	add rbx, 20480
24:
	call {vg_p384_double_in}
	sub rbx, 4096
	cmp rbx, 4096
	jae 24b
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rcx, QWORD PTR [rdi+832]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+840]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+848]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+840]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+848]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov r14, rbp
	mov rcx, QWORD PTR [rdi+848]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov r15, rbp
	mov rcx, QWORD PTR [rdi+856]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov r8, rbp
	mov rcx, QWORD PTR [rdi+864]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov r9, rbp
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+832]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+840]
	mul rax
	add rax, rbp
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+848]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+856]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+864]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+872]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov ebp, 0
	adc rbp, 0
	mov QWORD PTR [rdi+1168], r13
	mov QWORD PTR [rdi+1176], r14
	mov QWORD PTR [rdi+1184], r15
	mov QWORD PTR [rdi+1192], r8
	mov QWORD PTR [rdi+1200], r9
	mov QWORD PTR [rdi+1208], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rbp
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1168]
	adc r14, QWORD PTR [rdi+1176]
	adc r15, QWORD PTR [rdi+1184]
	adc r10, QWORD PTR [rdi+1192]
	adc r11, QWORD PTR [rdi+1200]
	adc r12, QWORD PTR [rdi+1208]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1168], r13
	mov QWORD PTR [rdi+1176], r14
	mov QWORD PTR [rdi+1184], r15
	mov QWORD PTR [rdi+1192], r10
	mov QWORD PTR [rdi+1200], r11
	mov QWORD PTR [rdi+1208], r12
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+7936]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+7944]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+7952]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+7960]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+7968]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+7976]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1216], r14
	mov QWORD PTR [rdi+1224], r15
	mov QWORD PTR [rdi+1232], r8
	mov QWORD PTR [rdi+1240], r9
	mov QWORD PTR [rdi+1248], r10
	mov QWORD PTR [rdi+1256], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+832]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+840]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+848]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+856]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+864]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+872]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+7984]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+7992]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+8000]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+8008]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+8016]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+8024]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov rcx, QWORD PTR [rdi+1216]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+1224]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov r14, rbp
	mov rcx, QWORD PTR [rdi+1232]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov r15, rbp
	mov rcx, QWORD PTR [rdi+1240]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov r8, rbp
	mov rcx, QWORD PTR [rdi+1248]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov r9, rbp
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+1216]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1224]
	mul rax
	add rax, rbp
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1232]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1240]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1248]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1256]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov ebp, 0
	adc rbp, 0
	mov QWORD PTR [rdi+1312], r13
	mov QWORD PTR [rdi+1320], r14
	mov QWORD PTR [rdi+1328], r15
	mov QWORD PTR [rdi+1336], r8
	mov QWORD PTR [rdi+1344], r9
	mov QWORD PTR [rdi+1352], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rbp
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1312]
	adc r14, QWORD PTR [rdi+1320]
	adc r15, QWORD PTR [rdi+1328]
	adc r10, QWORD PTR [rdi+1336]
	adc r11, QWORD PTR [rdi+1344]
	adc r12, QWORD PTR [rdi+1352]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1312], r13
	mov QWORD PTR [rdi+1320], r14
	mov QWORD PTR [rdi+1328], r15
	mov QWORD PTR [rdi+1336], r10
	mov QWORD PTR [rdi+1344], r11
	mov QWORD PTR [rdi+1352], r12
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+1216]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1224]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1232]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1240]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+1248]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+1256]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+736]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+744]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+752]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+760]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+768]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+776]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov rcx, QWORD PTR [rdi+1264]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+1272]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov r14, rbp
	mov rcx, QWORD PTR [rdi+1280]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov r15, rbp
	mov rcx, QWORD PTR [rdi+1288]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov r8, rbp
	mov rcx, QWORD PTR [rdi+1296]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov r9, rbp
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+1264]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1272]
	mul rax
	add rax, rbp
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1280]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1288]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1296]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1304]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov ebp, 0
	adc rbp, 0
	mov QWORD PTR [rdi+880], r13
	mov QWORD PTR [rdi+888], r14
	mov QWORD PTR [rdi+896], r15
	mov QWORD PTR [rdi+904], r8
	mov QWORD PTR [rdi+912], r9
	mov QWORD PTR [rdi+920], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rbp
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+880]
	adc r14, QWORD PTR [rdi+888]
	adc r15, QWORD PTR [rdi+896]
	adc r10, QWORD PTR [rdi+904]
	adc r11, QWORD PTR [rdi+912]
	adc r12, QWORD PTR [rdi+920]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+880], r13
	mov QWORD PTR [rdi+888], r14
	mov QWORD PTR [rdi+896], r15
	mov QWORD PTR [rdi+904], r10
	mov QWORD PTR [rdi+912], r11
	mov QWORD PTR [rdi+920], r12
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+1264]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1272]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1280]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1288]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+1296]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+1304]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+784]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1360]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1368]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1376]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1384]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1392]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+792]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1360]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1368]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1376]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1384]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1392]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+800]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1360]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1368]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1376]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1384]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1392]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+808]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1360]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1368]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1376]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1384]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1392]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+816]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1360]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1368]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1376]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1384]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1392]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+824]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1360]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1368]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1376]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1384]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1392]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+832]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+840]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+848]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+856]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+864]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+872]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov QWORD PTR [rdi+992], r8
	mov QWORD PTR [rdi+1000], r9
	mov QWORD PTR [rdi+1008], r10
	mov QWORD PTR [rdi+1016], r11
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
	jne 23b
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
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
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
	mov rbp, QWORD PTR [rdi+8]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ecdh_p384_adx:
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
	call {vg_p384_bits_p}
	call {vg_p384_bits_n}
	call {vg_p384_peer}
	call {vg_p384_check_point_adx}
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 2128
	mov ecx, 2128
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 1888
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8128
	mov edx, 8080
	mov ecx, 8032
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8032
	mov edx, 8032
	mov ecx, 1168
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 880
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 7936
	mov ecx, 1216
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8128
	mov edx, 8080
	mov ecx, 8032
	call {vg_p384_mul_mod_p_adx}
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4720
	mov edx, 4480
	mov ecx, 4672
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4960
	mov edx, 4720
	mov ecx, 4912
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5200
	mov edx, 4960
	mov ecx, 5152
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5440
	mov edx, 5200
	mov ecx, 5392
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5680
	mov edx, 5440
	mov ecx, 5632
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5920
	mov edx, 5680
	mov ecx, 5872
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6160
	mov edx, 5920
	mov ecx, 6112
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6400
	mov edx, 6160
	mov ecx, 6352
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6640
	mov edx, 6400
	mov ecx, 6592
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6880
	mov edx, 6640
	mov ecx, 6832
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7120
	mov edx, 6880
	mov ecx, 7072
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7360
	mov edx, 7120
	mov ecx, 7312
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7600
	mov edx, 7360
	mov ecx, 7552
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 7600
	mov ecx, 7792
	call {vg_p384_mul_mod_p_adx}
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7792
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7696
	mov edx, 7696
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7744
	mov edx, 7744
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 7360
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7552
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7456
	mov edx, 7456
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7504
	mov edx, 7504
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 7120
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7312
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7216
	mov edx, 7216
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7264
	mov edx, 7264
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7072
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6976
	mov edx, 6976
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7024
	mov edx, 7024
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6640
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6832
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6736
	mov edx, 6736
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6784
	mov edx, 6784
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6400
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6592
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6496
	mov edx, 6496
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6544
	mov edx, 6544
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6160
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6352
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6256
	mov edx, 6256
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6304
	mov edx, 6304
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5920
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6112
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6016
	mov edx, 6016
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6064
	mov edx, 6064
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5680
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5872
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5776
	mov edx, 5776
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5824
	mov edx, 5824
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5440
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5632
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5536
	mov edx, 5536
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5584
	mov edx, 5584
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5200
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5392
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5296
	mov edx, 5296
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5344
	mov edx, 5344
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4960
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5152
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5056
	mov edx, 5056
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5104
	mov edx, 5104
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4720
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4912
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4816
	mov edx, 4816
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4864
	mov edx, 4864
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4480
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4672
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4576
	mov edx, 4576
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4624
	mov edx, 4624
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4192
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4432
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4336
	mov edx, 4336
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4384
	mov edx, 4384
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 7936
	mov ecx, 7936
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4096
	mov edx, 4096
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 7936
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4144
	mov edx, 4144
	mov ecx, 976
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4192], rax
	mov eax, -1
	mov QWORD PTR [rdi+4200], rax
	mov eax, 1
	mov QWORD PTR [rdi+4208], rax
	xor eax, eax
	mov QWORD PTR [rdi+4216], rax
	mov QWORD PTR [rdi+4224], rax
	mov QWORD PTR [rdi+4232], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4240], rax
	mov eax, -1
	mov QWORD PTR [rdi+4248], rax
	mov eax, 1
	mov QWORD PTR [rdi+4256], rax
	xor eax, eax
	mov QWORD PTR [rdi+4264], rax
	mov QWORD PTR [rdi+4272], rax
	mov QWORD PTR [rdi+4280], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4288], rax
	mov eax, -1
	mov QWORD PTR [rdi+4296], rax
	mov eax, 1
	mov QWORD PTR [rdi+4304], rax
	xor eax, eax
	mov QWORD PTR [rdi+4312], rax
	mov QWORD PTR [rdi+4320], rax
	mov QWORD PTR [rdi+4328], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4432], rax
	mov eax, -1
	mov QWORD PTR [rdi+4440], rax
	mov eax, 1
	mov QWORD PTR [rdi+4448], rax
	xor eax, eax
	mov QWORD PTR [rdi+4456], rax
	mov QWORD PTR [rdi+4464], rax
	mov QWORD PTR [rdi+4472], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4480], rax
	mov eax, -1
	mov QWORD PTR [rdi+4488], rax
	mov eax, 1
	mov QWORD PTR [rdi+4496], rax
	xor eax, eax
	mov QWORD PTR [rdi+4504], rax
	mov QWORD PTR [rdi+4512], rax
	mov QWORD PTR [rdi+4520], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4528], rax
	mov eax, -1
	mov QWORD PTR [rdi+4536], rax
	mov eax, 1
	mov QWORD PTR [rdi+4544], rax
	xor eax, eax
	mov QWORD PTR [rdi+4552], rax
	mov QWORD PTR [rdi+4560], rax
	mov QWORD PTR [rdi+4568], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4672], rax
	mov eax, -1
	mov QWORD PTR [rdi+4680], rax
	mov eax, 1
	mov QWORD PTR [rdi+4688], rax
	xor eax, eax
	mov QWORD PTR [rdi+4696], rax
	mov QWORD PTR [rdi+4704], rax
	mov QWORD PTR [rdi+4712], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4720], rax
	mov eax, -1
	mov QWORD PTR [rdi+4728], rax
	mov eax, 1
	mov QWORD PTR [rdi+4736], rax
	xor eax, eax
	mov QWORD PTR [rdi+4744], rax
	mov QWORD PTR [rdi+4752], rax
	mov QWORD PTR [rdi+4760], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4768], rax
	mov eax, -1
	mov QWORD PTR [rdi+4776], rax
	mov eax, 1
	mov QWORD PTR [rdi+4784], rax
	xor eax, eax
	mov QWORD PTR [rdi+4792], rax
	mov QWORD PTR [rdi+4800], rax
	mov QWORD PTR [rdi+4808], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4912], rax
	mov eax, -1
	mov QWORD PTR [rdi+4920], rax
	mov eax, 1
	mov QWORD PTR [rdi+4928], rax
	xor eax, eax
	mov QWORD PTR [rdi+4936], rax
	mov QWORD PTR [rdi+4944], rax
	mov QWORD PTR [rdi+4952], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+4960], rax
	mov eax, -1
	mov QWORD PTR [rdi+4968], rax
	mov eax, 1
	mov QWORD PTR [rdi+4976], rax
	xor eax, eax
	mov QWORD PTR [rdi+4984], rax
	mov QWORD PTR [rdi+4992], rax
	mov QWORD PTR [rdi+5000], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5008], rax
	mov eax, -1
	mov QWORD PTR [rdi+5016], rax
	mov eax, 1
	mov QWORD PTR [rdi+5024], rax
	xor eax, eax
	mov QWORD PTR [rdi+5032], rax
	mov QWORD PTR [rdi+5040], rax
	mov QWORD PTR [rdi+5048], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5152], rax
	mov eax, -1
	mov QWORD PTR [rdi+5160], rax
	mov eax, 1
	mov QWORD PTR [rdi+5168], rax
	xor eax, eax
	mov QWORD PTR [rdi+5176], rax
	mov QWORD PTR [rdi+5184], rax
	mov QWORD PTR [rdi+5192], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5200], rax
	mov eax, -1
	mov QWORD PTR [rdi+5208], rax
	mov eax, 1
	mov QWORD PTR [rdi+5216], rax
	xor eax, eax
	mov QWORD PTR [rdi+5224], rax
	mov QWORD PTR [rdi+5232], rax
	mov QWORD PTR [rdi+5240], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5248], rax
	mov eax, -1
	mov QWORD PTR [rdi+5256], rax
	mov eax, 1
	mov QWORD PTR [rdi+5264], rax
	xor eax, eax
	mov QWORD PTR [rdi+5272], rax
	mov QWORD PTR [rdi+5280], rax
	mov QWORD PTR [rdi+5288], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5392], rax
	mov eax, -1
	mov QWORD PTR [rdi+5400], rax
	mov eax, 1
	mov QWORD PTR [rdi+5408], rax
	xor eax, eax
	mov QWORD PTR [rdi+5416], rax
	mov QWORD PTR [rdi+5424], rax
	mov QWORD PTR [rdi+5432], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5440], rax
	mov eax, -1
	mov QWORD PTR [rdi+5448], rax
	mov eax, 1
	mov QWORD PTR [rdi+5456], rax
	xor eax, eax
	mov QWORD PTR [rdi+5464], rax
	mov QWORD PTR [rdi+5472], rax
	mov QWORD PTR [rdi+5480], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5488], rax
	mov eax, -1
	mov QWORD PTR [rdi+5496], rax
	mov eax, 1
	mov QWORD PTR [rdi+5504], rax
	xor eax, eax
	mov QWORD PTR [rdi+5512], rax
	mov QWORD PTR [rdi+5520], rax
	mov QWORD PTR [rdi+5528], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5632], rax
	mov eax, -1
	mov QWORD PTR [rdi+5640], rax
	mov eax, 1
	mov QWORD PTR [rdi+5648], rax
	xor eax, eax
	mov QWORD PTR [rdi+5656], rax
	mov QWORD PTR [rdi+5664], rax
	mov QWORD PTR [rdi+5672], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5680], rax
	mov eax, -1
	mov QWORD PTR [rdi+5688], rax
	mov eax, 1
	mov QWORD PTR [rdi+5696], rax
	xor eax, eax
	mov QWORD PTR [rdi+5704], rax
	mov QWORD PTR [rdi+5712], rax
	mov QWORD PTR [rdi+5720], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5728], rax
	mov eax, -1
	mov QWORD PTR [rdi+5736], rax
	mov eax, 1
	mov QWORD PTR [rdi+5744], rax
	xor eax, eax
	mov QWORD PTR [rdi+5752], rax
	mov QWORD PTR [rdi+5760], rax
	mov QWORD PTR [rdi+5768], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5872], rax
	mov eax, -1
	mov QWORD PTR [rdi+5880], rax
	mov eax, 1
	mov QWORD PTR [rdi+5888], rax
	xor eax, eax
	mov QWORD PTR [rdi+5896], rax
	mov QWORD PTR [rdi+5904], rax
	mov QWORD PTR [rdi+5912], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5920], rax
	mov eax, -1
	mov QWORD PTR [rdi+5928], rax
	mov eax, 1
	mov QWORD PTR [rdi+5936], rax
	xor eax, eax
	mov QWORD PTR [rdi+5944], rax
	mov QWORD PTR [rdi+5952], rax
	mov QWORD PTR [rdi+5960], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+5968], rax
	mov eax, -1
	mov QWORD PTR [rdi+5976], rax
	mov eax, 1
	mov QWORD PTR [rdi+5984], rax
	xor eax, eax
	mov QWORD PTR [rdi+5992], rax
	mov QWORD PTR [rdi+6000], rax
	mov QWORD PTR [rdi+6008], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6112], rax
	mov eax, -1
	mov QWORD PTR [rdi+6120], rax
	mov eax, 1
	mov QWORD PTR [rdi+6128], rax
	xor eax, eax
	mov QWORD PTR [rdi+6136], rax
	mov QWORD PTR [rdi+6144], rax
	mov QWORD PTR [rdi+6152], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6160], rax
	mov eax, -1
	mov QWORD PTR [rdi+6168], rax
	mov eax, 1
	mov QWORD PTR [rdi+6176], rax
	xor eax, eax
	mov QWORD PTR [rdi+6184], rax
	mov QWORD PTR [rdi+6192], rax
	mov QWORD PTR [rdi+6200], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6208], rax
	mov eax, -1
	mov QWORD PTR [rdi+6216], rax
	mov eax, 1
	mov QWORD PTR [rdi+6224], rax
	xor eax, eax
	mov QWORD PTR [rdi+6232], rax
	mov QWORD PTR [rdi+6240], rax
	mov QWORD PTR [rdi+6248], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6352], rax
	mov eax, -1
	mov QWORD PTR [rdi+6360], rax
	mov eax, 1
	mov QWORD PTR [rdi+6368], rax
	xor eax, eax
	mov QWORD PTR [rdi+6376], rax
	mov QWORD PTR [rdi+6384], rax
	mov QWORD PTR [rdi+6392], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6400], rax
	mov eax, -1
	mov QWORD PTR [rdi+6408], rax
	mov eax, 1
	mov QWORD PTR [rdi+6416], rax
	xor eax, eax
	mov QWORD PTR [rdi+6424], rax
	mov QWORD PTR [rdi+6432], rax
	mov QWORD PTR [rdi+6440], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6448], rax
	mov eax, -1
	mov QWORD PTR [rdi+6456], rax
	mov eax, 1
	mov QWORD PTR [rdi+6464], rax
	xor eax, eax
	mov QWORD PTR [rdi+6472], rax
	mov QWORD PTR [rdi+6480], rax
	mov QWORD PTR [rdi+6488], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6592], rax
	mov eax, -1
	mov QWORD PTR [rdi+6600], rax
	mov eax, 1
	mov QWORD PTR [rdi+6608], rax
	xor eax, eax
	mov QWORD PTR [rdi+6616], rax
	mov QWORD PTR [rdi+6624], rax
	mov QWORD PTR [rdi+6632], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6640], rax
	mov eax, -1
	mov QWORD PTR [rdi+6648], rax
	mov eax, 1
	mov QWORD PTR [rdi+6656], rax
	xor eax, eax
	mov QWORD PTR [rdi+6664], rax
	mov QWORD PTR [rdi+6672], rax
	mov QWORD PTR [rdi+6680], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6688], rax
	mov eax, -1
	mov QWORD PTR [rdi+6696], rax
	mov eax, 1
	mov QWORD PTR [rdi+6704], rax
	xor eax, eax
	mov QWORD PTR [rdi+6712], rax
	mov QWORD PTR [rdi+6720], rax
	mov QWORD PTR [rdi+6728], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6832], rax
	mov eax, -1
	mov QWORD PTR [rdi+6840], rax
	mov eax, 1
	mov QWORD PTR [rdi+6848], rax
	xor eax, eax
	mov QWORD PTR [rdi+6856], rax
	mov QWORD PTR [rdi+6864], rax
	mov QWORD PTR [rdi+6872], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6880], rax
	mov eax, -1
	mov QWORD PTR [rdi+6888], rax
	mov eax, 1
	mov QWORD PTR [rdi+6896], rax
	xor eax, eax
	mov QWORD PTR [rdi+6904], rax
	mov QWORD PTR [rdi+6912], rax
	mov QWORD PTR [rdi+6920], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+6928], rax
	mov eax, -1
	mov QWORD PTR [rdi+6936], rax
	mov eax, 1
	mov QWORD PTR [rdi+6944], rax
	xor eax, eax
	mov QWORD PTR [rdi+6952], rax
	mov QWORD PTR [rdi+6960], rax
	mov QWORD PTR [rdi+6968], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7072], rax
	mov eax, -1
	mov QWORD PTR [rdi+7080], rax
	mov eax, 1
	mov QWORD PTR [rdi+7088], rax
	xor eax, eax
	mov QWORD PTR [rdi+7096], rax
	mov QWORD PTR [rdi+7104], rax
	mov QWORD PTR [rdi+7112], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7120], rax
	mov eax, -1
	mov QWORD PTR [rdi+7128], rax
	mov eax, 1
	mov QWORD PTR [rdi+7136], rax
	xor eax, eax
	mov QWORD PTR [rdi+7144], rax
	mov QWORD PTR [rdi+7152], rax
	mov QWORD PTR [rdi+7160], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7168], rax
	mov eax, -1
	mov QWORD PTR [rdi+7176], rax
	mov eax, 1
	mov QWORD PTR [rdi+7184], rax
	xor eax, eax
	mov QWORD PTR [rdi+7192], rax
	mov QWORD PTR [rdi+7200], rax
	mov QWORD PTR [rdi+7208], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7312], rax
	mov eax, -1
	mov QWORD PTR [rdi+7320], rax
	mov eax, 1
	mov QWORD PTR [rdi+7328], rax
	xor eax, eax
	mov QWORD PTR [rdi+7336], rax
	mov QWORD PTR [rdi+7344], rax
	mov QWORD PTR [rdi+7352], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7360], rax
	mov eax, -1
	mov QWORD PTR [rdi+7368], rax
	mov eax, 1
	mov QWORD PTR [rdi+7376], rax
	xor eax, eax
	mov QWORD PTR [rdi+7384], rax
	mov QWORD PTR [rdi+7392], rax
	mov QWORD PTR [rdi+7400], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7408], rax
	mov eax, -1
	mov QWORD PTR [rdi+7416], rax
	mov eax, 1
	mov QWORD PTR [rdi+7424], rax
	xor eax, eax
	mov QWORD PTR [rdi+7432], rax
	mov QWORD PTR [rdi+7440], rax
	mov QWORD PTR [rdi+7448], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7552], rax
	mov eax, -1
	mov QWORD PTR [rdi+7560], rax
	mov eax, 1
	mov QWORD PTR [rdi+7568], rax
	xor eax, eax
	mov QWORD PTR [rdi+7576], rax
	mov QWORD PTR [rdi+7584], rax
	mov QWORD PTR [rdi+7592], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7600], rax
	mov eax, -1
	mov QWORD PTR [rdi+7608], rax
	mov eax, 1
	mov QWORD PTR [rdi+7616], rax
	xor eax, eax
	mov QWORD PTR [rdi+7624], rax
	mov QWORD PTR [rdi+7632], rax
	mov QWORD PTR [rdi+7640], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7648], rax
	mov eax, -1
	mov QWORD PTR [rdi+7656], rax
	mov eax, 1
	mov QWORD PTR [rdi+7664], rax
	xor eax, eax
	mov QWORD PTR [rdi+7672], rax
	mov QWORD PTR [rdi+7680], rax
	mov QWORD PTR [rdi+7688], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7792], rax
	mov eax, -1
	mov QWORD PTR [rdi+7800], rax
	mov eax, 1
	mov QWORD PTR [rdi+7808], rax
	xor eax, eax
	mov QWORD PTR [rdi+7816], rax
	mov QWORD PTR [rdi+7824], rax
	mov QWORD PTR [rdi+7832], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7840], rax
	mov eax, -1
	mov QWORD PTR [rdi+7848], rax
	mov eax, 1
	mov QWORD PTR [rdi+7856], rax
	xor eax, eax
	mov QWORD PTR [rdi+7864], rax
	mov QWORD PTR [rdi+7872], rax
	mov QWORD PTR [rdi+7880], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+7888], rax
	mov eax, -1
	mov QWORD PTR [rdi+7896], rax
	mov eax, 1
	mov QWORD PTR [rdi+7904], rax
	xor eax, eax
	mov QWORD PTR [rdi+7912], rax
	mov QWORD PTR [rdi+7920], rax
	mov QWORD PTR [rdi+7928], rax
	mov ebx, 77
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
	vmovq xmm13, r8
	vpbroadcastd ymm13, xmm13
	mov ecx, 1
	vmovq xmm12, rcx
	vpbroadcastd ymm12, xmm12
	vmovdqa ymm14, ymm12
	vpxor ymm0, ymm0, ymm0
	vpxor ymm1, ymm1, ymm1
	vpxor ymm2, ymm2, ymm2
	vpxor ymm3, ymm3, ymm3
	vpxor ymm4, ymm4, ymm4
	vpxor ymm5, ymm5, ymm5
	vpxor ymm6, ymm6, ymm6
	vpxor ymm7, ymm7, ymm7
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+32]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+64]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+96]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+128]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+160]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+192]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+208]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+240]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+272]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+304]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+336]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+368]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+400]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+432]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+448]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+480]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+512]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+544]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+576]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+608]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+640]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+672]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+688]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+720]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+752]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+784]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+816]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+848]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+880]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+912]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+928]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+960]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+992]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1024]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1056]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1088]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1120]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1152]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1168]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1200]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1232]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1264]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1296]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1328]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1360]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1392]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1408]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1440]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1472]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1504]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1536]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1568]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1600]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1632]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1648]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1680]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1712]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1744]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1776]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1808]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1840]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1872]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1888]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1920]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1952]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1984]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2016]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2048]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2080]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2112]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2128]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2160]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2192]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2224]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2256]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2288]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2320]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2352]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2368]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2400]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2432]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2464]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2496]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2528]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2560]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2592]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2608]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2640]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2672]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2704]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2736]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2768]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2800]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2832]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2848]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2880]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2912]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2944]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2976]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3008]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3040]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3072]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3088]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3120]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3152]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3184]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3216]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3248]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3280]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3312]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3328]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3360]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3392]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3424]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3456]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3488]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3520]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3552]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3568]
	vpor ymm7, ymm7, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3600]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3632]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3664]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3696]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3728]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3760]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3792]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3808]
	vpor ymm7, ymm7, ymm11
	vmovdqu YMMWORD PTR [rdi+7936], ymm0
	vmovdqu YMMWORD PTR [rdi+7968], ymm1
	vmovdqu YMMWORD PTR [rdi+8000], ymm2
	vmovdqu YMMWORD PTR [rdi+8032], ymm3
	vmovdqu YMMWORD PTR [rdi+8064], ymm4
	vmovdqu YMMWORD PTR [rdi+8096], ymm5
	vmovdqu YMMWORD PTR [rdi+8128], ymm6
	vmovdqu YMMWORD PTR [rdi+8144], ymm7
	vzeroupper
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+8032]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+8040]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+8048]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+8056]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+8064]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+8072]
	mov QWORD PTR [rdi+872], rax
23:
	sub rbx, 1
	add rbx, 20480
24:
	call {vg_p384_double_in_adx}
	sub rbx, 4096
	cmp rbx, 4096
	jae 24b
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
	vmovq xmm13, r8
	vpbroadcastd ymm13, xmm13
	mov ecx, 1
	vmovq xmm12, rcx
	vpbroadcastd ymm12, xmm12
	vmovdqa ymm14, ymm12
	vpxor ymm0, ymm0, ymm0
	vpxor ymm1, ymm1, ymm1
	vpxor ymm2, ymm2, ymm2
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+32]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+64]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+240]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+272]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+304]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+480]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+512]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+544]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+720]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+752]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+784]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+960]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+992]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1024]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1200]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1232]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1264]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1440]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1472]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1504]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1680]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1712]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1744]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1920]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1952]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1984]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2160]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2192]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2224]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2400]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2432]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2464]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2640]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2672]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2704]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2880]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2912]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2944]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3120]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3152]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3184]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3360]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3392]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3424]
	vpor ymm2, ymm2, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3600]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3632]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3664]
	vpor ymm2, ymm2, ymm11
	vmovdqu YMMWORD PTR [rdi+7936], ymm0
	vmovdqu YMMWORD PTR [rdi+7968], ymm1
	vmovdqu YMMWORD PTR [rdi+8000], ymm2
	vzeroupper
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rdx, QWORD PTR [rdi+832]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+840]
	mulx r10, rax, QWORD PTR [rdi+848]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+856]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+864]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+872]
	adcx r12, rax
	adcx r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rdx, QWORD PTR [rdi+840]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+848]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+856]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+864]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+872]
	adox r13, rax
	adcx r14, rbp
	adox r14, rbp
	mov rdx, QWORD PTR [rdi+848]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+856]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+864]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+872]
	adox r14, rax
	adcx r15, rbp
	adox r15, rbp
	mov rdx, QWORD PTR [rdi+856]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+864]
	adox r14, rax
	adcx r15, rcx
	mulx r8, rax, QWORD PTR [rdi+872]
	adox r15, rax
	adcx r8, rbp
	adox r8, rbp
	mov rdx, QWORD PTR [rdi+864]
	xor ebp, ebp
	mulx r9, rax, QWORD PTR [rdi+872]
	adox r8, rax
	adcx r9, rbp
	adox r9, rbp
	xor ebp, ebp
	mov rdx, QWORD PTR [rdi+832]
	mulx rcx, rax, rdx
	adcx rbp, rbp
	adox rbp, rax
	mov QWORD PTR [rdi+4048], rbp
	mov rdx, QWORD PTR [rdi+4056]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4056], rdx
	mov rdx, QWORD PTR [rdi+840]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4064]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4064], rdx
	adcx r10, r10
	adox r10, rcx
	mov rdx, QWORD PTR [rdi+848]
	mulx rcx, rax, rdx
	adcx r11, r11
	adox r11, rax
	adcx r12, r12
	adox r12, rcx
	mov rdx, QWORD PTR [rdi+856]
	mulx rcx, rax, rdx
	adcx r13, r13
	adox r13, rax
	adcx r14, r14
	adox r14, rcx
	mov rdx, QWORD PTR [rdi+864]
	mulx rcx, rax, rdx
	adcx r15, r15
	adox r15, rax
	adcx r8, r8
	adox r8, rcx
	mov rdx, QWORD PTR [rdi+872]
	mulx rcx, rax, rdx
	adcx r9, r9
	adox r9, rax
	mov edx, 0
	adcx rcx, rdx
	adox rcx, rdx
	mov QWORD PTR [rdi+1168], r13
	mov QWORD PTR [rdi+1176], r14
	mov QWORD PTR [rdi+1184], r15
	mov QWORD PTR [rdi+1192], r8
	mov QWORD PTR [rdi+1200], r9
	mov QWORD PTR [rdi+1208], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r10, rbp
	sbb r11, 0
	sbb r12, 0
	mov r13, rdx
	sbb r13, 0
	movabs rdx, 4294967297
	imul rdx, r14
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r14, rcx
	xor ebp, ebp
	add rax, r14
	adc rcx, rdx
	adc rbp, rbp
	sub r15, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	mov r14, rdx
	sbb r14, 0
	movabs rdx, 4294967297
	imul rdx, r15
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r15, rcx
	xor ebp, ebp
	add rax, r15
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	mov r15, rdx
	sbb r15, 0
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	mov r10, rdx
	sbb r10, 0
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r10, 0
	mov r11, rdx
	sbb r11, 0
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r10, 0
	sbb r11, 0
	mov r12, rdx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1168]
	adc r14, QWORD PTR [rdi+1176]
	adc r15, QWORD PTR [rdi+1184]
	adc r10, QWORD PTR [rdi+1192]
	adc r11, QWORD PTR [rdi+1200]
	adc r12, QWORD PTR [rdi+1208]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1168], r13
	mov QWORD PTR [rdi+1176], r14
	mov QWORD PTR [rdi+1184], r15
	mov QWORD PTR [rdi+1192], r10
	mov QWORD PTR [rdi+1200], r11
	mov QWORD PTR [rdi+1208], r12
	mov rdx, QWORD PTR [rdi+7936]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+1168]
	mulx r10, rax, QWORD PTR [rdi+1176]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1184]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1192]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1200]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+1208]
	adcx r13, rax
	adcx r14, rbp
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor ebp, ebp
	add rax, r8
	adc rcx, rdx
	adc rbp, rbp
	sub r9, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rdi+7944]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1168]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1176]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1184]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1192]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1200]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1208]
	adox r14, rax
	adcx r15, rcx
	adox r15, rbp
	adcx r8, rbp
	adox r8, rbp
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor ebp, ebp
	add rax, r9
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rdi+7952]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1168]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1176]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1184]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1192]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1200]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1208]
	adox r15, rax
	adcx r8, rcx
	adox r8, rbp
	adcx r9, rbp
	adox r9, rbp
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rdi+7960]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1168]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1176]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1184]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1192]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1200]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1208]
	adox r8, rax
	adcx r9, rcx
	adox r9, rbp
	adcx r10, rbp
	adox r10, rbp
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rdi+7968]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1168]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1176]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1184]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1192]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1200]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1208]
	adox r9, rax
	adcx r10, rcx
	adox r10, rbp
	adcx r11, rbp
	adox r11, rbp
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rdi+7976]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1168]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1176]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1184]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1192]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1200]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1208]
	adox r10, rax
	adcx r11, rcx
	adox r11, rbp
	adcx r12, rbp
	adox r12, rbp
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r8, rbp
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1216], r14
	mov QWORD PTR [rdi+1224], r15
	mov QWORD PTR [rdi+1232], r8
	mov QWORD PTR [rdi+1240], r9
	mov QWORD PTR [rdi+1248], r10
	mov QWORD PTR [rdi+1256], r11
	mov rdx, QWORD PTR [rdi+832]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+1168]
	mulx r10, rax, QWORD PTR [rdi+1176]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1184]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1192]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1200]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+1208]
	adcx r13, rax
	adcx r14, rbp
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor ebp, ebp
	add rax, r8
	adc rcx, rdx
	adc rbp, rbp
	sub r9, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rdi+840]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1168]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1176]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1184]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1192]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1200]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1208]
	adox r14, rax
	adcx r15, rcx
	adox r15, rbp
	adcx r8, rbp
	adox r8, rbp
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor ebp, ebp
	add rax, r9
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rdi+848]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1168]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1176]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1184]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1192]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1200]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1208]
	adox r15, rax
	adcx r8, rcx
	adox r8, rbp
	adcx r9, rbp
	adox r9, rbp
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rdi+856]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1168]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1176]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1184]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1192]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1200]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1208]
	adox r8, rax
	adcx r9, rcx
	adox r9, rbp
	adcx r10, rbp
	adox r10, rbp
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rdi+864]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1168]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1176]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1184]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1192]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1200]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1208]
	adox r9, rax
	adcx r10, rcx
	adox r10, rbp
	adcx r11, rbp
	adox r11, rbp
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rdi+872]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1168]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1176]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1184]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1192]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1200]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1208]
	adox r10, rax
	adcx r11, rcx
	adox r11, rbp
	adcx r12, rbp
	adox r12, rbp
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r8, rbp
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	mov rdx, QWORD PTR [rdi+7984]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+1264]
	mulx r10, rax, QWORD PTR [rdi+1272]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1280]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1288]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1296]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+1304]
	adcx r13, rax
	adcx r14, rbp
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor ebp, ebp
	add rax, r8
	adc rcx, rdx
	adc rbp, rbp
	sub r9, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rdi+7992]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1264]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1272]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1280]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1288]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1296]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1304]
	adox r14, rax
	adcx r15, rcx
	adox r15, rbp
	adcx r8, rbp
	adox r8, rbp
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor ebp, ebp
	add rax, r9
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rdi+8000]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1264]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1272]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1280]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1288]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1296]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1304]
	adox r15, rax
	adcx r8, rcx
	adox r8, rbp
	adcx r9, rbp
	adox r9, rbp
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rdi+8008]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1264]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1272]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1280]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1288]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1296]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1304]
	adox r8, rax
	adcx r9, rcx
	adox r9, rbp
	adcx r10, rbp
	adox r10, rbp
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rdi+8016]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1264]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1272]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1280]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1288]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1296]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1304]
	adox r9, rax
	adcx r10, rcx
	adox r10, rbp
	adcx r11, rbp
	adox r11, rbp
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rdi+8024]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1264]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1272]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1280]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1288]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1296]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1304]
	adox r10, rax
	adcx r11, rcx
	adox r11, rbp
	adcx r12, rbp
	adox r12, rbp
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r8, rbp
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov rdx, QWORD PTR [rdi+1216]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+1224]
	mulx r10, rax, QWORD PTR [rdi+1232]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1240]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1248]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1256]
	adcx r12, rax
	adcx r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rdx, QWORD PTR [rdi+1224]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1232]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1240]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1248]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+1256]
	adox r13, rax
	adcx r14, rbp
	adox r14, rbp
	mov rdx, QWORD PTR [rdi+1232]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1240]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1248]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+1256]
	adox r14, rax
	adcx r15, rbp
	adox r15, rbp
	mov rdx, QWORD PTR [rdi+1240]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1248]
	adox r14, rax
	adcx r15, rcx
	mulx r8, rax, QWORD PTR [rdi+1256]
	adox r15, rax
	adcx r8, rbp
	adox r8, rbp
	mov rdx, QWORD PTR [rdi+1248]
	xor ebp, ebp
	mulx r9, rax, QWORD PTR [rdi+1256]
	adox r8, rax
	adcx r9, rbp
	adox r9, rbp
	xor ebp, ebp
	mov rdx, QWORD PTR [rdi+1216]
	mulx rcx, rax, rdx
	adcx rbp, rbp
	adox rbp, rax
	mov QWORD PTR [rdi+4048], rbp
	mov rdx, QWORD PTR [rdi+4056]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4056], rdx
	mov rdx, QWORD PTR [rdi+1224]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4064]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4064], rdx
	adcx r10, r10
	adox r10, rcx
	mov rdx, QWORD PTR [rdi+1232]
	mulx rcx, rax, rdx
	adcx r11, r11
	adox r11, rax
	adcx r12, r12
	adox r12, rcx
	mov rdx, QWORD PTR [rdi+1240]
	mulx rcx, rax, rdx
	adcx r13, r13
	adox r13, rax
	adcx r14, r14
	adox r14, rcx
	mov rdx, QWORD PTR [rdi+1248]
	mulx rcx, rax, rdx
	adcx r15, r15
	adox r15, rax
	adcx r8, r8
	adox r8, rcx
	mov rdx, QWORD PTR [rdi+1256]
	mulx rcx, rax, rdx
	adcx r9, r9
	adox r9, rax
	mov edx, 0
	adcx rcx, rdx
	adox rcx, rdx
	mov QWORD PTR [rdi+1312], r13
	mov QWORD PTR [rdi+1320], r14
	mov QWORD PTR [rdi+1328], r15
	mov QWORD PTR [rdi+1336], r8
	mov QWORD PTR [rdi+1344], r9
	mov QWORD PTR [rdi+1352], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r10, rbp
	sbb r11, 0
	sbb r12, 0
	mov r13, rdx
	sbb r13, 0
	movabs rdx, 4294967297
	imul rdx, r14
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r14, rcx
	xor ebp, ebp
	add rax, r14
	adc rcx, rdx
	adc rbp, rbp
	sub r15, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	mov r14, rdx
	sbb r14, 0
	movabs rdx, 4294967297
	imul rdx, r15
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r15, rcx
	xor ebp, ebp
	add rax, r15
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	mov r15, rdx
	sbb r15, 0
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	mov r10, rdx
	sbb r10, 0
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r10, 0
	mov r11, rdx
	sbb r11, 0
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r10, 0
	sbb r11, 0
	mov r12, rdx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1312]
	adc r14, QWORD PTR [rdi+1320]
	adc r15, QWORD PTR [rdi+1328]
	adc r10, QWORD PTR [rdi+1336]
	adc r11, QWORD PTR [rdi+1344]
	adc r12, QWORD PTR [rdi+1352]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1312], r13
	mov QWORD PTR [rdi+1320], r14
	mov QWORD PTR [rdi+1328], r15
	mov QWORD PTR [rdi+1336], r10
	mov QWORD PTR [rdi+1344], r11
	mov QWORD PTR [rdi+1352], r12
	mov rdx, QWORD PTR [rdi+1216]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+1312]
	mulx r10, rax, QWORD PTR [rdi+1320]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1328]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1336]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1344]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+1352]
	adcx r13, rax
	adcx r14, rbp
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor ebp, ebp
	add rax, r8
	adc rcx, rdx
	adc rbp, rbp
	sub r9, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rdi+1224]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r14, rax
	adcx r15, rcx
	adox r15, rbp
	adcx r8, rbp
	adox r8, rbp
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor ebp, ebp
	add rax, r9
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rdi+1232]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r15, rax
	adcx r8, rcx
	adox r8, rbp
	adcx r9, rbp
	adox r9, rbp
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rdi+1240]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r8, rax
	adcx r9, rcx
	adox r9, rbp
	adcx r10, rbp
	adox r10, rbp
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rdi+1248]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r9, rax
	adcx r10, rcx
	adox r10, rbp
	adcx r11, rbp
	adox r11, rbp
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rdi+1256]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r10, rax
	adcx r11, rcx
	adox r11, rbp
	adcx r12, rbp
	adox r12, rbp
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r8, rbp
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
	mov rdx, QWORD PTR [rdi+736]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+1312]
	mulx r10, rax, QWORD PTR [rdi+1320]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1328]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1336]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1344]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+1352]
	adcx r13, rax
	adcx r14, rbp
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor ebp, ebp
	add rax, r8
	adc rcx, rdx
	adc rbp, rbp
	sub r9, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rdi+744]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r14, rax
	adcx r15, rcx
	adox r15, rbp
	adcx r8, rbp
	adox r8, rbp
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor ebp, ebp
	add rax, r9
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rdi+752]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r15, rax
	adcx r8, rcx
	adox r8, rbp
	adcx r9, rbp
	adox r9, rbp
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rdi+760]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r8, rax
	adcx r9, rcx
	adox r9, rbp
	adcx r10, rbp
	adox r10, rbp
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rdi+768]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r9, rax
	adcx r10, rcx
	adox r10, rbp
	adcx r11, rbp
	adox r11, rbp
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rdi+776]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r10, rax
	adcx r11, rcx
	adox r11, rbp
	adcx r12, rbp
	adox r12, rbp
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r8, rbp
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov rdx, QWORD PTR [rdi+1264]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+1272]
	mulx r10, rax, QWORD PTR [rdi+1280]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1288]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1296]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1304]
	adcx r12, rax
	adcx r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rdx, QWORD PTR [rdi+1272]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1280]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1288]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1296]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+1304]
	adox r13, rax
	adcx r14, rbp
	adox r14, rbp
	mov rdx, QWORD PTR [rdi+1280]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1288]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1296]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+1304]
	adox r14, rax
	adcx r15, rbp
	adox r15, rbp
	mov rdx, QWORD PTR [rdi+1288]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1296]
	adox r14, rax
	adcx r15, rcx
	mulx r8, rax, QWORD PTR [rdi+1304]
	adox r15, rax
	adcx r8, rbp
	adox r8, rbp
	mov rdx, QWORD PTR [rdi+1296]
	xor ebp, ebp
	mulx r9, rax, QWORD PTR [rdi+1304]
	adox r8, rax
	adcx r9, rbp
	adox r9, rbp
	xor ebp, ebp
	mov rdx, QWORD PTR [rdi+1264]
	mulx rcx, rax, rdx
	adcx rbp, rbp
	adox rbp, rax
	mov QWORD PTR [rdi+4048], rbp
	mov rdx, QWORD PTR [rdi+4056]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4056], rdx
	mov rdx, QWORD PTR [rdi+1272]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4064]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4064], rdx
	adcx r10, r10
	adox r10, rcx
	mov rdx, QWORD PTR [rdi+1280]
	mulx rcx, rax, rdx
	adcx r11, r11
	adox r11, rax
	adcx r12, r12
	adox r12, rcx
	mov rdx, QWORD PTR [rdi+1288]
	mulx rcx, rax, rdx
	adcx r13, r13
	adox r13, rax
	adcx r14, r14
	adox r14, rcx
	mov rdx, QWORD PTR [rdi+1296]
	mulx rcx, rax, rdx
	adcx r15, r15
	adox r15, rax
	adcx r8, r8
	adox r8, rcx
	mov rdx, QWORD PTR [rdi+1304]
	mulx rcx, rax, rdx
	adcx r9, r9
	adox r9, rax
	mov edx, 0
	adcx rcx, rdx
	adox rcx, rdx
	mov QWORD PTR [rdi+880], r13
	mov QWORD PTR [rdi+888], r14
	mov QWORD PTR [rdi+896], r15
	mov QWORD PTR [rdi+904], r8
	mov QWORD PTR [rdi+912], r9
	mov QWORD PTR [rdi+920], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r10, rbp
	sbb r11, 0
	sbb r12, 0
	mov r13, rdx
	sbb r13, 0
	movabs rdx, 4294967297
	imul rdx, r14
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r14, rcx
	xor ebp, ebp
	add rax, r14
	adc rcx, rdx
	adc rbp, rbp
	sub r15, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	mov r14, rdx
	sbb r14, 0
	movabs rdx, 4294967297
	imul rdx, r15
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r15, rcx
	xor ebp, ebp
	add rax, r15
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	mov r15, rdx
	sbb r15, 0
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	mov r10, rdx
	sbb r10, 0
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r10, 0
	mov r11, rdx
	sbb r11, 0
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r10, 0
	sbb r11, 0
	mov r12, rdx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+880]
	adc r14, QWORD PTR [rdi+888]
	adc r15, QWORD PTR [rdi+896]
	adc r10, QWORD PTR [rdi+904]
	adc r11, QWORD PTR [rdi+912]
	adc r12, QWORD PTR [rdi+920]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+880], r13
	mov QWORD PTR [rdi+888], r14
	mov QWORD PTR [rdi+896], r15
	mov QWORD PTR [rdi+904], r10
	mov QWORD PTR [rdi+912], r11
	mov QWORD PTR [rdi+920], r12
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov rdx, QWORD PTR [rdi+1264]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+1312]
	mulx r10, rax, QWORD PTR [rdi+1320]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1328]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1336]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1344]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+1352]
	adcx r13, rax
	adcx r14, rbp
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor ebp, ebp
	add rax, r8
	adc rcx, rdx
	adc rbp, rbp
	sub r9, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rdi+1272]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r14, rax
	adcx r15, rcx
	adox r15, rbp
	adcx r8, rbp
	adox r8, rbp
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor ebp, ebp
	add rax, r9
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rdi+1280]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r15, rax
	adcx r8, rcx
	adox r8, rbp
	adcx r9, rbp
	adox r9, rbp
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rdi+1288]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r8, rax
	adcx r9, rcx
	adox r9, rbp
	adcx r10, rbp
	adox r10, rbp
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rdi+1296]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r9, rax
	adcx r10, rcx
	adox r10, rbp
	adcx r11, rbp
	adox r11, rbp
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rdi+1304]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1312]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1320]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1352]
	adox r10, rax
	adcx r11, rcx
	adox r11, rbp
	adcx r12, rbp
	adox r12, rbp
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r8, rbp
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov rdx, QWORD PTR [rdi+784]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+1360]
	mulx r10, rax, QWORD PTR [rdi+1368]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1376]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1384]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1392]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+1400]
	adcx r13, rax
	adcx r14, rbp
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor ebp, ebp
	add rax, r8
	adc rcx, rdx
	adc rbp, rbp
	sub r9, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rdi+792]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1360]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1368]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1376]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1384]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1392]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1400]
	adox r14, rax
	adcx r15, rcx
	adox r15, rbp
	adcx r8, rbp
	adox r8, rbp
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor ebp, ebp
	add rax, r9
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rdi+800]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1360]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1368]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1376]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1384]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1392]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1400]
	adox r15, rax
	adcx r8, rcx
	adox r8, rbp
	adcx r9, rbp
	adox r9, rbp
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rdi+808]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1360]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1368]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1376]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1384]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1392]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1400]
	adox r8, rax
	adcx r9, rcx
	adox r9, rbp
	adcx r10, rbp
	adox r10, rbp
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rdi+816]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1360]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1368]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1376]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1384]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1392]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1400]
	adox r9, rax
	adcx r10, rcx
	adox r10, rbp
	adcx r11, rbp
	adox r11, rbp
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rdi+824]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1360]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1368]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1376]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1384]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1392]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1400]
	adox r10, rax
	adcx r11, rcx
	adox r11, rbp
	adcx r12, rbp
	adox r12, rbp
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r8, rbp
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov rdx, QWORD PTR [rdi+832]
	xor ebp, ebp
	mulx r9, r8, QWORD PTR [rdi+1216]
	mulx r10, rax, QWORD PTR [rdi+1224]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1232]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1240]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1248]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+1256]
	adcx r13, rax
	adcx r14, rbp
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor ebp, ebp
	add rax, r8
	adc rcx, rdx
	adc rbp, rbp
	sub r9, rax
	sbb r10, rcx
	sbb r11, rbp
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rdi+840]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1216]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1224]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1232]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1240]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1248]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1256]
	adox r14, rax
	adcx r15, rcx
	adox r15, rbp
	adcx r8, rbp
	adox r8, rbp
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor ebp, ebp
	add rax, r9
	adc rcx, rdx
	adc rbp, rbp
	sub r10, rax
	sbb r11, rcx
	sbb r12, rbp
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rdi+848]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1216]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1224]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1232]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1240]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1248]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1256]
	adox r15, rax
	adcx r8, rcx
	adox r8, rbp
	adcx r9, rbp
	adox r9, rbp
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor ebp, ebp
	add rax, r10
	adc rcx, rdx
	adc rbp, rbp
	sub r11, rax
	sbb r12, rcx
	sbb r13, rbp
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rdi+856]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1216]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1224]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1232]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1240]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1248]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1256]
	adox r8, rax
	adcx r9, rcx
	adox r9, rbp
	adcx r10, rbp
	adox r10, rbp
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor ebp, ebp
	add rax, r11
	adc rcx, rdx
	adc rbp, rbp
	sub r12, rax
	sbb r13, rcx
	sbb r14, rbp
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rdi+864]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1216]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1224]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1232]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1240]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1248]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1256]
	adox r9, rax
	adcx r10, rcx
	adox r10, rbp
	adcx r11, rbp
	adox r11, rbp
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor ebp, ebp
	add rax, r12
	adc rcx, rdx
	adc rbp, rbp
	sub r13, rax
	sbb r14, rcx
	sbb r15, rbp
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rdi+872]
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+1216]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+1224]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+1232]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+1240]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+1248]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+1256]
	adox r10, rax
	adcx r11, rcx
	adox r11, rbp
	adcx r12, rbp
	adox r12, rbp
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor ebp, ebp
	add rax, r13
	adc rcx, rdx
	adc rbp, rbp
	sub r14, rax
	sbb r15, rcx
	sbb r8, rbp
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov QWORD PTR [rdi+992], r8
	mov QWORD PTR [rdi+1000], r9
	mov QWORD PTR [rdi+1008], r10
	mov QWORD PTR [rdi+1016], r11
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
	jne 23b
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 1168
	mov ecx, 832
	call {vg_p384_mul_mod_p_adx}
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
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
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
	mov rbp, QWORD PTR [rdi+8]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6
