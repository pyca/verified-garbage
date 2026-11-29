// The functions of `src/x448.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x448_exchange_adx:
	push rdi
	call {vg_x448_adx}
	pop rdx
	mov rcx, 0
	movzx eax, BYTE PTR [rdx]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+1]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+2]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+3]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+4]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+5]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+6]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+7]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+8]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+9]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+10]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+11]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+12]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+13]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+14]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+15]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+16]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+17]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+18]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+19]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+20]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+21]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+22]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+23]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+24]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+25]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+26]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+27]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+28]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+29]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+30]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+31]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+32]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+33]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+34]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+35]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+36]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+37]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+38]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+39]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+40]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+41]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+42]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+43]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+44]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+45]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+46]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+47]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+48]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+49]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+50]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+51]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+52]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+53]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+54]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+55]
	or rcx, rax
	sub rcx, 1
	shr rcx, 63
	xor rcx, 1
	mov rax, rcx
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
	lea rsp, [rsp-16]
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+16]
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

vg_x448_base_adx:
	mov rcx, rdx
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov r15, rdi
	mov rdi, rcx
	mov r8d, 5
	mov r9d, 0
	mov r10d, 0
	mov r11d, 0
	mov r12d, 0
	mov r13d, 0
	mov r14d, 0
	mov QWORD PTR [rdi+64], r8
	mov QWORD PTR [rdi+72], r9
	mov QWORD PTR [rdi+80], r10
	mov QWORD PTR [rdi+88], r11
	mov QWORD PTR [rdi+96], r12
	mov QWORD PTR [rdi+104], r13
	mov QWORD PTR [rdi+112], r14
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	xor eax, eax
	mov edx, 1
	mov QWORD PTR [rdi+128], rdx
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+192], rax
	mov QWORD PTR [rdi+200], rax
	mov QWORD PTR [rdi+208], rax
	mov QWORD PTR [rdi+216], rax
	mov QWORD PTR [rdi+224], rax
	mov QWORD PTR [rdi+232], rax
	mov QWORD PTR [rdi+240], rax
	mov QWORD PTR [rdi+320], rdx
	mov QWORD PTR [rdi+328], rax
	mov QWORD PTR [rdi+336], rax
	mov QWORD PTR [rdi+344], rax
	mov QWORD PTR [rdi+352], rax
	mov QWORD PTR [rdi+360], rax
	mov QWORD PTR [rdi+368], rax
	mov QWORD PTR [rdi+48], rax
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rsi+rbx*1]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2048], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2049], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2050], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2051], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2052], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2053], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2054], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2055], dl
	add rbx, 1
	cmp rbx, 56
	jne 20b
	xor eax, eax
	mov BYTE PTR [rdi+2048], al
	mov BYTE PTR [rdi+2049], al
	mov eax, 1
	mov BYTE PTR [rdi+2495], al
	mov rsi, r15
	call {vg_x448_ladder_adx}
	mov rdx, QWORD PTR [rdi+48]
	xor ecx, ecx
	sub rcx, rdx
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+256]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+256], rdx
	mov rax, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+264]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+264], rdx
	mov rax, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+272]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+272], rdx
	mov rax, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+280]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+280], rdx
	mov rax, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+288]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+288], rdx
	mov rax, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+296]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+296], rdx
	mov rax, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+304]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+304], rdx
	mov rax, QWORD PTR [rdi+192]
	mov rdx, QWORD PTR [rdi+320]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+192], rax
	mov QWORD PTR [rdi+320], rdx
	mov rax, QWORD PTR [rdi+200]
	mov rdx, QWORD PTR [rdi+328]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+200], rax
	mov QWORD PTR [rdi+328], rdx
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+336]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+208], rax
	mov QWORD PTR [rdi+336], rdx
	mov rax, QWORD PTR [rdi+216]
	mov rdx, QWORD PTR [rdi+344]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+216], rax
	mov QWORD PTR [rdi+344], rdx
	mov rax, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+352]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+224], rax
	mov QWORD PTR [rdi+352], rdx
	mov rax, QWORD PTR [rdi+232]
	mov rdx, QWORD PTR [rdi+360]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+232], rax
	mov QWORD PTR [rdi+360], rdx
	mov rax, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+368]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+240], rax
	mov QWORD PTR [rdi+368], rdx
	mov r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+216]
	mov r12, QWORD PTR [rdi+224]
	mov r13, QWORD PTR [rdi+232]
	mov r14, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r14
	mov ebx, 1
	mov eax, 192
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 2
	mov eax, 1024
	mov edx, 1024
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 4
	mov eax, 1088
	mov edx, 1088
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 8
	mov eax, 1152
	mov edx, 1152
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 16
	mov eax, 1216
	mov edx, 1216
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 32
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 64
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 64
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 16
	mov eax, 1216
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 8
	mov eax, 1152
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 4
	mov eax, 1088
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 2
	mov eax, 1024
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 1
	mov eax, 192
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 223
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 2
	mov eax, 192
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	mov rdx, QWORD PTR [rdi+1408]
	xor r15d, r15d
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+128]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+136]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+152]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+160]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+168]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r14, rax
	adcx r15, rcx
	adox r15, rbp
	mov QWORD PTR [rdi+1536], r8
	mov rdx, QWORD PTR [rdi+1416]
	xor r8d, r8d
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+128]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+136]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+152]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+160]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+168]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r15, rax
	adcx r8, rcx
	adox r8, rbp
	mov QWORD PTR [rdi+1544], r9
	mov rdx, QWORD PTR [rdi+1424]
	xor r9d, r9d
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+128]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+136]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+152]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+160]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+168]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r8, rax
	adcx r9, rcx
	adox r9, rbp
	mov QWORD PTR [rdi+1552], r10
	mov rdx, QWORD PTR [rdi+1432]
	xor r10d, r10d
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+128]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+136]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+152]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+160]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+168]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r9, rax
	adcx r10, rcx
	adox r10, rbp
	mov QWORD PTR [rdi+1560], r11
	mov rdx, QWORD PTR [rdi+1440]
	xor r11d, r11d
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+128]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+136]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+152]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+160]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+168]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r10, rax
	adcx r11, rcx
	adox r11, rbp
	mov QWORD PTR [rdi+1568], r12
	mov rdx, QWORD PTR [rdi+1448]
	xor r12d, r12d
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+128]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+136]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+152]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+160]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+168]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r11, rax
	adcx r12, rcx
	adox r12, rbp
	mov QWORD PTR [rdi+1576], r13
	mov rdx, QWORD PTR [rdi+1456]
	xor r13d, r13d
	xor ebp, ebp
	mulx rcx, rax, QWORD PTR [rdi+128]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+136]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+152]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+160]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+168]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r12, rax
	adcx r13, rcx
	adox r13, rbp
	mov QWORD PTR [rdi+1584], r14
	mov QWORD PTR [rdi+1592], r15
	mov QWORD PTR [rdi+1600], r8
	mov QWORD PTR [rdi+1608], r9
	mov QWORD PTR [rdi+1616], r10
	mov QWORD PTR [rdi+1624], r11
	mov QWORD PTR [rdi+1632], r12
	mov QWORD PTR [rdi+1640], r13
	xor r15d, r15d
	mov r8, QWORD PTR [rdi+1536]
	mov r9, QWORD PTR [rdi+1544]
	mov r10, QWORD PTR [rdi+1552]
	mov r11, QWORD PTR [rdi+1560]
	mov r12, QWORD PTR [rdi+1568]
	mov r13, QWORD PTR [rdi+1576]
	mov r14, QWORD PTR [rdi+1584]
	add r8, QWORD PTR [rdi+1592]
	adc r9, QWORD PTR [rdi+1600]
	adc r10, QWORD PTR [rdi+1608]
	adc r11, QWORD PTR [rdi+1616]
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rax, QWORD PTR [rdi+1616]
	mov edx, eax
	sub rax, rdx
	add r11, rax
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rcx, QWORD PTR [rdi+1588]
	mov edx, ecx
	sub rcx, rdx
	mov edx, DWORD PTR [rdi+1644]
	add rcx, rdx
	add r8, QWORD PTR [rdi+1620]
	adc r9, QWORD PTR [rdi+1628]
	adc r10, QWORD PTR [rdi+1636]
	adc r11, rcx
	adc r12, QWORD PTR [rdi+1596]
	adc r13, QWORD PTR [rdi+1604]
	adc r14, QWORD PTR [rdi+1612]
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	mov r15d, 1
	mov r8, QWORD PTR [rdi+128]
	mov r9, QWORD PTR [rdi+136]
	mov r10, QWORD PTR [rdi+144]
	mov r11, QWORD PTR [rdi+152]
	mov r12, QWORD PTR [rdi+160]
	mov r13, QWORD PTR [rdi+168]
	mov r14, QWORD PTR [rdi+176]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+128]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+136]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+144]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+152]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+160]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+168]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+176]
	xor r14, rax
	and r14, r15
	xor r14, rax
	mov QWORD PTR [rsi], r8
	mov QWORD PTR [rsi+8], r9
	mov QWORD PTR [rsi+16], r10
	mov QWORD PTR [rsi+24], r11
	mov QWORD PTR [rsi+32], r12
	mov QWORD PTR [rsi+40], r13
	mov QWORD PTR [rsi+48], r14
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
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_x448_exchange:
	push rdi
	call {vg_x448}
	pop rdx
	mov rcx, 0
	movzx eax, BYTE PTR [rdx]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+1]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+2]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+3]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+4]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+5]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+6]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+7]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+8]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+9]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+10]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+11]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+12]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+13]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+14]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+15]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+16]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+17]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+18]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+19]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+20]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+21]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+22]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+23]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+24]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+25]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+26]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+27]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+28]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+29]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+30]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+31]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+32]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+33]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+34]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+35]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+36]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+37]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+38]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+39]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+40]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+41]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+42]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+43]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+44]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+45]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+46]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+47]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+48]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+49]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+50]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+51]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+52]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+53]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+54]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+55]
	or rcx, rax
	sub rcx, 1
	shr rcx, 63
	xor rcx, 1
	mov rax, rcx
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
	lea rsp, [rsp-16]
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+16]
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

vg_x448_base:
	mov rcx, rdx
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov r15, rdi
	mov rdi, rcx
	mov r8d, 5
	mov r9d, 0
	mov r10d, 0
	mov r11d, 0
	mov r12d, 0
	mov r13d, 0
	mov r14d, 0
	mov QWORD PTR [rdi+64], r8
	mov QWORD PTR [rdi+72], r9
	mov QWORD PTR [rdi+80], r10
	mov QWORD PTR [rdi+88], r11
	mov QWORD PTR [rdi+96], r12
	mov QWORD PTR [rdi+104], r13
	mov QWORD PTR [rdi+112], r14
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	xor eax, eax
	mov edx, 1
	mov QWORD PTR [rdi+128], rdx
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+192], rax
	mov QWORD PTR [rdi+200], rax
	mov QWORD PTR [rdi+208], rax
	mov QWORD PTR [rdi+216], rax
	mov QWORD PTR [rdi+224], rax
	mov QWORD PTR [rdi+232], rax
	mov QWORD PTR [rdi+240], rax
	mov QWORD PTR [rdi+320], rdx
	mov QWORD PTR [rdi+328], rax
	mov QWORD PTR [rdi+336], rax
	mov QWORD PTR [rdi+344], rax
	mov QWORD PTR [rdi+352], rax
	mov QWORD PTR [rdi+360], rax
	mov QWORD PTR [rdi+368], rax
	mov QWORD PTR [rdi+48], rax
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rsi+rbx*1]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2048], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2049], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2050], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2051], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2052], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2053], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2054], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2055], dl
	add rbx, 1
	cmp rbx, 56
	jne 20b
	xor eax, eax
	mov BYTE PTR [rdi+2048], al
	mov BYTE PTR [rdi+2049], al
	mov eax, 1
	mov BYTE PTR [rdi+2495], al
	mov rsi, r15
	call {vg_x448_ladder}
	mov rdx, QWORD PTR [rdi+48]
	xor ecx, ecx
	sub rcx, rdx
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+256]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+256], rdx
	mov rax, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+264]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+264], rdx
	mov rax, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+272]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+272], rdx
	mov rax, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+280]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+280], rdx
	mov rax, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+288]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+288], rdx
	mov rax, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+296]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+296], rdx
	mov rax, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+304]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+304], rdx
	mov rax, QWORD PTR [rdi+192]
	mov rdx, QWORD PTR [rdi+320]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+192], rax
	mov QWORD PTR [rdi+320], rdx
	mov rax, QWORD PTR [rdi+200]
	mov rdx, QWORD PTR [rdi+328]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+200], rax
	mov QWORD PTR [rdi+328], rdx
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+336]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+208], rax
	mov QWORD PTR [rdi+336], rdx
	mov rax, QWORD PTR [rdi+216]
	mov rdx, QWORD PTR [rdi+344]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+216], rax
	mov QWORD PTR [rdi+344], rdx
	mov rax, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+352]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+224], rax
	mov QWORD PTR [rdi+352], rdx
	mov rax, QWORD PTR [rdi+232]
	mov rdx, QWORD PTR [rdi+360]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+232], rax
	mov QWORD PTR [rdi+360], rdx
	mov rax, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+368]
	mov r8, rax
	xor r8, rdx
	and r8, rcx
	xor rax, r8
	xor rdx, r8
	mov QWORD PTR [rdi+240], rax
	mov QWORD PTR [rdi+368], rdx
	mov r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+216]
	mov r12, QWORD PTR [rdi+224]
	mov r13, QWORD PTR [rdi+232]
	mov r14, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r14
	mov ebx, 1
	mov eax, 192
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 2
	mov eax, 1024
	mov edx, 1024
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 4
	mov eax, 1088
	mov edx, 1088
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 8
	mov eax, 1152
	mov edx, 1152
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 16
	mov eax, 1216
	mov edx, 1216
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 32
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 64
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 64
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 16
	mov eax, 1216
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 8
	mov eax, 1152
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 4
	mov eax, 1088
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 2
	mov eax, 1024
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 1
	mov eax, 192
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 223
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 2
	mov eax, 192
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	mov r14, QWORD PTR [rdi+1456]
	xor r15d, r15d
	xor ecx, ecx
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+128]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1536], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+128]
	mul r9
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+136]
	mul r8
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1544], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+128]
	mul r10
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+136]
	mul r9
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+144]
	mul r8
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1552], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+128]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+136]
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+144]
	mul r9
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+152]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1560], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+128]
	mul r12
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+136]
	mul r11
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+144]
	mul r10
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+152]
	mul r9
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+160]
	mul r8
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1568], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+128]
	mul r13
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+136]
	mul r12
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+144]
	mul r11
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+152]
	mul r10
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+160]
	mul r9
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+168]
	mul r8
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1576], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+128]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+136]
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+144]
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+152]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+160]
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+168]
	mul r9
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+176]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1584], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+136]
	mul r14
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+144]
	mul r13
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+152]
	mul r12
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+160]
	mul r11
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+168]
	mul r10
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+176]
	mul r9
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1592], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+144]
	mul r14
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+152]
	mul r13
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+160]
	mul r12
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+168]
	mul r11
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+176]
	mul r10
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1600], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+152]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+160]
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+168]
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+176]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1608], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+160]
	mul r14
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+168]
	mul r13
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+176]
	mul r12
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1616], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+168]
	mul r14
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+176]
	mul r13
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1624], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+176]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1632], r15
	xor r15d, r15d
	mov QWORD PTR [rdi+1640], rcx
	xor ecx, ecx
	xor r15d, r15d
	mov r8, QWORD PTR [rdi+1536]
	mov r9, QWORD PTR [rdi+1544]
	mov r10, QWORD PTR [rdi+1552]
	mov r11, QWORD PTR [rdi+1560]
	mov r12, QWORD PTR [rdi+1568]
	mov r13, QWORD PTR [rdi+1576]
	mov r14, QWORD PTR [rdi+1584]
	add r8, QWORD PTR [rdi+1592]
	adc r9, QWORD PTR [rdi+1600]
	adc r10, QWORD PTR [rdi+1608]
	adc r11, QWORD PTR [rdi+1616]
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rax, QWORD PTR [rdi+1616]
	mov edx, eax
	sub rax, rdx
	add r11, rax
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rcx, QWORD PTR [rdi+1588]
	mov edx, ecx
	sub rcx, rdx
	mov edx, DWORD PTR [rdi+1644]
	add rcx, rdx
	add r8, QWORD PTR [rdi+1620]
	adc r9, QWORD PTR [rdi+1628]
	adc r10, QWORD PTR [rdi+1636]
	adc r11, rcx
	adc r12, QWORD PTR [rdi+1596]
	adc r13, QWORD PTR [rdi+1604]
	adc r14, QWORD PTR [rdi+1612]
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	mov r15d, 1
	mov r8, QWORD PTR [rdi+128]
	mov r9, QWORD PTR [rdi+136]
	mov r10, QWORD PTR [rdi+144]
	mov r11, QWORD PTR [rdi+152]
	mov r12, QWORD PTR [rdi+160]
	mov r13, QWORD PTR [rdi+168]
	mov r14, QWORD PTR [rdi+176]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+128]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+136]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+144]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+152]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+160]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+168]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+176]
	xor r14, rax
	and r14, r15
	xor r14, rax
	mov QWORD PTR [rsi], r8
	mov QWORD PTR [rsi+8], r9
	mov QWORD PTR [rsi+16], r10
	mov QWORD PTR [rsi+24], r11
	mov QWORD PTR [rsi+32], r12
	mov QWORD PTR [rsi+40], r13
	mov QWORD PTR [rsi+48], r14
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
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6
