// The functions of `src/internal/vg_ecdsa_brainpoolp512r1_sign_k.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_sign_k:
	call {vg_brainpoolp512r1_setup}
	mov ebx, 0
20:
	movzx eax, BYTE PTR [rdi+rbx*1+2048]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2944], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2945], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2946], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2947], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2948], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2949], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2950], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2951], dl
	add rbx, 1
	cmp rbx, 64
	jne 20b
	call {vg_brainpoolp512r1_bits_p}
	call {vg_brainpoolp512r1_bits_n}
	call {vg_brainpoolp512r1_comb_g}
	call {vg_brainpoolp512r1_inv_mod_p}
	call {vg_brainpoolp512r1_affine_x}
	mov r9d, 0
	mov r8, QWORD PTR [rdi+2304]
	add r8, QWORD PTR [rdi+256]
	mov QWORD PTR [rdi+192], r8
	mov r8, QWORD PTR [rdi+2312]
	adc r8, QWORD PTR [rdi+264]
	mov QWORD PTR [rdi+200], r8
	mov r8, QWORD PTR [rdi+2320]
	adc r8, QWORD PTR [rdi+272]
	mov QWORD PTR [rdi+208], r8
	mov r8, QWORD PTR [rdi+2328]
	adc r8, QWORD PTR [rdi+280]
	mov QWORD PTR [rdi+216], r8
	mov r8, QWORD PTR [rdi+2336]
	adc r8, QWORD PTR [rdi+288]
	mov QWORD PTR [rdi+224], r8
	mov r8, QWORD PTR [rdi+2344]
	adc r8, QWORD PTR [rdi+296]
	mov QWORD PTR [rdi+232], r8
	mov r8, QWORD PTR [rdi+2352]
	adc r8, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+240], r8
	mov r8, QWORD PTR [rdi+2360]
	adc r8, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+248], r8
	adc r9, 0
	mov r8, QWORD PTR [rdi+192]
	sub r8, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+2368], r8
	mov r8, QWORD PTR [rdi+200]
	sbb r8, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+2376], r8
	mov r8, QWORD PTR [rdi+208]
	sbb r8, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+2384], r8
	mov r8, QWORD PTR [rdi+216]
	sbb r8, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+2392], r8
	mov r8, QWORD PTR [rdi+224]
	sbb r8, QWORD PTR [rdi+160]
	mov QWORD PTR [rdi+2400], r8
	mov r8, QWORD PTR [rdi+232]
	sbb r8, QWORD PTR [rdi+168]
	mov QWORD PTR [rdi+2408], r8
	mov r8, QWORD PTR [rdi+240]
	sbb r8, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+2416], r8
	mov r8, QWORD PTR [rdi+248]
	sbb r8, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+2424], r8
	mov rax, r9
	sbb rax, 0
	sbb rax, rax
	xor rax, -1
	mov rdx, QWORD PTR [rdi+2368]
	mov r8, QWORD PTR [rdi+192]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2368], rdx
	mov rdx, QWORD PTR [rdi+2376]
	mov r8, QWORD PTR [rdi+200]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2376], rdx
	mov rdx, QWORD PTR [rdi+2384]
	mov r8, QWORD PTR [rdi+208]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2384], rdx
	mov rdx, QWORD PTR [rdi+2392]
	mov r8, QWORD PTR [rdi+216]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2392], rdx
	mov rdx, QWORD PTR [rdi+2400]
	mov r8, QWORD PTR [rdi+224]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2400], rdx
	mov rdx, QWORD PTR [rdi+2408]
	mov r8, QWORD PTR [rdi+232]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2408], rdx
	mov rdx, QWORD PTR [rdi+2416]
	mov r8, QWORD PTR [rdi+240]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2416], rdx
	mov rdx, QWORD PTR [rdi+2424]
	mov r8, QWORD PTR [rdi+248]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2424], rdx
	mov r9d, 0
	mov r10d, 0
	mov r11d, 0
	mov rcx, QWORD PTR [rdi+704]
	mov rax, QWORD PTR [rdi+2048]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	movabs rcx, -5960140139473965017
	imul rcx, r11
	mov QWORD PTR [rdi+192], rcx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+712]
	mov rax, QWORD PTR [rdi+2048]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+704]
	mov rax, QWORD PTR [rdi+2056]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+136]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	movabs rcx, -5960140139473965017
	imul rcx, r9
	mov QWORD PTR [rdi+200], rcx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+720]
	mov rax, QWORD PTR [rdi+2048]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+712]
	mov rax, QWORD PTR [rdi+2056]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+704]
	mov rax, QWORD PTR [rdi+2064]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+144]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+136]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	movabs rcx, -5960140139473965017
	imul rcx, r10
	mov QWORD PTR [rdi+208], rcx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+728]
	mov rax, QWORD PTR [rdi+2048]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+720]
	mov rax, QWORD PTR [rdi+2056]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+712]
	mov rax, QWORD PTR [rdi+2064]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+704]
	mov rax, QWORD PTR [rdi+2072]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+152]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+144]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+136]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	movabs rcx, -5960140139473965017
	imul rcx, r11
	mov QWORD PTR [rdi+216], rcx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+736]
	mov rax, QWORD PTR [rdi+2048]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+728]
	mov rax, QWORD PTR [rdi+2056]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+720]
	mov rax, QWORD PTR [rdi+2064]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+712]
	mov rax, QWORD PTR [rdi+2072]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+704]
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+152]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+144]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+136]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	movabs rcx, -5960140139473965017
	imul rcx, r9
	mov QWORD PTR [rdi+224], rcx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+744]
	mov rax, QWORD PTR [rdi+2048]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+736]
	mov rax, QWORD PTR [rdi+2056]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+728]
	mov rax, QWORD PTR [rdi+2064]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+720]
	mov rax, QWORD PTR [rdi+2072]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+712]
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+704]
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+168]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+152]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+144]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+136]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	movabs rcx, -5960140139473965017
	imul rcx, r10
	mov QWORD PTR [rdi+232], rcx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+752]
	mov rax, QWORD PTR [rdi+2048]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+744]
	mov rax, QWORD PTR [rdi+2056]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+736]
	mov rax, QWORD PTR [rdi+2064]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+728]
	mov rax, QWORD PTR [rdi+2072]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+720]
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+712]
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+704]
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+176]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+168]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+152]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+144]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+136]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	movabs rcx, -5960140139473965017
	imul rcx, r11
	mov QWORD PTR [rdi+240], rcx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+760]
	mov rax, QWORD PTR [rdi+2048]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+752]
	mov rax, QWORD PTR [rdi+2056]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+744]
	mov rax, QWORD PTR [rdi+2064]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+736]
	mov rax, QWORD PTR [rdi+2072]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+728]
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+720]
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+712]
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+704]
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+184]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+176]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+168]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+152]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+144]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+136]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	movabs rcx, -5960140139473965017
	imul rcx, r9
	mov QWORD PTR [rdi+248], rcx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+760]
	mov rax, QWORD PTR [rdi+2056]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+752]
	mov rax, QWORD PTR [rdi+2064]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+744]
	mov rax, QWORD PTR [rdi+2072]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+736]
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+728]
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+720]
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+712]
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+184]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+176]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+168]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+152]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+144]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+136]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+192], r10
	mov r10d, 0
	mov rcx, QWORD PTR [rdi+760]
	mov rax, QWORD PTR [rdi+2064]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+752]
	mov rax, QWORD PTR [rdi+2072]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+744]
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+736]
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+728]
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+720]
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+184]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+176]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+168]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+152]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+144]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov QWORD PTR [rdi+200], r11
	mov r11d, 0
	mov rcx, QWORD PTR [rdi+760]
	mov rax, QWORD PTR [rdi+2072]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+752]
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+744]
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+736]
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+728]
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+184]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+176]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+168]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+152]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov QWORD PTR [rdi+208], r9
	mov r9d, 0
	mov rcx, QWORD PTR [rdi+760]
	mov rax, QWORD PTR [rdi+2080]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+752]
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+744]
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+736]
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+184]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+176]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+168]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+216], r10
	mov r10d, 0
	mov rcx, QWORD PTR [rdi+760]
	mov rax, QWORD PTR [rdi+2088]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+752]
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+744]
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+184]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+176]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+168]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov QWORD PTR [rdi+224], r11
	mov r11d, 0
	mov rcx, QWORD PTR [rdi+760]
	mov rax, QWORD PTR [rdi+2096]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+752]
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+184]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+176]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov QWORD PTR [rdi+232], r9
	mov r9d, 0
	mov rcx, QWORD PTR [rdi+760]
	mov rax, QWORD PTR [rdi+2104]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+184]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+240], r10
	mov r10d, 0
	mov QWORD PTR [rdi+248], r11
	mov r11d, 0
	mov r8, QWORD PTR [rdi+192]
	sub r8, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+2432], r8
	mov r8, QWORD PTR [rdi+200]
	sbb r8, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+2440], r8
	mov r8, QWORD PTR [rdi+208]
	sbb r8, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+2448], r8
	mov r8, QWORD PTR [rdi+216]
	sbb r8, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+2456], r8
	mov r8, QWORD PTR [rdi+224]
	sbb r8, QWORD PTR [rdi+160]
	mov QWORD PTR [rdi+2464], r8
	mov r8, QWORD PTR [rdi+232]
	sbb r8, QWORD PTR [rdi+168]
	mov QWORD PTR [rdi+2472], r8
	mov r8, QWORD PTR [rdi+240]
	sbb r8, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+2480], r8
	mov r8, QWORD PTR [rdi+248]
	sbb r8, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+2488], r8
	mov rax, r9
	sbb rax, 0
	sbb rax, rax
	xor rax, -1
	mov rdx, QWORD PTR [rdi+2432]
	mov r8, QWORD PTR [rdi+192]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2432], rdx
	mov rdx, QWORD PTR [rdi+2440]
	mov r8, QWORD PTR [rdi+200]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2440], rdx
	mov rdx, QWORD PTR [rdi+2448]
	mov r8, QWORD PTR [rdi+208]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2448], rdx
	mov rdx, QWORD PTR [rdi+2456]
	mov r8, QWORD PTR [rdi+216]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2456], rdx
	mov rdx, QWORD PTR [rdi+2464]
	mov r8, QWORD PTR [rdi+224]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2464], rdx
	mov rdx, QWORD PTR [rdi+2472]
	mov r8, QWORD PTR [rdi+232]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2472], rdx
	mov rdx, QWORD PTR [rdi+2480]
	mov r8, QWORD PTR [rdi+240]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2480], rdx
	mov rdx, QWORD PTR [rdi+2488]
	mov r8, QWORD PTR [rdi+248]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2488], rdx
	mov rdx, QWORD PTR [rdi+2112]
	sub rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+2120]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2128]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2136]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2144]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2152]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2160]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2168]
	sbb rdx, QWORD PTR [rdi+184]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+2112]
	or rdx, QWORD PTR [rdi+2120]
	or rdx, QWORD PTR [rdi+2128]
	or rdx, QWORD PTR [rdi+2136]
	or rdx, QWORD PTR [rdi+2144]
	or rdx, QWORD PTR [rdi+2152]
	or rdx, QWORD PTR [rdi+2160]
	or rdx, QWORD PTR [rdi+2168]
	mov ecx, 0
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rdx, QWORD PTR [rdi+2048]
	sub rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+2056]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2064]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2072]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2080]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2088]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2096]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2104]
	sbb rdx, QWORD PTR [rdi+184]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+2048]
	or rdx, QWORD PTR [rdi+2056]
	or rdx, QWORD PTR [rdi+2064]
	or rdx, QWORD PTR [rdi+2072]
	or rdx, QWORD PTR [rdi+2080]
	or rdx, QWORD PTR [rdi+2088]
	or rdx, QWORD PTR [rdi+2096]
	or rdx, QWORD PTR [rdi+2104]
	mov ecx, 0
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rdx, QWORD PTR [rdi+2368]
	or rdx, QWORD PTR [rdi+2376]
	or rdx, QWORD PTR [rdi+2384]
	or rdx, QWORD PTR [rdi+2392]
	or rdx, QWORD PTR [rdi+2400]
	or rdx, QWORD PTR [rdi+2408]
	or rdx, QWORD PTR [rdi+2416]
	or rdx, QWORD PTR [rdi+2424]
	mov ecx, 0
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	call {vg_brainpoolp512r1_inv_mod_n}
	mov r12, rsi
	mov esi, 2496
	mov edx, 2368
	mov ecx, 704
	call {vg_brainpoolp512r1_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2560
	mov edx, 2112
	mov ecx, 704
	call {vg_brainpoolp512r1_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2624
	mov edx, 2176
	mov ecx, 704
	call {vg_brainpoolp512r1_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2688
	mov edx, 2496
	mov ecx, 2560
	call {vg_brainpoolp512r1_mul_mod_n}
	mov rsi, r12
	mov r9d, 0
	mov r8, QWORD PTR [rdi+2688]
	add r8, QWORD PTR [rdi+2624]
	mov QWORD PTR [rdi+192], r8
	mov r8, QWORD PTR [rdi+2696]
	adc r8, QWORD PTR [rdi+2632]
	mov QWORD PTR [rdi+200], r8
	mov r8, QWORD PTR [rdi+2704]
	adc r8, QWORD PTR [rdi+2640]
	mov QWORD PTR [rdi+208], r8
	mov r8, QWORD PTR [rdi+2712]
	adc r8, QWORD PTR [rdi+2648]
	mov QWORD PTR [rdi+216], r8
	mov r8, QWORD PTR [rdi+2720]
	adc r8, QWORD PTR [rdi+2656]
	mov QWORD PTR [rdi+224], r8
	mov r8, QWORD PTR [rdi+2728]
	adc r8, QWORD PTR [rdi+2664]
	mov QWORD PTR [rdi+232], r8
	mov r8, QWORD PTR [rdi+2736]
	adc r8, QWORD PTR [rdi+2672]
	mov QWORD PTR [rdi+240], r8
	mov r8, QWORD PTR [rdi+2744]
	adc r8, QWORD PTR [rdi+2680]
	mov QWORD PTR [rdi+248], r8
	adc r9, 0
	mov r8, QWORD PTR [rdi+192]
	sub r8, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+2688], r8
	mov r8, QWORD PTR [rdi+200]
	sbb r8, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+2696], r8
	mov r8, QWORD PTR [rdi+208]
	sbb r8, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+2704], r8
	mov r8, QWORD PTR [rdi+216]
	sbb r8, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+2712], r8
	mov r8, QWORD PTR [rdi+224]
	sbb r8, QWORD PTR [rdi+160]
	mov QWORD PTR [rdi+2720], r8
	mov r8, QWORD PTR [rdi+232]
	sbb r8, QWORD PTR [rdi+168]
	mov QWORD PTR [rdi+2728], r8
	mov r8, QWORD PTR [rdi+240]
	sbb r8, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+2736], r8
	mov r8, QWORD PTR [rdi+248]
	sbb r8, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+2744], r8
	mov rax, r9
	sbb rax, 0
	sbb rax, rax
	xor rax, -1
	mov rdx, QWORD PTR [rdi+2688]
	mov r8, QWORD PTR [rdi+192]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2688], rdx
	mov rdx, QWORD PTR [rdi+2696]
	mov r8, QWORD PTR [rdi+200]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2696], rdx
	mov rdx, QWORD PTR [rdi+2704]
	mov r8, QWORD PTR [rdi+208]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2704], rdx
	mov rdx, QWORD PTR [rdi+2712]
	mov r8, QWORD PTR [rdi+216]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2712], rdx
	mov rdx, QWORD PTR [rdi+2720]
	mov r8, QWORD PTR [rdi+224]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2720], rdx
	mov rdx, QWORD PTR [rdi+2728]
	mov r8, QWORD PTR [rdi+232]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2728], rdx
	mov rdx, QWORD PTR [rdi+2736]
	mov r8, QWORD PTR [rdi+240]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2736], rdx
	mov rdx, QWORD PTR [rdi+2744]
	mov r8, QWORD PTR [rdi+248]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2744], rdx
	mov r12, rsi
	mov esi, 2752
	mov edx, 1920
	mov ecx, 2688
	call {vg_brainpoolp512r1_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2816
	mov edx, 2752
	mov ecx, 320
	call {vg_brainpoolp512r1_mul_mod_n}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+2816]
	or rdx, QWORD PTR [rdi+2824]
	or rdx, QWORD PTR [rdi+2832]
	or rdx, QWORD PTR [rdi+2840]
	or rdx, QWORD PTR [rdi+2848]
	or rdx, QWORD PTR [rdi+2856]
	or rdx, QWORD PTR [rdi+2864]
	or rdx, QWORD PTR [rdi+2872]
	mov ecx, 0
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rcx, QWORD PTR [rdi+2880]
	mov rax, QWORD PTR [rdi+2368]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [rdi+2376]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+48], rax
	mov rax, QWORD PTR [rdi+2384]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+2392]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+2400]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+2408]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+2416]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+2424]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+2816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+120], rax
	mov rax, QWORD PTR [rdi+2824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+112], rax
	mov rax, QWORD PTR [rdi+2832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+104], rax
	mov rax, QWORD PTR [rdi+2840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+96], rax
	mov rax, QWORD PTR [rdi+2848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+88], rax
	mov rax, QWORD PTR [rdi+2856]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+80], rax
	mov rax, QWORD PTR [rdi+2864]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+72], rax
	mov rax, QWORD PTR [rdi+2872]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+64], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.p2align 6
