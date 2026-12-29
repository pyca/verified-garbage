// The functions of `src/internal/vg_ed25519_decode_powers.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_decode_powers:
	mov rdx, QWORD PTR [rdi+7944]
	mov r8, QWORD PTR [rdx]
	mov r9, QWORD PTR [rdx+8]
	mov r10, QWORD PTR [rdx+16]
	mov r11, QWORD PTR [rdx+24]
	movabs rax, 9223372036854775807
	and r11, rax
	mov QWORD PTR [rdi+96], r8
	mov QWORD PTR [rdi+104], r9
	mov QWORD PTR [rdi+112], r10
	mov QWORD PTR [rdi+120], r11
	movabs r8, 8496970652267935907
	movabs r9, 31536524315187371
	movabs r10, -8302596497594521448
	movabs r11, 5909686906226998899
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov r8, 1
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	movabs rbx, -2305843009213693856
	call {vg_gf25519_sqr_at}
	mov ecx, 192
	movabs rdx, 281474976710880
	call {vg_gf25519_sub_lazy_at}
	mov esi, 96
	movabs rbx, 2306124484190405184
	call {vg_gf25519_mul_at}
	mov esi, 96
	movabs rbx, 2306124484190404896
	call {vg_gf25519_mul_at}
	mov ecx, 192
	movabs rdx, 2306124484190404896
	call {vg_gf25519_add_lazy_at}
	movabs rbx, 4611967493404098848
	call {vg_gf25519_sqr_at}
	mov esi, 288
	movabs rbx, 6917810502617792832
	call {vg_gf25519_mul_at}
	movabs rbx, -9223090561878064800
	call {vg_gf25519_sqr_at}
	mov esi, 288
	movabs rbx, -9223090561878064768
	call {vg_gf25519_mul_at}
	mov esi, 384
	movabs rbx, -6917529027641081600
	call {vg_gf25519_mul_at}
	mov rdx, QWORD PTR [rdi+7936]
	mov r8, QWORD PTR [rdx]
	mov r9, QWORD PTR [rdx+8]
	mov r10, QWORD PTR [rdx+16]
	mov r11, QWORD PTR [rdx+24]
	movabs rax, 9223372036854775807
	and r11, rax
	mov QWORD PTR [rdi+96], r8
	mov QWORD PTR [rdi+104], r9
	mov QWORD PTR [rdi+112], r10
	mov QWORD PTR [rdi+120], r11
	movabs r8, 8496970652267935907
	movabs r9, 31536524315187371
	movabs r10, -8302596497594521448
	movabs r11, 5909686906226998899
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov r8, 1
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	movabs rbx, -2305843009213693856
	call {vg_gf25519_sqr_at}
	mov ecx, 192
	movabs rdx, 281474976710880
	call {vg_gf25519_sub_lazy_at}
	mov esi, 96
	movabs rbx, 2306124484190405184
	call {vg_gf25519_mul_at}
	mov esi, 96
	movabs rbx, 2306124484190404896
	call {vg_gf25519_mul_at}
	mov ecx, 192
	movabs rdx, 2306124484190404896
	call {vg_gf25519_add_lazy_at}
	movabs rbx, 4611967493404098848
	call {vg_gf25519_sqr_at}
	mov esi, 288
	movabs rbx, 6917810502617792832
	call {vg_gf25519_mul_at}
	movabs rbx, -9223090561878064800
	call {vg_gf25519_sqr_at}
	mov esi, 288
	movabs rbx, -9223090561878064768
	call {vg_gf25519_mul_at}
	mov esi, 384
	movabs rbx, -9223372036854775552
	call {vg_gf25519_mul_at}
	movabs rbx, 562949953421440
	call {vg_gf25519_sqr_at}
	movabs rbx, -9222809086901354336
	call {vg_gf25519_sqr_at}
	movabs rbx, 2306405959167115776
	call {vg_gf25519_sqr_at}
	movabs rbx, -6916966077687659904
	call {vg_gf25519_sqr_at}
	movabs rbx, 2306405959167115808
	call {vg_gf25519_sqr_at}
	movabs rbx, -6916966077687659872
	call {vg_gf25519_sqr_at}
	mov esi, 544
	movabs rbx, 2306405959167115392
	call {vg_gf25519_mul_at}
	mov esi, 672
	movabs rbx, -6916966077687660384
	call {vg_gf25519_mul_at}
	mov esi, 544
	movabs rbx, 562949953421824
	call {vg_gf25519_mul_at}
	mov esi, 672
	movabs rbx, -9222809086901353856
	call {vg_gf25519_mul_at}
	movabs rbx, 4612248968380809728
	call {vg_gf25519_sqr_at}
	movabs rbx, -4611123068473965952
	call {vg_gf25519_sqr_at}
	mov esi, 576
	movabs rbx, 2306405959167115808
	call {vg_gf25519_mul_at}
	mov esi, 704
	movabs rbx, -6916966077687659872
	call {vg_gf25519_mul_at}
	movabs rbx, 3210084860757546245
20:
	test rbx, 128
	jne 21f
	mov r8, QWORD PTR [rdi+544]
	mov r9, QWORD PTR [rdi+552]
	mov r10, QWORD PTR [rdi+560]
	mov r11, QWORD PTR [rdi+568]
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov r8, QWORD PTR [rdi+672]
	mov r9, QWORD PTR [rdi+680]
	mov r10, QWORD PTR [rdi+688]
	mov r11, QWORD PTR [rdi+696]
	mov QWORD PTR [rdi+704], r8
	mov QWORD PTR [rdi+712], r9
	mov QWORD PTR [rdi+720], r10
	mov QWORD PTR [rdi+728], r11
	jmp 22f
21:
	mov r8, QWORD PTR [rdi+608]
	mov r9, QWORD PTR [rdi+616]
	mov r10, QWORD PTR [rdi+624]
	mov r11, QWORD PTR [rdi+632]
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+704], r8
	mov QWORD PTR [rdi+712], r9
	mov QWORD PTR [rdi+720], r10
	mov QWORD PTR [rdi+728], r11
22:
23:
	mov rcx, QWORD PTR [rdi+552]
	mov rsi, QWORD PTR [rdi+560]
	mov r15, QWORD PTR [rdi+568]
	mov rax, QWORD PTR [rdi+544]
	mul rcx
	mov r9, rax
	mov r10, rdx
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+544]
	mul rsi
	add r10, rax
	adc r11, rdx
	mov rax, QWORD PTR [rdi+544]
	mul r15
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov rax, QWORD PTR [rdi+552]
	mul rsi
	add r11, rax
	adc r12, rdx
	adc r13, 0
	xor r14d, r14d
	mov rax, QWORD PTR [rdi+552]
	mul r15
	add r12, rax
	adc r13, rdx
	adc r14, 0
	mov rax, QWORD PTR [rdi+560]
	mul r15
	add r13, rax
	adc r14, rdx
	xor r15d, r15d
	add r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, QWORD PTR [rdi+544]
	mul rax
	mov r8, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+552]
	mul rax
	add r9, rsi
	adc r10, rax
	adc r11, rdx
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+560]
	mul rax
	add rcx, rcx
	adc r12, rax
	adc r13, rdx
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+568]
	mul rax
	add rcx, rcx
	adc r14, rax
	adc r15, rdx
	mov ecx, 38
	mov rax, r12
	mul rcx
	add r8, rax
	adc r9, rdx
	sbb rsi, rsi
	mov rax, r13
	mul rcx
	sub rdx, rsi
	add r9, rax
	adc r10, rdx
	sbb rsi, rsi
	mov rax, r14
	mul rcx
	sub rdx, rsi
	add r10, rax
	adc r11, rdx
	sbb rsi, rsi
	mov rax, r15
	mul rcx
	sub rdx, rsi
	add r11, rax
	adc rdx, 0
	mov r12, rdx
	shl r11, 1
	adc r12, r12
	shr r11, 1
	imul rax, r12, 19
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	mov QWORD PTR [rdi+544], r8
	mov QWORD PTR [rdi+552], r9
	mov QWORD PTR [rdi+560], r10
	mov QWORD PTR [rdi+568], r11
	mov rcx, QWORD PTR [rdi+680]
	mov rsi, QWORD PTR [rdi+688]
	mov r15, QWORD PTR [rdi+696]
	mov rax, QWORD PTR [rdi+672]
	mul rcx
	mov r9, rax
	mov r10, rdx
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+672]
	mul rsi
	add r10, rax
	adc r11, rdx
	mov rax, QWORD PTR [rdi+672]
	mul r15
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov rax, QWORD PTR [rdi+680]
	mul rsi
	add r11, rax
	adc r12, rdx
	adc r13, 0
	xor r14d, r14d
	mov rax, QWORD PTR [rdi+680]
	mul r15
	add r12, rax
	adc r13, rdx
	adc r14, 0
	mov rax, QWORD PTR [rdi+688]
	mul r15
	add r13, rax
	adc r14, rdx
	xor r15d, r15d
	add r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, QWORD PTR [rdi+672]
	mul rax
	mov r8, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+680]
	mul rax
	add r9, rsi
	adc r10, rax
	adc r11, rdx
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+688]
	mul rax
	add rcx, rcx
	adc r12, rax
	adc r13, rdx
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+696]
	mul rax
	add rcx, rcx
	adc r14, rax
	adc r15, rdx
	mov ecx, 38
	mov rax, r12
	mul rcx
	add r8, rax
	adc r9, rdx
	sbb rsi, rsi
	mov rax, r13
	mul rcx
	sub rdx, rsi
	add r9, rax
	adc r10, rdx
	sbb rsi, rsi
	mov rax, r14
	mul rcx
	sub rdx, rsi
	add r10, rax
	adc r11, rdx
	sbb rsi, rsi
	mov rax, r15
	mul rcx
	sub rdx, rsi
	add r11, rax
	adc rdx, 0
	mov r12, rdx
	shl r11, 1
	adc r12, r12
	shr r11, 1
	imul rax, r12, 19
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	mov QWORD PTR [rdi+672], r8
	mov QWORD PTR [rdi+680], r9
	mov QWORD PTR [rdi+688], r10
	mov QWORD PTR [rdi+696], r11
	sub rbx, 1
	test rbx, 127
	jne 23b
	mov r14, QWORD PTR [rdi+576]
	mov r15, QWORD PTR [rdi+584]
	mov rcx, QWORD PTR [rdi+592]
	mov rsi, QWORD PTR [rdi+600]
	mov rax, QWORD PTR [rdi+544]
	mul r14
	mov r8, rax
	mov r9, rdx
	xor r10d, r10d
	xor r11d, r11d
	mov rax, QWORD PTR [rdi+544]
	mul r15
	add r9, rax
	adc r10, rdx
	mov rax, QWORD PTR [rdi+552]
	mul r14
	add r9, rax
	adc r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rax, QWORD PTR [rdi+544]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [rdi+552]
	mul r15
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [rdi+560]
	mul r14
	add r10, rax
	adc r11, rdx
	adc r12, 0
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+544]
	mul rsi
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov rax, QWORD PTR [rdi+552]
	mul rcx
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov rax, QWORD PTR [rdi+560]
	mul r15
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov rax, QWORD PTR [rdi+568]
	mul r14
	add r11, rax
	adc r12, rdx
	adc r13, 0
	xor r14d, r14d
	mov rax, QWORD PTR [rdi+552]
	mul rsi
	add r12, rax
	adc r13, rdx
	adc r14, 0
	mov rax, QWORD PTR [rdi+560]
	mul rcx
	add r12, rax
	adc r13, rdx
	adc r14, 0
	mov rax, QWORD PTR [rdi+568]
	mul r15
	add r12, rax
	adc r13, rdx
	adc r14, 0
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+560]
	mul rsi
	add r13, rax
	adc r14, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+568]
	mul rcx
	add r13, rax
	adc r14, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+568]
	mul rsi
	add r14, rax
	adc r15, rdx
	mov ecx, 38
	mov rax, r12
	mul rcx
	add r8, rax
	adc r9, rdx
	sbb rsi, rsi
	mov rax, r13
	mul rcx
	sub rdx, rsi
	add r9, rax
	adc r10, rdx
	sbb rsi, rsi
	mov rax, r14
	mul rcx
	sub rdx, rsi
	add r10, rax
	adc r11, rdx
	sbb rsi, rsi
	mov rax, r15
	mul rcx
	sub rdx, rsi
	add r11, rax
	adc rdx, 0
	mov r12, rdx
	shl r11, 1
	adc r12, r12
	shr r11, 1
	imul rax, r12, 19
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	mov QWORD PTR [rdi+544], r8
	mov QWORD PTR [rdi+552], r9
	mov QWORD PTR [rdi+560], r10
	mov QWORD PTR [rdi+568], r11
	mov r14, QWORD PTR [rdi+704]
	mov r15, QWORD PTR [rdi+712]
	mov rcx, QWORD PTR [rdi+720]
	mov rsi, QWORD PTR [rdi+728]
	mov rax, QWORD PTR [rdi+672]
	mul r14
	mov r8, rax
	mov r9, rdx
	xor r10d, r10d
	xor r11d, r11d
	mov rax, QWORD PTR [rdi+672]
	mul r15
	add r9, rax
	adc r10, rdx
	mov rax, QWORD PTR [rdi+680]
	mul r14
	add r9, rax
	adc r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rax, QWORD PTR [rdi+672]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [rdi+680]
	mul r15
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [rdi+688]
	mul r14
	add r10, rax
	adc r11, rdx
	adc r12, 0
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+672]
	mul rsi
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov rax, QWORD PTR [rdi+680]
	mul rcx
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov rax, QWORD PTR [rdi+688]
	mul r15
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov rax, QWORD PTR [rdi+696]
	mul r14
	add r11, rax
	adc r12, rdx
	adc r13, 0
	xor r14d, r14d
	mov rax, QWORD PTR [rdi+680]
	mul rsi
	add r12, rax
	adc r13, rdx
	adc r14, 0
	mov rax, QWORD PTR [rdi+688]
	mul rcx
	add r12, rax
	adc r13, rdx
	adc r14, 0
	mov rax, QWORD PTR [rdi+696]
	mul r15
	add r12, rax
	adc r13, rdx
	adc r14, 0
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+688]
	mul rsi
	add r13, rax
	adc r14, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+696]
	mul rcx
	add r13, rax
	adc r14, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+696]
	mul rsi
	add r14, rax
	adc r15, rdx
	mov ecx, 38
	mov rax, r12
	mul rcx
	add r8, rax
	adc r9, rdx
	sbb rsi, rsi
	mov rax, r13
	mul rcx
	sub rdx, rsi
	add r9, rax
	adc r10, rdx
	sbb rsi, rsi
	mov rax, r14
	mul rcx
	sub rdx, rsi
	add r10, rax
	adc r11, rdx
	sbb rsi, rsi
	mov rax, r15
	mul rcx
	sub rdx, rsi
	add r11, rax
	adc rdx, 0
	mov r12, rdx
	shl r11, 1
	adc r12, r12
	shr r11, 1
	imul rax, r12, 19
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	mov QWORD PTR [rdi+672], r8
	mov QWORD PTR [rdi+680], r9
	mov QWORD PTR [rdi+688], r10
	mov QWORD PTR [rdi+696], r11
	test rbx, 256
	jne 24f
	jmp 25f
24:
	mov r8, QWORD PTR [rdi+544]
	mov r9, QWORD PTR [rdi+552]
	mov r10, QWORD PTR [rdi+560]
	mov r11, QWORD PTR [rdi+568]
	mov QWORD PTR [rdi+608], r8
	mov QWORD PTR [rdi+616], r9
	mov QWORD PTR [rdi+624], r10
	mov QWORD PTR [rdi+632], r11
	mov r8, QWORD PTR [rdi+672]
	mov r9, QWORD PTR [rdi+680]
	mov r10, QWORD PTR [rdi+688]
	mov r11, QWORD PTR [rdi+696]
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
25:
	shr rbx, 9
	test rbx, rbx
	jne 20b
	movabs rbx, 2306405959167115808
	call {vg_gf25519_sqr_at}
	movabs rbx, -6916966077687659872
	call {vg_gf25519_sqr_at}
	mov ebx, 1
26:
	mov rcx, QWORD PTR [rdi+552]
	mov rsi, QWORD PTR [rdi+560]
	mov r15, QWORD PTR [rdi+568]
	mov rax, QWORD PTR [rdi+544]
	mul rcx
	mov r9, rax
	mov r10, rdx
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+544]
	mul rsi
	add r10, rax
	adc r11, rdx
	mov rax, QWORD PTR [rdi+544]
	mul r15
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov rax, QWORD PTR [rdi+552]
	mul rsi
	add r11, rax
	adc r12, rdx
	adc r13, 0
	xor r14d, r14d
	mov rax, QWORD PTR [rdi+552]
	mul r15
	add r12, rax
	adc r13, rdx
	adc r14, 0
	mov rax, QWORD PTR [rdi+560]
	mul r15
	add r13, rax
	adc r14, rdx
	xor r15d, r15d
	add r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, QWORD PTR [rdi+544]
	mul rax
	mov r8, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+552]
	mul rax
	add r9, rsi
	adc r10, rax
	adc r11, rdx
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+560]
	mul rax
	add rcx, rcx
	adc r12, rax
	adc r13, rdx
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+568]
	mul rax
	add rcx, rcx
	adc r14, rax
	adc r15, rdx
	mov ecx, 38
	mov rax, r12
	mul rcx
	add r8, rax
	adc r9, rdx
	sbb rsi, rsi
	mov rax, r13
	mul rcx
	sub rdx, rsi
	add r9, rax
	adc r10, rdx
	sbb rsi, rsi
	mov rax, r14
	mul rcx
	sub rdx, rsi
	add r10, rax
	adc r11, rdx
	sbb rsi, rsi
	mov rax, r15
	mul rcx
	sub rdx, rsi
	add r11, rax
	adc rdx, 0
	mov r12, rdx
	shl r11, 1
	adc r12, r12
	shr r11, 1
	imul rax, r12, 19
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	mov QWORD PTR [rdi+544], r8
	mov QWORD PTR [rdi+552], r9
	mov QWORD PTR [rdi+560], r10
	mov QWORD PTR [rdi+568], r11
	mov rcx, QWORD PTR [rdi+680]
	mov rsi, QWORD PTR [rdi+688]
	mov r15, QWORD PTR [rdi+696]
	mov rax, QWORD PTR [rdi+672]
	mul rcx
	mov r9, rax
	mov r10, rdx
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+672]
	mul rsi
	add r10, rax
	adc r11, rdx
	mov rax, QWORD PTR [rdi+672]
	mul r15
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov rax, QWORD PTR [rdi+680]
	mul rsi
	add r11, rax
	adc r12, rdx
	adc r13, 0
	xor r14d, r14d
	mov rax, QWORD PTR [rdi+680]
	mul r15
	add r12, rax
	adc r13, rdx
	adc r14, 0
	mov rax, QWORD PTR [rdi+688]
	mul r15
	add r13, rax
	adc r14, rdx
	xor r15d, r15d
	add r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, QWORD PTR [rdi+672]
	mul rax
	mov r8, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+680]
	mul rax
	add r9, rsi
	adc r10, rax
	adc r11, rdx
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+688]
	mul rax
	add rcx, rcx
	adc r12, rax
	adc r13, rdx
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+696]
	mul rax
	add rcx, rcx
	adc r14, rax
	adc r15, rdx
	mov ecx, 38
	mov rax, r12
	mul rcx
	add r8, rax
	adc r9, rdx
	sbb rsi, rsi
	mov rax, r13
	mul rcx
	sub rdx, rsi
	add r9, rax
	adc r10, rdx
	sbb rsi, rsi
	mov rax, r14
	mul rcx
	sub rdx, rsi
	add r10, rax
	adc r11, rdx
	sbb rsi, rsi
	mov rax, r15
	mul rcx
	sub rdx, rsi
	add r11, rax
	adc rdx, 0
	mov r12, rdx
	shl r11, 1
	adc r12, r12
	shr r11, 1
	imul rax, r12, 19
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	mov QWORD PTR [rdi+672], r8
	mov QWORD PTR [rdi+680], r9
	mov QWORD PTR [rdi+688], r10
	mov QWORD PTR [rdi+696], r11
	sub rbx, 1
	jne 26b
	mov esi, 128
	movabs rbx, 2306405959167115808
	call {vg_gf25519_mul_at}
	mov esi, 160
	movabs rbx, -6916966077687659872
	call {vg_gf25519_mul_at}
	mov rax, rdi
	mov r8, QWORD PTR [rdi+672]
	mov r9, QWORD PTR [rdi+680]
	mov r10, QWORD PTR [rdi+688]
	mov r11, QWORD PTR [rdi+696]
	mov QWORD PTR [rax+7680], r8
	mov QWORD PTR [rax+7688], r9
	mov QWORD PTR [rax+7696], r10
	mov QWORD PTR [rax+7704], r11
	ret
	.p2align 6
