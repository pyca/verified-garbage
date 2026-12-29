// The functions of `src/internal/vg_ed25519_decode_powers_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_decode_powers_adx:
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
	mov r15d, 96
	mov ebx, 224
	call {vg_gf25519_sqr_at_adx}
	mov ecx, 192
	movabs rdx, 281474976710880
	call {vg_gf25519_sub_lazy_at}
	mov r15d, 576
	movabs rbx, 2306124484190404704
	call {vg_gf25519_mul_at_adx}
	mov r15d, 288
	movabs rbx, 2306124484190404704
	call {vg_gf25519_mul_at_adx}
	mov ecx, 192
	movabs rdx, 2306124484190404896
	call {vg_gf25519_add_lazy_at}
	mov r15d, 288
	mov ebx, 320
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 320
	movabs rbx, 6917810502617792800
	call {vg_gf25519_mul_at_adx}
	mov r15d, 352
	mov ebx, 384
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 384
	movabs rbx, -9223090561878064864
	call {vg_gf25519_mul_at_adx}
	mov r15d, 256
	movabs rbx, -6917529027641081472
	call {vg_gf25519_mul_at_adx}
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
	mov r15d, 96
	mov ebx, 224
	call {vg_gf25519_sqr_at_adx}
	mov ecx, 192
	movabs rdx, 281474976710880
	call {vg_gf25519_sub_lazy_at}
	mov r15d, 576
	movabs rbx, 2306124484190404704
	call {vg_gf25519_mul_at_adx}
	mov r15d, 288
	movabs rbx, 2306124484190404704
	call {vg_gf25519_mul_at_adx}
	mov ecx, 192
	movabs rdx, 2306124484190404896
	call {vg_gf25519_add_lazy_at}
	mov r15d, 288
	mov ebx, 320
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 320
	movabs rbx, 6917810502617792800
	call {vg_gf25519_mul_at_adx}
	mov r15d, 352
	mov ebx, 384
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 384
	movabs rbx, -9223090561878064864
	call {vg_gf25519_mul_at_adx}
	mov r15d, 256
	movabs rbx, -9223372036854775424
	call {vg_gf25519_mul_at_adx}
	mov r15d, 128
	mov ebx, 512
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 160
	mov ebx, 640
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 512
	mov ebx, 544
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 640
	mov ebx, 672
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 544
	mov ebx, 544
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 672
	mov ebx, 672
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 128
	movabs rbx, 2306405959167115808
	call {vg_gf25519_mul_at_adx}
	mov r15d, 160
	movabs rbx, -6916966077687659872
	call {vg_gf25519_mul_at_adx}
	mov r15d, 512
	movabs rbx, 562949953421856
	call {vg_gf25519_mul_at_adx}
	mov r15d, 640
	movabs rbx, -9222809086901353824
	call {vg_gf25519_mul_at_adx}
	mov r15d, 512
	mov ebx, 576
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 640
	mov ebx, 704
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 544
	movabs rbx, 2306405959167115840
	call {vg_gf25519_mul_at_adx}
	mov r15d, 672
	movabs rbx, -6916966077687659840
	call {vg_gf25519_mul_at_adx}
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
	mov rdx, QWORD PTR [rdi+544]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+552]
	mulx r11, rax, QWORD PTR [rdi+560]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+568]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+552]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+560]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+568]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+560]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+568]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+544]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+552]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+560]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+568]
	mulx r15, rax, rdx
	adcx r14, r14
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov edx, 38
	xor esi, esi
	mulx rcx, rax, r12
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, r13
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, r14
	adox r10, rax
	adcx r11, rcx
	mulx r12, rax, r15
	adox r11, rax
	adcx r12, rsi
	adox r12, rsi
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
	mov rdx, QWORD PTR [rdi+672]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+680]
	mulx r11, rax, QWORD PTR [rdi+688]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+696]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+680]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+688]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+696]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+688]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+696]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+672]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+680]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+688]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+696]
	mulx r15, rax, rdx
	adcx r14, r14
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov edx, 38
	xor esi, esi
	mulx rcx, rax, r12
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, r13
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, r14
	adox r10, rax
	adcx r11, rcx
	mulx r12, rax, r15
	adox r11, rax
	adcx r12, rsi
	adox r12, rsi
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
	mov rdx, QWORD PTR [rdi+576]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+544]
	mulx r10, rax, QWORD PTR [rdi+552]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+560]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+568]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+584]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+544]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+552]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+560]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+568]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+592]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+544]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+552]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+560]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+568]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+600]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+544]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+552]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+560]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+568]
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov edx, 38
	xor esi, esi
	mulx rcx, rax, r12
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, r13
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, r14
	adox r10, rax
	adcx r11, rcx
	mulx r12, rax, r15
	adox r11, rax
	adcx r12, rsi
	adox r12, rsi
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
	mov rdx, QWORD PTR [rdi+704]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+672]
	mulx r10, rax, QWORD PTR [rdi+680]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+688]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+696]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+712]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+672]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+680]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+688]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+696]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+720]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+672]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+680]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+688]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+696]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+728]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+672]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+680]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+688]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+696]
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov edx, 38
	xor esi, esi
	mulx rcx, rax, r12
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, r13
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, r14
	adox r10, rax
	adcx r11, rcx
	mulx r12, rax, r15
	adox r11, rax
	adcx r12, rsi
	adox r12, rsi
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
	mov r15d, 544
	mov ebx, 544
	call {vg_gf25519_sqr_at_adx}
	mov r15d, 672
	mov ebx, 672
	call {vg_gf25519_sqr_at_adx}
	mov ebx, 1
26:
	mov rdx, QWORD PTR [rdi+544]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+552]
	mulx r11, rax, QWORD PTR [rdi+560]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+568]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+552]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+560]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+568]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+560]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+568]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+544]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+552]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+560]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+568]
	mulx r15, rax, rdx
	adcx r14, r14
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov edx, 38
	xor esi, esi
	mulx rcx, rax, r12
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, r13
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, r14
	adox r10, rax
	adcx r11, rcx
	mulx r12, rax, r15
	adox r11, rax
	adcx r12, rsi
	adox r12, rsi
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
	mov rdx, QWORD PTR [rdi+672]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+680]
	mulx r11, rax, QWORD PTR [rdi+688]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+696]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+680]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+688]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+696]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+688]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+696]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+672]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+680]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+688]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+696]
	mulx r15, rax, rdx
	adcx r14, r14
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov edx, 38
	xor esi, esi
	mulx rcx, rax, r12
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, r13
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, r14
	adox r10, rax
	adcx r11, rcx
	mulx r12, rax, r15
	adox r11, rax
	adcx r12, rsi
	adox r12, rsi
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
	mov r15d, 544
	movabs rbx, 2306405959167115392
	call {vg_gf25519_mul_at_adx}
	mov r15d, 672
	movabs rbx, -6916966077687660384
	call {vg_gf25519_mul_at_adx}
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
