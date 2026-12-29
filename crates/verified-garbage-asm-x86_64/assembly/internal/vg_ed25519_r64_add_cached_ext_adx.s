// The functions of `src/internal/vg_ed25519_r64_add_cached_ext_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_r64_add_cached_ext_adx:
	movq xmm1, r12
	movq xmm2, r13
	movq xmm3, r14
	movq xmm4, r15
	call {vg_ed25519_r64_add_cached_core_adx}
	mov rdx, QWORD PTR [rdi+544]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+448]
	mulx r10, rax, QWORD PTR [rdi+456]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+464]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+472]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+552]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+448]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+456]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+464]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+472]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+560]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+448]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+456]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+464]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+472]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+568]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+448]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+456]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+464]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+472]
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
	mov QWORD PTR [rdi+160], r8
	mov QWORD PTR [rdi+168], r9
	mov QWORD PTR [rdi+176], r10
	mov QWORD PTR [rdi+184], r11
	movq r12, xmm1
	movq r13, xmm2
	movq r14, xmm3
	movq r15, xmm4
	ret
	.p2align 6
