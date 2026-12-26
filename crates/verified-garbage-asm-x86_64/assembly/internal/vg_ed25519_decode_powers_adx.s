// The functions of `src/internal/vg_ed25519_decode_powers_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_decode_powers_adx:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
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
	mov rdx, QWORD PTR [rdi+96]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+104]
	mulx r11, rax, QWORD PTR [rdi+112]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+120]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+104]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+112]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+120]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+112]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+120]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+96]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+104]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+112]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+224], r8
	mov QWORD PTR [rdi+232], r9
	mov QWORD PTR [rdi+240], r10
	mov QWORD PTR [rdi+248], r11
	mov r8, QWORD PTR [rdi+224]
	sub r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+232]
	sbb r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+240]
	sbb r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+248]
	sbb r11, QWORD PTR [rdi+216]
	sbb rax, rax
	and rax, 38
	sub r8, rax
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov rdx, QWORD PTR [rdi+96]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+576]
	mulx r10, rax, QWORD PTR [rdi+584]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+592]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+600]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+104]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+576]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+584]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+592]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+600]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+112]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+576]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+584]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+592]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+600]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+120]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+576]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+584]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+592]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+600]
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
	mov QWORD PTR [rdi+288], r8
	mov QWORD PTR [rdi+296], r9
	mov QWORD PTR [rdi+304], r10
	mov QWORD PTR [rdi+312], r11
	mov rdx, QWORD PTR [rdi+96]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+288]
	mulx r10, rax, QWORD PTR [rdi+296]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+304]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+312]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+104]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+288]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+296]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+304]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+312]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+112]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+288]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+296]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+304]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+312]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+120]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+288]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+296]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+304]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+312]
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
	mov QWORD PTR [rdi+288], r8
	mov QWORD PTR [rdi+296], r9
	mov QWORD PTR [rdi+304], r10
	mov QWORD PTR [rdi+312], r11
	mov r8, QWORD PTR [rdi+288]
	add r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+296]
	adc r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+304]
	adc r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+312]
	adc r11, QWORD PTR [rdi+216]
	sbb rax, rax
	and rax, 38
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	mov QWORD PTR [rdi+288], r8
	mov QWORD PTR [rdi+296], r9
	mov QWORD PTR [rdi+304], r10
	mov QWORD PTR [rdi+312], r11
	mov rdx, QWORD PTR [rdi+288]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+296]
	mulx r11, rax, QWORD PTR [rdi+304]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+312]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+296]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+304]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+312]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+304]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+312]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+288]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+296]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+304]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+312]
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
	mov QWORD PTR [rdi+320], r8
	mov QWORD PTR [rdi+328], r9
	mov QWORD PTR [rdi+336], r10
	mov QWORD PTR [rdi+344], r11
	mov rdx, QWORD PTR [rdi+288]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+320]
	mulx r10, rax, QWORD PTR [rdi+328]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+336]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+344]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+296]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+320]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+328]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+336]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+344]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+304]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+320]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+328]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+336]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+344]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+312]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+320]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+328]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+336]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+344]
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
	mov QWORD PTR [rdi+352], r8
	mov QWORD PTR [rdi+360], r9
	mov QWORD PTR [rdi+368], r10
	mov QWORD PTR [rdi+376], r11
	mov rdx, QWORD PTR [rdi+352]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+360]
	mulx r11, rax, QWORD PTR [rdi+368]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+376]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+360]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+368]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+376]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+368]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+376]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+352]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+360]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+368]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+376]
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
	mov QWORD PTR [rdi+384], r8
	mov QWORD PTR [rdi+392], r9
	mov QWORD PTR [rdi+400], r10
	mov QWORD PTR [rdi+408], r11
	mov rdx, QWORD PTR [rdi+288]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+384]
	mulx r10, rax, QWORD PTR [rdi+392]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+400]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+408]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+296]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+384]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+392]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+400]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+408]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+304]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+384]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+392]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+400]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+408]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+312]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+384]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+392]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+400]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+408]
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
	mov QWORD PTR [rdi+384], r8
	mov QWORD PTR [rdi+392], r9
	mov QWORD PTR [rdi+400], r10
	mov QWORD PTR [rdi+408], r11
	mov rdx, QWORD PTR [rdi+384]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+256]
	mulx r10, rax, QWORD PTR [rdi+264]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+272]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+280]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+392]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+256]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+264]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+272]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+280]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+400]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+256]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+264]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+272]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+280]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+408]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+256]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+264]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+272]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+280]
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
	mov rdx, QWORD PTR [rdi+96]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+104]
	mulx r11, rax, QWORD PTR [rdi+112]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+120]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+104]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+112]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+120]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+112]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+120]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+96]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+104]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+112]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+224], r8
	mov QWORD PTR [rdi+232], r9
	mov QWORD PTR [rdi+240], r10
	mov QWORD PTR [rdi+248], r11
	mov r8, QWORD PTR [rdi+224]
	sub r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+232]
	sbb r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+240]
	sbb r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+248]
	sbb r11, QWORD PTR [rdi+216]
	sbb rax, rax
	and rax, 38
	sub r8, rax
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov rdx, QWORD PTR [rdi+96]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+576]
	mulx r10, rax, QWORD PTR [rdi+584]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+592]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+600]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+104]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+576]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+584]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+592]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+600]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+112]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+576]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+584]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+592]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+600]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+120]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+576]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+584]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+592]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+600]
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
	mov QWORD PTR [rdi+288], r8
	mov QWORD PTR [rdi+296], r9
	mov QWORD PTR [rdi+304], r10
	mov QWORD PTR [rdi+312], r11
	mov rdx, QWORD PTR [rdi+96]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+288]
	mulx r10, rax, QWORD PTR [rdi+296]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+304]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+312]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+104]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+288]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+296]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+304]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+312]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+112]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+288]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+296]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+304]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+312]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+120]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+288]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+296]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+304]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+312]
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
	mov QWORD PTR [rdi+288], r8
	mov QWORD PTR [rdi+296], r9
	mov QWORD PTR [rdi+304], r10
	mov QWORD PTR [rdi+312], r11
	mov r8, QWORD PTR [rdi+288]
	add r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+296]
	adc r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+304]
	adc r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+312]
	adc r11, QWORD PTR [rdi+216]
	sbb rax, rax
	and rax, 38
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	mov QWORD PTR [rdi+288], r8
	mov QWORD PTR [rdi+296], r9
	mov QWORD PTR [rdi+304], r10
	mov QWORD PTR [rdi+312], r11
	mov rdx, QWORD PTR [rdi+288]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+296]
	mulx r11, rax, QWORD PTR [rdi+304]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+312]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+296]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+304]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+312]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+304]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+312]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+288]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+296]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+304]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+312]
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
	mov QWORD PTR [rdi+320], r8
	mov QWORD PTR [rdi+328], r9
	mov QWORD PTR [rdi+336], r10
	mov QWORD PTR [rdi+344], r11
	mov rdx, QWORD PTR [rdi+288]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+320]
	mulx r10, rax, QWORD PTR [rdi+328]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+336]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+344]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+296]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+320]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+328]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+336]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+344]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+304]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+320]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+328]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+336]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+344]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+312]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+320]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+328]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+336]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+344]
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
	mov QWORD PTR [rdi+352], r8
	mov QWORD PTR [rdi+360], r9
	mov QWORD PTR [rdi+368], r10
	mov QWORD PTR [rdi+376], r11
	mov rdx, QWORD PTR [rdi+352]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+360]
	mulx r11, rax, QWORD PTR [rdi+368]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+376]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+360]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+368]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+376]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+368]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+376]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+352]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+360]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+368]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+376]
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
	mov QWORD PTR [rdi+384], r8
	mov QWORD PTR [rdi+392], r9
	mov QWORD PTR [rdi+400], r10
	mov QWORD PTR [rdi+408], r11
	mov rdx, QWORD PTR [rdi+288]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+384]
	mulx r10, rax, QWORD PTR [rdi+392]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+400]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+408]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+296]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+384]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+392]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+400]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+408]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+304]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+384]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+392]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+400]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+408]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+312]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+384]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+392]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+400]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+408]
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
	mov QWORD PTR [rdi+384], r8
	mov QWORD PTR [rdi+392], r9
	mov QWORD PTR [rdi+400], r10
	mov QWORD PTR [rdi+408], r11
	mov rdx, QWORD PTR [rdi+384]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+256]
	mulx r10, rax, QWORD PTR [rdi+264]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+272]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+280]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+392]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+256]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+264]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+272]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+280]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+400]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+256]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+264]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+272]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+280]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+408]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+256]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+264]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+272]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+280]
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
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov rdx, QWORD PTR [rdi+128]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+136]
	mulx r11, rax, QWORD PTR [rdi+144]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+152]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+136]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+152]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+144]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+152]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+128]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+136]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+144]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+152]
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
	mov QWORD PTR [rdi+512], r8
	mov QWORD PTR [rdi+520], r9
	mov QWORD PTR [rdi+528], r10
	mov QWORD PTR [rdi+536], r11
	mov rdx, QWORD PTR [rdi+160]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+168]
	mulx r11, rax, QWORD PTR [rdi+176]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+184]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+168]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+184]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+176]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+184]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+160]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+168]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+176]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+184]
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
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	mov rdx, QWORD PTR [rdi+512]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+520]
	mulx r11, rax, QWORD PTR [rdi+528]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+536]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+520]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+528]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+536]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+528]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+536]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+512]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+520]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+528]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+536]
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
	mov rdx, QWORD PTR [rdi+640]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+648]
	mulx r11, rax, QWORD PTR [rdi+656]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+664]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+648]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+656]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+664]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+656]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+664]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+640]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+648]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+656]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+664]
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
	mov rdx, QWORD PTR [rdi+544]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+128]
	mulx r10, rax, QWORD PTR [rdi+136]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+144]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+152]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+552]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+128]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+136]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+152]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+560]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+128]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+136]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+152]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+568]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+128]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+136]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+144]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+152]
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
	mulx r9, r8, QWORD PTR [rdi+160]
	mulx r10, rax, QWORD PTR [rdi+168]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+176]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+184]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+680]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+160]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+168]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+184]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+688]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+160]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+168]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+184]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+696]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+160]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+168]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+176]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+184]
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
	mov rdx, QWORD PTR [rdi+544]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+512]
	mulx r10, rax, QWORD PTR [rdi+520]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+528]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+536]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+552]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+512]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+520]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+528]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+536]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+560]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+512]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+520]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+528]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+536]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+568]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+512]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+520]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+528]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+536]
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
	mov QWORD PTR [rdi+512], r8
	mov QWORD PTR [rdi+520], r9
	mov QWORD PTR [rdi+528], r10
	mov QWORD PTR [rdi+536], r11
	mov rdx, QWORD PTR [rdi+672]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+640]
	mulx r10, rax, QWORD PTR [rdi+648]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+656]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+664]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+680]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+640]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+648]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+656]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+664]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+688]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+640]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+648]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+656]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+664]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+696]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+640]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+648]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+656]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+664]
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
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	mov rdx, QWORD PTR [rdi+512]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+520]
	mulx r11, rax, QWORD PTR [rdi+528]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+536]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+520]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+528]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+536]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+528]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+536]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+512]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+520]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+528]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+536]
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
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov rdx, QWORD PTR [rdi+640]
	xor esi, esi
	mulx r10, r9, QWORD PTR [rdi+648]
	mulx r11, rax, QWORD PTR [rdi+656]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+664]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+648]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+656]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+664]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, QWORD PTR [rdi+656]
	xor esi, esi
	mulx r14, rax, QWORD PTR [rdi+664]
	adcx r13, rax
	adcx r14, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+640]
	mulx rax, r8, rdx
	adcx r9, r9
	adox r9, rax
	mov rdx, QWORD PTR [rdi+648]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rdi+656]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rdi+664]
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
	mov QWORD PTR [rdi+704], r8
	mov QWORD PTR [rdi+712], r9
	mov QWORD PTR [rdi+720], r10
	mov QWORD PTR [rdi+728], r11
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
	mov rdx, QWORD PTR [rdi+128]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+544]
	mulx r10, rax, QWORD PTR [rdi+552]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+560]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+568]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+136]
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
	mov rdx, QWORD PTR [rdi+144]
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
	mov rdx, QWORD PTR [rdi+152]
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
	mov rdx, QWORD PTR [rdi+160]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+672]
	mulx r10, rax, QWORD PTR [rdi+680]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+688]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+696]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, QWORD PTR [rdi+168]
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
	mov rdx, QWORD PTR [rdi+176]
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
	mov rdx, QWORD PTR [rdi+184]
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
	.cfi_endproc
	.p2align 6
