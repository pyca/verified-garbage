// The functions of `src/ecdsa_p521.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p521_verify_ifma:
	lea rsp, [rsp-88]
	mov r9, rsp
	add r9, 8
	cmp rdx, 66
	jb 20f
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r9], r10b
	movzx r10d, BYTE PTR [rsi+1]
	mov BYTE PTR [r9+1], r10b
	movzx r10d, BYTE PTR [rsi+2]
	mov BYTE PTR [r9+2], r10b
	movzx r10d, BYTE PTR [rsi+3]
	mov BYTE PTR [r9+3], r10b
	movzx r10d, BYTE PTR [rsi+4]
	mov BYTE PTR [r9+4], r10b
	movzx r10d, BYTE PTR [rsi+5]
	mov BYTE PTR [r9+5], r10b
	movzx r10d, BYTE PTR [rsi+6]
	mov BYTE PTR [r9+6], r10b
	movzx r10d, BYTE PTR [rsi+7]
	mov BYTE PTR [r9+7], r10b
	movzx r10d, BYTE PTR [rsi+8]
	mov BYTE PTR [r9+8], r10b
	movzx r10d, BYTE PTR [rsi+9]
	mov BYTE PTR [r9+9], r10b
	movzx r10d, BYTE PTR [rsi+10]
	mov BYTE PTR [r9+10], r10b
	movzx r10d, BYTE PTR [rsi+11]
	mov BYTE PTR [r9+11], r10b
	movzx r10d, BYTE PTR [rsi+12]
	mov BYTE PTR [r9+12], r10b
	movzx r10d, BYTE PTR [rsi+13]
	mov BYTE PTR [r9+13], r10b
	movzx r10d, BYTE PTR [rsi+14]
	mov BYTE PTR [r9+14], r10b
	movzx r10d, BYTE PTR [rsi+15]
	mov BYTE PTR [r9+15], r10b
	movzx r10d, BYTE PTR [rsi+16]
	mov BYTE PTR [r9+16], r10b
	movzx r10d, BYTE PTR [rsi+17]
	mov BYTE PTR [r9+17], r10b
	movzx r10d, BYTE PTR [rsi+18]
	mov BYTE PTR [r9+18], r10b
	movzx r10d, BYTE PTR [rsi+19]
	mov BYTE PTR [r9+19], r10b
	movzx r10d, BYTE PTR [rsi+20]
	mov BYTE PTR [r9+20], r10b
	movzx r10d, BYTE PTR [rsi+21]
	mov BYTE PTR [r9+21], r10b
	movzx r10d, BYTE PTR [rsi+22]
	mov BYTE PTR [r9+22], r10b
	movzx r10d, BYTE PTR [rsi+23]
	mov BYTE PTR [r9+23], r10b
	movzx r10d, BYTE PTR [rsi+24]
	mov BYTE PTR [r9+24], r10b
	movzx r10d, BYTE PTR [rsi+25]
	mov BYTE PTR [r9+25], r10b
	movzx r10d, BYTE PTR [rsi+26]
	mov BYTE PTR [r9+26], r10b
	movzx r10d, BYTE PTR [rsi+27]
	mov BYTE PTR [r9+27], r10b
	movzx r10d, BYTE PTR [rsi+28]
	mov BYTE PTR [r9+28], r10b
	movzx r10d, BYTE PTR [rsi+29]
	mov BYTE PTR [r9+29], r10b
	movzx r10d, BYTE PTR [rsi+30]
	mov BYTE PTR [r9+30], r10b
	movzx r10d, BYTE PTR [rsi+31]
	mov BYTE PTR [r9+31], r10b
	movzx r10d, BYTE PTR [rsi+32]
	mov BYTE PTR [r9+32], r10b
	movzx r10d, BYTE PTR [rsi+33]
	mov BYTE PTR [r9+33], r10b
	movzx r10d, BYTE PTR [rsi+34]
	mov BYTE PTR [r9+34], r10b
	movzx r10d, BYTE PTR [rsi+35]
	mov BYTE PTR [r9+35], r10b
	movzx r10d, BYTE PTR [rsi+36]
	mov BYTE PTR [r9+36], r10b
	movzx r10d, BYTE PTR [rsi+37]
	mov BYTE PTR [r9+37], r10b
	movzx r10d, BYTE PTR [rsi+38]
	mov BYTE PTR [r9+38], r10b
	movzx r10d, BYTE PTR [rsi+39]
	mov BYTE PTR [r9+39], r10b
	movzx r10d, BYTE PTR [rsi+40]
	mov BYTE PTR [r9+40], r10b
	movzx r10d, BYTE PTR [rsi+41]
	mov BYTE PTR [r9+41], r10b
	movzx r10d, BYTE PTR [rsi+42]
	mov BYTE PTR [r9+42], r10b
	movzx r10d, BYTE PTR [rsi+43]
	mov BYTE PTR [r9+43], r10b
	movzx r10d, BYTE PTR [rsi+44]
	mov BYTE PTR [r9+44], r10b
	movzx r10d, BYTE PTR [rsi+45]
	mov BYTE PTR [r9+45], r10b
	movzx r10d, BYTE PTR [rsi+46]
	mov BYTE PTR [r9+46], r10b
	movzx r10d, BYTE PTR [rsi+47]
	mov BYTE PTR [r9+47], r10b
	movzx r10d, BYTE PTR [rsi+48]
	mov BYTE PTR [r9+48], r10b
	movzx r10d, BYTE PTR [rsi+49]
	mov BYTE PTR [r9+49], r10b
	movzx r10d, BYTE PTR [rsi+50]
	mov BYTE PTR [r9+50], r10b
	movzx r10d, BYTE PTR [rsi+51]
	mov BYTE PTR [r9+51], r10b
	movzx r10d, BYTE PTR [rsi+52]
	mov BYTE PTR [r9+52], r10b
	movzx r10d, BYTE PTR [rsi+53]
	mov BYTE PTR [r9+53], r10b
	movzx r10d, BYTE PTR [rsi+54]
	mov BYTE PTR [r9+54], r10b
	movzx r10d, BYTE PTR [rsi+55]
	mov BYTE PTR [r9+55], r10b
	movzx r10d, BYTE PTR [rsi+56]
	mov BYTE PTR [r9+56], r10b
	movzx r10d, BYTE PTR [rsi+57]
	mov BYTE PTR [r9+57], r10b
	movzx r10d, BYTE PTR [rsi+58]
	mov BYTE PTR [r9+58], r10b
	movzx r10d, BYTE PTR [rsi+59]
	mov BYTE PTR [r9+59], r10b
	movzx r10d, BYTE PTR [rsi+60]
	mov BYTE PTR [r9+60], r10b
	movzx r10d, BYTE PTR [rsi+61]
	mov BYTE PTR [r9+61], r10b
	movzx r10d, BYTE PTR [rsi+62]
	mov BYTE PTR [r9+62], r10b
	movzx r10d, BYTE PTR [rsi+63]
	mov BYTE PTR [r9+63], r10b
	movzx r10d, BYTE PTR [rsi+64]
	mov BYTE PTR [r9+64], r10b
	movzx r10d, BYTE PTR [rsi+65]
	mov BYTE PTR [r9+65], r10b
	jmp 21f
20:
	xor r10d, r10d
	mov BYTE PTR [r9], r10b
	mov BYTE PTR [r9+1], r10b
	mov BYTE PTR [r9+2], r10b
	mov BYTE PTR [r9+3], r10b
	mov BYTE PTR [r9+4], r10b
	mov BYTE PTR [r9+5], r10b
	mov BYTE PTR [r9+6], r10b
	mov BYTE PTR [r9+7], r10b
	mov BYTE PTR [r9+8], r10b
	mov BYTE PTR [r9+9], r10b
	mov BYTE PTR [r9+10], r10b
	mov BYTE PTR [r9+11], r10b
	mov BYTE PTR [r9+12], r10b
	mov BYTE PTR [r9+13], r10b
	mov BYTE PTR [r9+14], r10b
	mov BYTE PTR [r9+15], r10b
	mov BYTE PTR [r9+16], r10b
	mov BYTE PTR [r9+17], r10b
	mov BYTE PTR [r9+18], r10b
	mov BYTE PTR [r9+19], r10b
	mov BYTE PTR [r9+20], r10b
	mov BYTE PTR [r9+21], r10b
	mov BYTE PTR [r9+22], r10b
	mov BYTE PTR [r9+23], r10b
	mov BYTE PTR [r9+24], r10b
	mov BYTE PTR [r9+25], r10b
	mov BYTE PTR [r9+26], r10b
	mov BYTE PTR [r9+27], r10b
	mov BYTE PTR [r9+28], r10b
	mov BYTE PTR [r9+29], r10b
	mov BYTE PTR [r9+30], r10b
	mov BYTE PTR [r9+31], r10b
	mov BYTE PTR [r9+32], r10b
	mov BYTE PTR [r9+33], r10b
	mov BYTE PTR [r9+34], r10b
	mov BYTE PTR [r9+35], r10b
	mov BYTE PTR [r9+36], r10b
	mov BYTE PTR [r9+37], r10b
	mov BYTE PTR [r9+38], r10b
	mov BYTE PTR [r9+39], r10b
	mov BYTE PTR [r9+40], r10b
	mov BYTE PTR [r9+41], r10b
	mov BYTE PTR [r9+42], r10b
	mov BYTE PTR [r9+43], r10b
	mov BYTE PTR [r9+44], r10b
	mov BYTE PTR [r9+45], r10b
	mov BYTE PTR [r9+46], r10b
	mov BYTE PTR [r9+47], r10b
	mov BYTE PTR [r9+48], r10b
	mov BYTE PTR [r9+49], r10b
	mov BYTE PTR [r9+50], r10b
	mov BYTE PTR [r9+51], r10b
	mov BYTE PTR [r9+52], r10b
	mov BYTE PTR [r9+53], r10b
	mov BYTE PTR [r9+54], r10b
	mov BYTE PTR [r9+55], r10b
	mov BYTE PTR [r9+56], r10b
	mov BYTE PTR [r9+57], r10b
	mov BYTE PTR [r9+58], r10b
	mov BYTE PTR [r9+59], r10b
	mov BYTE PTR [r9+60], r10b
	mov BYTE PTR [r9+61], r10b
	mov BYTE PTR [r9+62], r10b
	mov BYTE PTR [r9+63], r10b
	mov BYTE PTR [r9+64], r10b
	mov BYTE PTR [r9+65], r10b
	mov BYTE PTR [r9+66], r10b
	mov BYTE PTR [r9+67], r10b
	mov BYTE PTR [r9+68], r10b
	mov BYTE PTR [r9+69], r10b
	mov BYTE PTR [r9+70], r10b
	mov BYTE PTR [r9+71], r10b
	mov r11, r9
	add r11, 66
	sub r11, rdx
	test rdx, rdx
	je 22f
23:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 23b
22:
	movzx r10d, BYTE PTR [r9]
	movzx r11d, BYTE PTR [r9+1]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9], r10b
	movzx r10d, BYTE PTR [r9+1]
	movzx r11d, BYTE PTR [r9+2]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+1], r10b
	movzx r10d, BYTE PTR [r9+2]
	movzx r11d, BYTE PTR [r9+3]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+2], r10b
	movzx r10d, BYTE PTR [r9+3]
	movzx r11d, BYTE PTR [r9+4]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+3], r10b
	movzx r10d, BYTE PTR [r9+4]
	movzx r11d, BYTE PTR [r9+5]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+4], r10b
	movzx r10d, BYTE PTR [r9+5]
	movzx r11d, BYTE PTR [r9+6]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+5], r10b
	movzx r10d, BYTE PTR [r9+6]
	movzx r11d, BYTE PTR [r9+7]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+6], r10b
	movzx r10d, BYTE PTR [r9+7]
	movzx r11d, BYTE PTR [r9+8]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+7], r10b
	movzx r10d, BYTE PTR [r9+8]
	movzx r11d, BYTE PTR [r9+9]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+8], r10b
	movzx r10d, BYTE PTR [r9+9]
	movzx r11d, BYTE PTR [r9+10]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+9], r10b
	movzx r10d, BYTE PTR [r9+10]
	movzx r11d, BYTE PTR [r9+11]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+10], r10b
	movzx r10d, BYTE PTR [r9+11]
	movzx r11d, BYTE PTR [r9+12]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+11], r10b
	movzx r10d, BYTE PTR [r9+12]
	movzx r11d, BYTE PTR [r9+13]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+12], r10b
	movzx r10d, BYTE PTR [r9+13]
	movzx r11d, BYTE PTR [r9+14]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+13], r10b
	movzx r10d, BYTE PTR [r9+14]
	movzx r11d, BYTE PTR [r9+15]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+14], r10b
	movzx r10d, BYTE PTR [r9+15]
	movzx r11d, BYTE PTR [r9+16]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+15], r10b
	movzx r10d, BYTE PTR [r9+16]
	movzx r11d, BYTE PTR [r9+17]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+16], r10b
	movzx r10d, BYTE PTR [r9+17]
	movzx r11d, BYTE PTR [r9+18]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+17], r10b
	movzx r10d, BYTE PTR [r9+18]
	movzx r11d, BYTE PTR [r9+19]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+18], r10b
	movzx r10d, BYTE PTR [r9+19]
	movzx r11d, BYTE PTR [r9+20]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+19], r10b
	movzx r10d, BYTE PTR [r9+20]
	movzx r11d, BYTE PTR [r9+21]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+20], r10b
	movzx r10d, BYTE PTR [r9+21]
	movzx r11d, BYTE PTR [r9+22]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+21], r10b
	movzx r10d, BYTE PTR [r9+22]
	movzx r11d, BYTE PTR [r9+23]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+22], r10b
	movzx r10d, BYTE PTR [r9+23]
	movzx r11d, BYTE PTR [r9+24]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+23], r10b
	movzx r10d, BYTE PTR [r9+24]
	movzx r11d, BYTE PTR [r9+25]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+24], r10b
	movzx r10d, BYTE PTR [r9+25]
	movzx r11d, BYTE PTR [r9+26]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+25], r10b
	movzx r10d, BYTE PTR [r9+26]
	movzx r11d, BYTE PTR [r9+27]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+26], r10b
	movzx r10d, BYTE PTR [r9+27]
	movzx r11d, BYTE PTR [r9+28]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+27], r10b
	movzx r10d, BYTE PTR [r9+28]
	movzx r11d, BYTE PTR [r9+29]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+28], r10b
	movzx r10d, BYTE PTR [r9+29]
	movzx r11d, BYTE PTR [r9+30]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+29], r10b
	movzx r10d, BYTE PTR [r9+30]
	movzx r11d, BYTE PTR [r9+31]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+30], r10b
	movzx r10d, BYTE PTR [r9+31]
	movzx r11d, BYTE PTR [r9+32]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+31], r10b
	movzx r10d, BYTE PTR [r9+32]
	movzx r11d, BYTE PTR [r9+33]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+32], r10b
	movzx r10d, BYTE PTR [r9+33]
	movzx r11d, BYTE PTR [r9+34]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+33], r10b
	movzx r10d, BYTE PTR [r9+34]
	movzx r11d, BYTE PTR [r9+35]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+34], r10b
	movzx r10d, BYTE PTR [r9+35]
	movzx r11d, BYTE PTR [r9+36]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+35], r10b
	movzx r10d, BYTE PTR [r9+36]
	movzx r11d, BYTE PTR [r9+37]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+36], r10b
	movzx r10d, BYTE PTR [r9+37]
	movzx r11d, BYTE PTR [r9+38]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+37], r10b
	movzx r10d, BYTE PTR [r9+38]
	movzx r11d, BYTE PTR [r9+39]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+38], r10b
	movzx r10d, BYTE PTR [r9+39]
	movzx r11d, BYTE PTR [r9+40]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+39], r10b
	movzx r10d, BYTE PTR [r9+40]
	movzx r11d, BYTE PTR [r9+41]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+40], r10b
	movzx r10d, BYTE PTR [r9+41]
	movzx r11d, BYTE PTR [r9+42]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+41], r10b
	movzx r10d, BYTE PTR [r9+42]
	movzx r11d, BYTE PTR [r9+43]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+42], r10b
	movzx r10d, BYTE PTR [r9+43]
	movzx r11d, BYTE PTR [r9+44]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+43], r10b
	movzx r10d, BYTE PTR [r9+44]
	movzx r11d, BYTE PTR [r9+45]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+44], r10b
	movzx r10d, BYTE PTR [r9+45]
	movzx r11d, BYTE PTR [r9+46]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+45], r10b
	movzx r10d, BYTE PTR [r9+46]
	movzx r11d, BYTE PTR [r9+47]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+46], r10b
	movzx r10d, BYTE PTR [r9+47]
	movzx r11d, BYTE PTR [r9+48]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+47], r10b
	movzx r10d, BYTE PTR [r9+48]
	movzx r11d, BYTE PTR [r9+49]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+48], r10b
	movzx r10d, BYTE PTR [r9+49]
	movzx r11d, BYTE PTR [r9+50]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+49], r10b
	movzx r10d, BYTE PTR [r9+50]
	movzx r11d, BYTE PTR [r9+51]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+50], r10b
	movzx r10d, BYTE PTR [r9+51]
	movzx r11d, BYTE PTR [r9+52]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+51], r10b
	movzx r10d, BYTE PTR [r9+52]
	movzx r11d, BYTE PTR [r9+53]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+52], r10b
	movzx r10d, BYTE PTR [r9+53]
	movzx r11d, BYTE PTR [r9+54]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+53], r10b
	movzx r10d, BYTE PTR [r9+54]
	movzx r11d, BYTE PTR [r9+55]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+54], r10b
	movzx r10d, BYTE PTR [r9+55]
	movzx r11d, BYTE PTR [r9+56]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+55], r10b
	movzx r10d, BYTE PTR [r9+56]
	movzx r11d, BYTE PTR [r9+57]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+56], r10b
	movzx r10d, BYTE PTR [r9+57]
	movzx r11d, BYTE PTR [r9+58]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+57], r10b
	movzx r10d, BYTE PTR [r9+58]
	movzx r11d, BYTE PTR [r9+59]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+58], r10b
	movzx r10d, BYTE PTR [r9+59]
	movzx r11d, BYTE PTR [r9+60]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+59], r10b
	movzx r10d, BYTE PTR [r9+60]
	movzx r11d, BYTE PTR [r9+61]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+60], r10b
	movzx r10d, BYTE PTR [r9+61]
	movzx r11d, BYTE PTR [r9+62]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+61], r10b
	movzx r10d, BYTE PTR [r9+62]
	movzx r11d, BYTE PTR [r9+63]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+62], r10b
	movzx r10d, BYTE PTR [r9+63]
	movzx r11d, BYTE PTR [r9+64]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+63], r10b
	movzx r10d, BYTE PTR [r9+64]
	movzx r11d, BYTE PTR [r9+65]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+64], r10b
	movzx r10d, BYTE PTR [r9+65]
	movzx r11d, BYTE PTR [r9+66]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+65], r10b
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 66
	mov rdx, rdi
	add rdx, 1
	call {vg_p521_setup_d}
	mov rax, QWORD PTR [r10+58]
	bswap rax
	mov QWORD PTR [rdi+2224], rax
	mov rax, QWORD PTR [r10+50]
	bswap rax
	mov QWORD PTR [rdi+2232], rax
	mov rax, QWORD PTR [r10+42]
	bswap rax
	mov QWORD PTR [rdi+2240], rax
	mov rax, QWORD PTR [r10+34]
	bswap rax
	mov QWORD PTR [rdi+2248], rax
	mov rax, QWORD PTR [r10+26]
	bswap rax
	mov QWORD PTR [rdi+2256], rax
	mov rax, QWORD PTR [r10+18]
	bswap rax
	mov QWORD PTR [rdi+2264], rax
	mov rax, QWORD PTR [r10+10]
	bswap rax
	mov QWORD PTR [rdi+2272], rax
	mov rax, QWORD PTR [r10+2]
	bswap rax
	mov QWORD PTR [rdi+2280], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+2288], rax
	call {vg_p521_peer}
	call {vg_p521_check_point_adx}
	call {vg_ecdsa_p521_verify_scalars_adx}
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+160]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+168]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+2728]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+2736]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+2744]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+2752]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+2760]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+2768]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+2776]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+2784]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+2792]
	mov QWORD PTR [rdi+1424], rax
	movabs rax, 2103001588584519111
	mov QWORD PTR [rdi+4024], rax
	movabs rax, 4185764464993146949
	mov QWORD PTR [rdi+2224], rax
	movabs rax, -5021947663285952473
	mov QWORD PTR [rdi+2232], rax
	movabs rax, -1621275893718385203
	mov QWORD PTR [rdi+2240], rax
	movabs rax, -1417377165607420463
	mov QWORD PTR [rdi+2248], rax
	movabs rax, 3232461819851969665
	mov QWORD PTR [rdi+2256], rax
	movabs rax, 4531758017202235944
	mov QWORD PTR [rdi+2264], rax
	movabs rax, 8212009841636504142
	mov QWORD PTR [rdi+2272], rax
	movabs rax, 4460392799855295403
	mov QWORD PTR [rdi+2280], rax
	mov eax, 299
	mov QWORD PTR [rdi+2288], rax
	call {vg_inv9}
	call {vg_ecdsa_p521_verify_uv_adx}
	mov rax, QWORD PTR [rdi+2512]
	mov QWORD PTR [rdi+3016], rax
	mov rax, QWORD PTR [rdi+2520]
	mov QWORD PTR [rdi+3024], rax
	mov rax, QWORD PTR [rdi+2528]
	mov QWORD PTR [rdi+3032], rax
	mov rax, QWORD PTR [rdi+2536]
	mov QWORD PTR [rdi+3040], rax
	mov rax, QWORD PTR [rdi+2544]
	mov QWORD PTR [rdi+3048], rax
	mov rax, QWORD PTR [rdi+2552]
	mov QWORD PTR [rdi+3056], rax
	mov rax, QWORD PTR [rdi+2560]
	mov QWORD PTR [rdi+3064], rax
	mov rax, QWORD PTR [rdi+2568]
	mov QWORD PTR [rdi+3072], rax
	mov rax, QWORD PTR [rdi+2576]
	mov QWORD PTR [rdi+3080], rax
	mov rax, QWORD PTR [rdi+2584]
	mov QWORD PTR [rdi+3088], rax
	mov rax, QWORD PTR [rdi+2592]
	mov QWORD PTR [rdi+3096], rax
	mov rax, QWORD PTR [rdi+2600]
	mov QWORD PTR [rdi+3104], rax
	mov rax, QWORD PTR [rdi+2608]
	mov QWORD PTR [rdi+3112], rax
	mov rax, QWORD PTR [rdi+2616]
	mov QWORD PTR [rdi+3120], rax
	mov rax, QWORD PTR [rdi+2624]
	mov QWORD PTR [rdi+3128], rax
	mov rax, QWORD PTR [rdi+2632]
	mov QWORD PTR [rdi+3136], rax
	mov rax, QWORD PTR [rdi+2640]
	mov QWORD PTR [rdi+3144], rax
	mov rax, QWORD PTR [rdi+2648]
	mov QWORD PTR [rdi+3152], rax
	xor eax, eax
	mov QWORD PTR [rdi+1848], rax
	mov QWORD PTR [rdi+1856], rax
	mov QWORD PTR [rdi+1864], rax
	mov QWORD PTR [rdi+1872], rax
	mov QWORD PTR [rdi+1880], rax
	mov QWORD PTR [rdi+1888], rax
	mov QWORD PTR [rdi+1896], rax
	mov QWORD PTR [rdi+1904], rax
	mov QWORD PTR [rdi+1912], rax
	mov eax, 1
	mov QWORD PTR [rdi+1920], rax
	xor eax, eax
	mov QWORD PTR [rdi+1928], rax
	mov QWORD PTR [rdi+1936], rax
	mov QWORD PTR [rdi+1944], rax
	mov QWORD PTR [rdi+1952], rax
	mov QWORD PTR [rdi+1960], rax
	mov QWORD PTR [rdi+1968], rax
	mov QWORD PTR [rdi+1976], rax
	mov QWORD PTR [rdi+1984], rax
	movabs rax, 4611686018427355136
	mov QWORD PTR [rdi+2440], rax
	mov QWORD PTR [rdi+2448], rax
	mov QWORD PTR [rdi+2456], rax
	mov QWORD PTR [rdi+2464], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+2472], rax
	mov QWORD PTR [rdi+2480], rax
	mov QWORD PTR [rdi+2488], rax
	mov QWORD PTR [rdi+2496], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+2504], rax
	mov QWORD PTR [rdi+2512], rax
	mov QWORD PTR [rdi+2520], rax
	mov QWORD PTR [rdi+2528], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+2536], rax
	mov QWORD PTR [rdi+2544], rax
	mov QWORD PTR [rdi+2552], rax
	mov QWORD PTR [rdi+2560], rax
	mov rax, -1
	mov QWORD PTR [rdi+2568], rax
	mov QWORD PTR [rdi+2576], rax
	xor eax, eax
	mov QWORD PTR [rdi+2584], rax
	mov QWORD PTR [rdi+2592], rax
	mov QWORD PTR [rdi+2600], rax
	mov rax, -1
	mov QWORD PTR [rdi+2608], rax
	mov QWORD PTR [rdi+2616], rax
	xor eax, eax
	mov QWORD PTR [rdi+2624], rax
	mov rax, -1
	mov QWORD PTR [rdi+2632], rax
	xor eax, eax
	mov QWORD PTR [rdi+2640], rax
	mov QWORD PTR [rdi+2648], rax
	mov QWORD PTR [rdi+2656], rax
	mov rax, -1
	mov QWORD PTR [rdi+2664], rax
	xor eax, eax
	mov QWORD PTR [rdi+2672], rax
	mov QWORD PTR [rdi+2680], rax
	mov QWORD PTR [rdi+2688], rax
	mov QWORD PTR [rdi+2696], rax
	mov QWORD PTR [rdi+2704], rax
	mov r12, rsi
	mov esi, 1704
	mov edx, 2800
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1776
	mov edx, 3160
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	call {vg_p521_limbs_ifma}
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3328]
	vpermq ymm23, ymm0, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm0, 85
	vmovdqa64 ymm11, ymm25
	vpternlogq ymm11, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm0, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3360]
	vpermq ymm23, ymm1, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm1, 85
	vmovdqa64 ymm12, ymm25
	vpternlogq ymm12, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm1, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3392]
	vpermq ymm23, ymm2, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm2, 85
	vmovdqa64 ymm13, ymm25
	vpternlogq ymm13, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm2, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3424]
	vpermq ymm23, ymm3, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm3, 85
	vmovdqa64 ymm14, ymm25
	vpternlogq ymm14, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm3, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3456]
	vpermq ymm23, ymm4, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm4, 85
	vmovdqa64 ymm15, ymm25
	vpternlogq ymm15, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm4, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3488]
	vpermq ymm23, ymm5, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm5, 85
	vmovdqa64 ymm16, ymm25
	vpternlogq ymm16, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm5, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3520]
	vpermq ymm23, ymm6, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm6, 85
	vmovdqa64 ymm17, ymm25
	vpternlogq ymm17, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm6, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3552]
	vpermq ymm23, ymm7, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm7, 85
	vmovdqa64 ymm18, ymm25
	vpternlogq ymm18, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm7, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3584]
	vpermq ymm23, ymm8, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm8, 85
	vmovdqa64 ymm19, ymm25
	vpternlogq ymm19, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm8, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3616]
	vpermq ymm23, ymm9, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm9, 85
	vmovdqa64 ymm20, ymm25
	vpternlogq ymm20, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm9, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3648]
	vpermq ymm23, ymm10, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm10, 85
	vmovdqa64 ymm21, ymm25
	vpternlogq ymm21, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm10, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm23
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vmovdqu64 ymm31, YMMWORD PTR [r10+208]
	vpermq ymm22, ymm0, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm0, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm0, 85
	vmovdqa64 ymm11, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4384]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm0, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm11, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm26
	vpermq ymm22, ymm1, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm1, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm1, 85
	vmovdqa64 ymm12, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4416]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm1, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm12, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm26
	vpermq ymm22, ymm2, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm2, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm2, 85
	vmovdqa64 ymm13, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4448]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm2, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm13, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm26
	vpermq ymm22, ymm3, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm3, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm3, 85
	vmovdqa64 ymm14, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4480]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm3, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm14, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm26
	vpermq ymm22, ymm4, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm4, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm4, 85
	vmovdqa64 ymm15, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4512]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm4, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm15, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm26
	vpermq ymm22, ymm5, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm5, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm5, 85
	vmovdqa64 ymm16, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4544]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm5, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm26
	vpermq ymm22, ymm6, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm6, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm6, 85
	vmovdqa64 ymm17, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4576]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm6, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm26
	vpermq ymm22, ymm7, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm7, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm7, 85
	vmovdqa64 ymm18, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4608]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm7, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm26
	vpermq ymm22, ymm8, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm8, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm8, 85
	vmovdqa64 ymm19, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4640]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm8, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm26
	vpermq ymm22, ymm9, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm9, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm9, 85
	vmovdqa64 ymm20, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4672]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm9, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm26
	vpermq ymm22, ymm10, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm10, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm10, 85
	vmovdqa64 ymm21, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4704]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm10, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm21, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm26
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+144]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm23, ymm0, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm11, ymm11, ymm11
	vpsubq ymm25, ymm11, ymm25
	vpsubq ymm11, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3328]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm0, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm11, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm22
	vmovdqa64 ymm0, ymm22
	vpternlogq ymm11, ymm23, ymm31, 216
	vpternlogq ymm11, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm23, ymm1, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm12, ymm12, ymm12
	vpsubq ymm25, ymm12, ymm25
	vpsubq ymm12, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3360]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm1, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm12, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm22
	vmovdqa64 ymm1, ymm22
	vpternlogq ymm12, ymm23, ymm31, 216
	vpternlogq ymm12, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm23, ymm2, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm13, ymm13, ymm13
	vpsubq ymm25, ymm13, ymm25
	vpsubq ymm13, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3392]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm2, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm13, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm22
	vmovdqa64 ymm2, ymm22
	vpternlogq ymm13, ymm23, ymm31, 216
	vpternlogq ymm13, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm23, ymm3, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm14, ymm14, ymm14
	vpsubq ymm25, ymm14, ymm25
	vpsubq ymm14, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3424]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm3, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm14, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm22
	vmovdqa64 ymm3, ymm22
	vpternlogq ymm14, ymm23, ymm31, 216
	vpternlogq ymm14, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm23, ymm4, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm15, ymm15, ymm15
	vpsubq ymm25, ymm15, ymm25
	vpsubq ymm15, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3456]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm4, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm15, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm22
	vmovdqa64 ymm4, ymm22
	vpternlogq ymm15, ymm23, ymm31, 216
	vpternlogq ymm15, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm23, ymm5, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm16, ymm16, ymm16
	vpsubq ymm25, ymm16, ymm25
	vpsubq ymm16, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3488]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm5, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm22
	vmovdqa64 ymm5, ymm22
	vpternlogq ymm16, ymm23, ymm31, 216
	vpternlogq ymm16, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm23, ymm6, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm25, ymm17, ymm25
	vpsubq ymm17, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3520]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm6, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm17, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm22
	vmovdqa64 ymm6, ymm22
	vpternlogq ymm17, ymm23, ymm31, 216
	vpternlogq ymm17, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm23, ymm7, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm25, ymm18, ymm25
	vpsubq ymm18, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3552]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm7, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm18, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm22
	vmovdqa64 ymm7, ymm22
	vpternlogq ymm18, ymm23, ymm31, 216
	vpternlogq ymm18, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm23, ymm8, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm25, ymm19, ymm25
	vpsubq ymm19, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3584]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm8, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm19, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm22
	vmovdqa64 ymm8, ymm22
	vpternlogq ymm19, ymm23, ymm31, 216
	vpternlogq ymm19, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm23, ymm9, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm20, ymm20, ymm20
	vpsubq ymm25, ymm20, ymm25
	vpsubq ymm20, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3616]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm9, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm20, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm22
	vmovdqa64 ymm9, ymm22
	vpternlogq ymm20, ymm23, ymm31, 216
	vpternlogq ymm20, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm23, ymm10, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm25, ymm21, ymm25
	vpsubq ymm21, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3648]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm10, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm21, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm22
	vmovdqa64 ymm10, ymm22
	vpternlogq ymm21, ymm23, ymm31, 216
	vpternlogq ymm21, ymm24, ymm28, 216
	xor ebx, ebx
24:
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vpermq ymm22, ymm0, 85
	vpermq ymm23, ymm0, 170
	vpermq ymm24, ymm0, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm11, ymm22, ymm24
	vpternlogq ymm0, ymm11, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3680]
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm0, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4032]
	vpternlogq ymm0, ymm26, ymm29, 216
	vpternlogq ymm0, ymm11, ymm30, 216
	vpternlogq ymm11, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm25
	vpermq ymm22, ymm1, 85
	vpermq ymm23, ymm1, 170
	vpermq ymm24, ymm1, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm12, ymm22, ymm24
	vpternlogq ymm1, ymm12, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3712]
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm1, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4064]
	vpternlogq ymm1, ymm26, ymm29, 216
	vpternlogq ymm1, ymm12, ymm30, 216
	vpternlogq ymm12, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm25
	vpermq ymm22, ymm2, 85
	vpermq ymm23, ymm2, 170
	vpermq ymm24, ymm2, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm13, ymm22, ymm24
	vpternlogq ymm2, ymm13, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3744]
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm2, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4096]
	vpternlogq ymm2, ymm26, ymm29, 216
	vpternlogq ymm2, ymm13, ymm30, 216
	vpternlogq ymm13, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm25
	vpermq ymm22, ymm3, 85
	vpermq ymm23, ymm3, 170
	vpermq ymm24, ymm3, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm14, ymm22, ymm24
	vpternlogq ymm3, ymm14, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3776]
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm3, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4128]
	vpternlogq ymm3, ymm26, ymm29, 216
	vpternlogq ymm3, ymm14, ymm30, 216
	vpternlogq ymm14, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm25
	vpermq ymm22, ymm4, 85
	vpermq ymm23, ymm4, 170
	vpermq ymm24, ymm4, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm15, ymm22, ymm24
	vpternlogq ymm4, ymm15, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3808]
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm4, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4160]
	vpternlogq ymm4, ymm26, ymm29, 216
	vpternlogq ymm4, ymm15, ymm30, 216
	vpternlogq ymm15, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm25
	vpermq ymm22, ymm5, 85
	vpermq ymm23, ymm5, 170
	vpermq ymm24, ymm5, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm16, ymm22, ymm24
	vpternlogq ymm5, ymm16, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3840]
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm5, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4192]
	vpternlogq ymm5, ymm26, ymm29, 216
	vpternlogq ymm5, ymm16, ymm30, 216
	vpternlogq ymm16, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm25
	vpermq ymm22, ymm6, 85
	vpermq ymm23, ymm6, 170
	vpermq ymm24, ymm6, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm17, ymm22, ymm24
	vpternlogq ymm6, ymm17, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3872]
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm6, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4224]
	vpternlogq ymm6, ymm26, ymm29, 216
	vpternlogq ymm6, ymm17, ymm30, 216
	vpternlogq ymm17, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm25
	vpermq ymm22, ymm7, 85
	vpermq ymm23, ymm7, 170
	vpermq ymm24, ymm7, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm18, ymm22, ymm24
	vpternlogq ymm7, ymm18, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3904]
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm7, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4256]
	vpternlogq ymm7, ymm26, ymm29, 216
	vpternlogq ymm7, ymm18, ymm30, 216
	vpternlogq ymm18, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm25
	vpermq ymm22, ymm8, 85
	vpermq ymm23, ymm8, 170
	vpermq ymm24, ymm8, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm19, ymm22, ymm24
	vpternlogq ymm8, ymm19, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3936]
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm8, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4288]
	vpternlogq ymm8, ymm26, ymm29, 216
	vpternlogq ymm8, ymm19, ymm30, 216
	vpternlogq ymm19, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm25
	vpermq ymm22, ymm9, 85
	vpermq ymm23, ymm9, 170
	vpermq ymm24, ymm9, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm20, ymm22, ymm24
	vpternlogq ymm9, ymm20, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3968]
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm9, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4320]
	vpternlogq ymm9, ymm26, ymm29, 216
	vpternlogq ymm9, ymm20, ymm30, 216
	vpternlogq ymm20, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm25
	vpermq ymm22, ymm10, 85
	vpermq ymm23, ymm10, 170
	vpermq ymm24, ymm10, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm21, ymm22, ymm24
	vpternlogq ymm10, ymm21, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4000]
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vpermq ymm10, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4352]
	vpternlogq ymm10, ymm26, ymm29, 216
	vpternlogq ymm10, ymm21, ymm30, 216
	vpternlogq ymm21, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm25
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+144]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vpermq ymm22, ymm0, 0
	vpermq ymm23, ymm0, 85
	vpermq ymm11, ymm0, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4384]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm25
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vpternlogq ymm0, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm25, ymm0, 170
	vpternlogq ymm11, ymm24, ymm29, 216
	vpternlogq ymm11, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm22
	vpermq ymm22, ymm1, 0
	vpermq ymm23, ymm1, 85
	vpermq ymm12, ymm1, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4416]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm25
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vpternlogq ymm1, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm25, ymm1, 170
	vpternlogq ymm12, ymm24, ymm29, 216
	vpternlogq ymm12, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm22
	vpermq ymm22, ymm2, 0
	vpermq ymm23, ymm2, 85
	vpermq ymm13, ymm2, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4448]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm25
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vpternlogq ymm2, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm25, ymm2, 170
	vpternlogq ymm13, ymm24, ymm29, 216
	vpternlogq ymm13, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm22
	vpermq ymm22, ymm3, 0
	vpermq ymm23, ymm3, 85
	vpermq ymm14, ymm3, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4480]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm25
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vpternlogq ymm3, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm25, ymm3, 170
	vpternlogq ymm14, ymm24, ymm29, 216
	vpternlogq ymm14, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm22
	vpermq ymm22, ymm4, 0
	vpermq ymm23, ymm4, 85
	vpermq ymm15, ymm4, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4512]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm25
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vpternlogq ymm4, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm25, ymm4, 170
	vpternlogq ymm15, ymm24, ymm29, 216
	vpternlogq ymm15, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm22
	vpermq ymm22, ymm5, 0
	vpermq ymm23, ymm5, 85
	vpermq ymm16, ymm5, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4544]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm25
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vpternlogq ymm5, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm25, ymm5, 170
	vpternlogq ymm16, ymm24, ymm29, 216
	vpternlogq ymm16, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm22
	vpermq ymm22, ymm6, 0
	vpermq ymm23, ymm6, 85
	vpermq ymm17, ymm6, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4576]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm25
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vpternlogq ymm6, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm25, ymm6, 170
	vpternlogq ymm17, ymm24, ymm29, 216
	vpternlogq ymm17, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm22
	vpermq ymm22, ymm7, 0
	vpermq ymm23, ymm7, 85
	vpermq ymm18, ymm7, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4608]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm25
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vpternlogq ymm7, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm25, ymm7, 170
	vpternlogq ymm18, ymm24, ymm29, 216
	vpternlogq ymm18, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm22
	vpermq ymm22, ymm8, 0
	vpermq ymm23, ymm8, 85
	vpermq ymm19, ymm8, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4640]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm25
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vpternlogq ymm8, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm25, ymm8, 170
	vpternlogq ymm19, ymm24, ymm29, 216
	vpternlogq ymm19, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm22
	vpermq ymm22, ymm9, 0
	vpermq ymm23, ymm9, 85
	vpermq ymm20, ymm9, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4672]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm25
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vpternlogq ymm9, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm25, ymm9, 170
	vpternlogq ymm20, ymm24, ymm29, 216
	vpternlogq ymm20, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm22
	vpermq ymm22, ymm10, 0
	vpermq ymm23, ymm10, 85
	vpermq ymm21, ymm10, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4704]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm25
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vpternlogq ymm10, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vpermq ymm25, ymm10, 170
	vpternlogq ymm21, ymm24, ymm29, 216
	vpternlogq ymm21, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm22
	mov rax, rbx
	shl rax, 5
	mov rdx, rax
	shl rdx, 1
	add rax, rdx
	shl rdx, 2
	add rdx, rax
	add rdx, rdi
	add rdx, 5728
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vmovdqu64 YMMWORD PTR [rdx], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vmovdqu64 YMMWORD PTR [rdx+32], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vmovdqu64 YMMWORD PTR [rdx+64], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vmovdqu64 YMMWORD PTR [rdx+96], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vmovdqu64 YMMWORD PTR [rdx+128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vmovdqu64 YMMWORD PTR [rdx+160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vmovdqu64 YMMWORD PTR [rdx+192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vmovdqu64 YMMWORD PTR [rdx+224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vmovdqu64 YMMWORD PTR [rdx+256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdx+288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vmovdqu64 YMMWORD PTR [rdx+320], ymm22
	add rbx, 1
	cmp rbx, 7
	jne 24b
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vpermq ymm0, ymm0, 255
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vpermq ymm1, ymm1, 255
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vpermq ymm2, ymm2, 255
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vpermq ymm3, ymm3, 255
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vpermq ymm4, ymm4, 255
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vpermq ymm5, ymm5, 255
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vpermq ymm6, ymm6, 255
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vpermq ymm7, ymm7, 255
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vpermq ymm8, ymm8, 255
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vpermq ymm9, ymm9, 255
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vpermq ymm10, ymm10, 255
	call {vg_p521_words_ifma}
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	add rdi, 1144
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1144
	add rdi, 1216
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	mov r12, rsi
	mov esi, 1072
	mov edx, 1072
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1424], rax
	mov eax, 1
	mov QWORD PTR [rdi+4024], rax
	xor eax, eax
	mov QWORD PTR [rdi+2224], rax
	xor eax, eax
	mov QWORD PTR [rdi+2232], rax
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+2248], rax
	xor eax, eax
	mov QWORD PTR [rdi+2256], rax
	xor eax, eax
	mov QWORD PTR [rdi+2264], rax
	xor eax, eax
	mov QWORD PTR [rdi+2272], rax
	xor eax, eax
	mov QWORD PTR [rdi+2280], rax
	xor eax, eax
	mov QWORD PTR [rdi+2288], rax
	call {vg_inv9}
	mov r12, rsi
	mov esi, 1704
	mov edx, 2152
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1704
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1704
	call {vg_p521_limbs_ifma}
	mov ebx, 7
25:
	sub rbx, 1
	mov rax, rbx
	shl rax, 5
	mov rdx, rax
	shl rdx, 1
	add rax, rdx
	shl rdx, 2
	add rdx, rax
	add rdx, rdi
	add rdx, 5728
	vmovdqu64 ymm22, YMMWORD PTR [rdx]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+32]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+64]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+96]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+128]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+160]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+192]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+224]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+256]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+288]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+320]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm22
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 0
	vmovdqu64 ymm11, YMMWORD PTR [rdi+4384]
	vpternlogq ymm11, ymm0, ymm29, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 0
	vmovdqu64 ymm12, YMMWORD PTR [rdi+4416]
	vpternlogq ymm12, ymm1, ymm29, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 0
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4448]
	vpternlogq ymm13, ymm2, ymm29, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 0
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4480]
	vpternlogq ymm14, ymm3, ymm29, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 0
	vmovdqu64 ymm15, YMMWORD PTR [rdi+4512]
	vpternlogq ymm15, ymm4, ymm29, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+4544]
	vpternlogq ymm16, ymm5, ymm29, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 0
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4576]
	vpternlogq ymm17, ymm6, ymm29, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 0
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4608]
	vpternlogq ymm18, ymm7, ymm29, 216
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 0
	vmovdqu64 ymm19, YMMWORD PTR [rdi+4640]
	vpternlogq ymm19, ymm8, ymm29, 216
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vpermq ymm9, ymm9, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+4672]
	vpternlogq ymm20, ymm9, ymm29, 216
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 0
	vmovdqu64 ymm21, YMMWORD PTR [rdi+4704]
	vpternlogq ymm21, ymm10, ymm29, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vpermq ymm22, ymm0, 170
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4384]
	vpermq ymm11, ymm0, 0
	vpternlogq ymm0, ymm23, ymm29, 216
	vpermq ymm22, ymm1, 170
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4416]
	vpermq ymm12, ymm1, 0
	vpternlogq ymm1, ymm23, ymm29, 216
	vpermq ymm22, ymm2, 170
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4448]
	vpermq ymm13, ymm2, 0
	vpternlogq ymm2, ymm23, ymm29, 216
	vpermq ymm22, ymm3, 170
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4480]
	vpermq ymm14, ymm3, 0
	vpternlogq ymm3, ymm23, ymm29, 216
	vpermq ymm22, ymm4, 170
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4512]
	vpermq ymm15, ymm4, 0
	vpternlogq ymm4, ymm23, ymm29, 216
	vpermq ymm22, ymm5, 170
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4544]
	vpermq ymm16, ymm5, 0
	vpternlogq ymm5, ymm23, ymm29, 216
	vpermq ymm22, ymm6, 170
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4576]
	vpermq ymm17, ymm6, 0
	vpternlogq ymm6, ymm23, ymm29, 216
	vpermq ymm22, ymm7, 170
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4608]
	vpermq ymm18, ymm7, 0
	vpternlogq ymm7, ymm23, ymm29, 216
	vpermq ymm22, ymm8, 170
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4640]
	vpermq ymm19, ymm8, 0
	vpternlogq ymm8, ymm23, ymm29, 216
	vpermq ymm22, ymm9, 170
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4672]
	vpermq ymm20, ymm9, 0
	vpternlogq ymm9, ymm23, ymm29, 216
	vpermq ymm22, ymm10, 170
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4704]
	vpermq ymm21, ymm10, 0
	vpternlogq ymm10, ymm23, ymm29, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpandq ymm0, ymm0, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpandq ymm1, ymm1, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpandq ymm2, ymm2, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpandq ymm3, ymm3, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpandq ymm4, ymm4, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpandq ymm5, ymm5, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpandq ymm6, ymm6, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpandq ymm7, ymm7, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpandq ymm8, ymm8, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpandq ymm9, ymm9, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpandq ymm10, ymm10, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vmovdqu64 YMMWORD PTR [rdx], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vmovdqu64 YMMWORD PTR [rdx+32], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vmovdqu64 YMMWORD PTR [rdx+64], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vmovdqu64 YMMWORD PTR [rdx+96], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vmovdqu64 YMMWORD PTR [rdx+128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vmovdqu64 YMMWORD PTR [rdx+160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vmovdqu64 YMMWORD PTR [rdx+192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vmovdqu64 YMMWORD PTR [rdx+224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vmovdqu64 YMMWORD PTR [rdx+256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdx+288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vmovdqu64 YMMWORD PTR [rdx+320], ymm22
	test rbx, rbx
	jne 25b
	mov r12, rsi
	mov esi, 1704
	mov edx, 2800
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1776
	mov edx, 3160
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	call {vg_p521_limbs_ifma}
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpandq ymm0, ymm0, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpandq ymm1, ymm1, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpandq ymm2, ymm2, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpandq ymm3, ymm3, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpandq ymm4, ymm4, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpandq ymm5, ymm5, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpandq ymm6, ymm6, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpandq ymm7, ymm7, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpandq ymm8, ymm8, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpandq ymm9, ymm9, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpandq ymm10, ymm10, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	mov rdx, rdi
	add rdx, 5376
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vmovdqu64 YMMWORD PTR [rdx], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vmovdqu64 YMMWORD PTR [rdx+32], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vmovdqu64 YMMWORD PTR [rdx+64], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vmovdqu64 YMMWORD PTR [rdx+96], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vmovdqu64 YMMWORD PTR [rdx+128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vmovdqu64 YMMWORD PTR [rdx+160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vmovdqu64 YMMWORD PTR [rdx+192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vmovdqu64 YMMWORD PTR [rdx+224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vmovdqu64 YMMWORD PTR [rdx+256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdx+288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vmovdqu64 YMMWORD PTR [rdx+320], ymm22
	mov r8, QWORD PTR [rdi+3016]
	mov r9, QWORD PTR [rdi+3024]
	mov r10, QWORD PTR [rdi+3032]
	mov r11, QWORD PTR [rdi+3040]
	mov r12, QWORD PTR [rdi+3048]
	mov r13, QWORD PTR [rdi+3056]
	mov r14, QWORD PTR [rdi+3064]
	mov r15, QWORD PTR [rdi+3072]
	mov rbp, QWORD PTR [rdi+3080]
	xor esi, esi
	xor ebx, ebx
	xor eax, eax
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
	mov QWORD PTR [rdi+1168], rax
	mov QWORD PTR [rdi+1176], rax
	mov QWORD PTR [rdi+1184], rax
	mov QWORD PTR [rdi+1192], rax
	mov QWORD PTR [rdi+1200], rax
	mov QWORD PTR [rdi+1208], rax
	mov QWORD PTR [rdi+1216], rax
	mov QWORD PTR [rdi+1224], rax
	mov QWORD PTR [rdi+1232], rax
	mov QWORD PTR [rdi+1240], rax
	mov QWORD PTR [rdi+1248], rax
	mov QWORD PTR [rdi+1256], rax
	mov QWORD PTR [rdi+1264], rax
	mov QWORD PTR [rdi+1272], rax
	mov QWORD PTR [rdi+1280], rax
	mov QWORD PTR [rdi+1288], rax
	mov QWORD PTR [rdi+1296], rax
	mov QWORD PTR [rdi+1304], rax
	mov QWORD PTR [rdi+1312], rax
	mov QWORD PTR [rdi+1320], rax
	mov QWORD PTR [rdi+1328], rax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov QWORD PTR [rdi+1352], rax
	mov QWORD PTR [rdi+1360], rax
	mov QWORD PTR [rdi+1368], rax
	mov QWORD PTR [rdi+1376], rax
	mov QWORD PTR [rdi+1384], rax
	mov QWORD PTR [rdi+1392], rax
	mov QWORD PTR [rdi+1400], rax
	mov QWORD PTR [rdi+1408], rax
	mov QWORD PTR [rdi+1416], rax
	mov QWORD PTR [rdi+1424], rax
	mov QWORD PTR [rdi+1432], rax
	mov QWORD PTR [rdi+1440], rax
	mov QWORD PTR [rdi+1448], rax
	mov QWORD PTR [rdi+1456], rax
	mov QWORD PTR [rdi+1464], rax
	mov QWORD PTR [rdi+1472], rax
	mov QWORD PTR [rdi+1480], rax
	mov QWORD PTR [rdi+1488], rax
	mov QWORD PTR [rdi+1496], rax
	mov QWORD PTR [rdi+1504], rax
	mov QWORD PTR [rdi+1512], rax
	mov QWORD PTR [rdi+1520], rax
	mov QWORD PTR [rdi+1528], rax
	mov QWORD PTR [rdi+1536], rax
	mov QWORD PTR [rdi+1544], rax
	mov QWORD PTR [rdi+1552], rax
	mov QWORD PTR [rdi+1560], rax
	mov QWORD PTR [rdi+1568], rax
	mov QWORD PTR [rdi+1576], rax
	mov QWORD PTR [rdi+1584], rax
	mov QWORD PTR [rdi+1592], rax
	mov QWORD PTR [rdi+1600], rax
	mov QWORD PTR [rdi+1608], rax
	mov QWORD PTR [rdi+1616], rax
	mov QWORD PTR [rdi+1624], rax
	mov QWORD PTR [rdi+1632], rax
	mov QWORD PTR [rdi+1640], rax
	mov QWORD PTR [rdi+1648], rax
26:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 27f
	mov rcx, r8
	and rcx, 127
	cmp rcx, 64
	jb 29f
	sub rcx, 128
29:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	sbb r15, rdx
	sbb rbp, rdx
	sbb rsi, rdx
	mov BYTE PTR [rdi+rbx*1+1072], cl
	shr r8, 7
	mov rax, r9
	shl rax, 57
	or r8, rax
	shr r9, 7
	mov rax, r10
	shl rax, 57
	or r9, rax
	shr r10, 7
	mov rax, r11
	shl rax, 57
	or r10, rax
	shr r11, 7
	mov rax, r12
	shl rax, 57
	or r11, rax
	shr r12, 7
	mov rax, r13
	shl rax, 57
	or r12, rax
	shr r13, 7
	mov rax, r14
	shl rax, 57
	or r13, rax
	shr r14, 7
	mov rax, r15
	shl rax, 57
	or r14, rax
	shr r15, 7
	mov rax, rbp
	shl rax, 57
	or r15, rax
	shr rbp, 7
	mov rax, rsi
	shl rax, 57
	or rbp, rax
	shr rsi, 7
	add rbx, 7
	jmp 28f
27:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	mov rax, r15
	shl rax, 63
	or r14, rax
	shr r15, 1
	mov rax, rbp
	shl rax, 63
	or r15, rax
	shr rbp, 1
	mov rax, rsi
	shl rax, 63
	or rbp, rax
	shr rsi, 1
	add rbx, 1
28:
	cmp rbx, 577
	jb 26b
	mov r8, QWORD PTR [rdi+3088]
	mov r9, QWORD PTR [rdi+3096]
	mov r10, QWORD PTR [rdi+3104]
	mov r11, QWORD PTR [rdi+3112]
	mov r12, QWORD PTR [rdi+3120]
	mov r13, QWORD PTR [rdi+3128]
	mov r14, QWORD PTR [rdi+3136]
	mov r15, QWORD PTR [rdi+3144]
	mov rbp, QWORD PTR [rdi+3152]
	xor esi, esi
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+1656], rax
	mov QWORD PTR [rdi+1664], rax
	mov QWORD PTR [rdi+1672], rax
	mov QWORD PTR [rdi+1680], rax
	mov QWORD PTR [rdi+1688], rax
	mov QWORD PTR [rdi+1696], rax
	mov QWORD PTR [rdi+1704], rax
	mov QWORD PTR [rdi+1712], rax
	mov QWORD PTR [rdi+1720], rax
	mov QWORD PTR [rdi+1728], rax
	mov QWORD PTR [rdi+1736], rax
	mov QWORD PTR [rdi+1744], rax
	mov QWORD PTR [rdi+1752], rax
	mov QWORD PTR [rdi+1760], rax
	mov QWORD PTR [rdi+1768], rax
	mov QWORD PTR [rdi+1776], rax
	mov QWORD PTR [rdi+1784], rax
	mov QWORD PTR [rdi+1792], rax
	mov QWORD PTR [rdi+1800], rax
	mov QWORD PTR [rdi+1808], rax
	mov QWORD PTR [rdi+1816], rax
	mov QWORD PTR [rdi+1824], rax
	mov QWORD PTR [rdi+1832], rax
	mov QWORD PTR [rdi+1840], rax
	mov QWORD PTR [rdi+1848], rax
	mov QWORD PTR [rdi+1856], rax
	mov QWORD PTR [rdi+1864], rax
	mov QWORD PTR [rdi+1872], rax
	mov QWORD PTR [rdi+1880], rax
	mov QWORD PTR [rdi+1888], rax
	mov QWORD PTR [rdi+1896], rax
	mov QWORD PTR [rdi+1904], rax
	mov QWORD PTR [rdi+1912], rax
	mov QWORD PTR [rdi+1920], rax
	mov QWORD PTR [rdi+1928], rax
	mov QWORD PTR [rdi+1936], rax
	mov QWORD PTR [rdi+1944], rax
	mov QWORD PTR [rdi+1952], rax
	mov QWORD PTR [rdi+1960], rax
	mov QWORD PTR [rdi+1968], rax
	mov QWORD PTR [rdi+1976], rax
	mov QWORD PTR [rdi+1984], rax
	mov QWORD PTR [rdi+1992], rax
	mov QWORD PTR [rdi+2000], rax
	mov QWORD PTR [rdi+2008], rax
	mov QWORD PTR [rdi+2016], rax
	mov QWORD PTR [rdi+2024], rax
	mov QWORD PTR [rdi+2032], rax
	mov QWORD PTR [rdi+2040], rax
	mov QWORD PTR [rdi+2048], rax
	mov QWORD PTR [rdi+2056], rax
	mov QWORD PTR [rdi+2064], rax
	mov QWORD PTR [rdi+2072], rax
	mov QWORD PTR [rdi+2080], rax
	mov QWORD PTR [rdi+2088], rax
	mov QWORD PTR [rdi+2096], rax
	mov QWORD PTR [rdi+2104], rax
	mov QWORD PTR [rdi+2112], rax
	mov QWORD PTR [rdi+2120], rax
	mov QWORD PTR [rdi+2128], rax
	mov QWORD PTR [rdi+2136], rax
	mov QWORD PTR [rdi+2144], rax
	mov QWORD PTR [rdi+2152], rax
	mov QWORD PTR [rdi+2160], rax
	mov QWORD PTR [rdi+2168], rax
	mov QWORD PTR [rdi+2176], rax
	mov QWORD PTR [rdi+2184], rax
	mov QWORD PTR [rdi+2192], rax
	mov QWORD PTR [rdi+2200], rax
	mov QWORD PTR [rdi+2208], rax
	mov QWORD PTR [rdi+2216], rax
	mov QWORD PTR [rdi+2224], rax
	mov QWORD PTR [rdi+2232], rax
210:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 211f
	mov rcx, r8
	and rcx, 31
	cmp rcx, 16
	jb 213f
	sub rcx, 32
213:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	sbb r15, rdx
	sbb rbp, rdx
	sbb rsi, rdx
	mov BYTE PTR [rdi+rbx*1+1656], cl
	shr r8, 5
	mov rax, r9
	shl rax, 59
	or r8, rax
	shr r9, 5
	mov rax, r10
	shl rax, 59
	or r9, rax
	shr r10, 5
	mov rax, r11
	shl rax, 59
	or r10, rax
	shr r11, 5
	mov rax, r12
	shl rax, 59
	or r11, rax
	shr r12, 5
	mov rax, r13
	shl rax, 59
	or r12, rax
	shr r13, 5
	mov rax, r14
	shl rax, 59
	or r13, rax
	shr r14, 5
	mov rax, r15
	shl rax, 59
	or r14, rax
	shr r15, 5
	mov rax, rbp
	shl rax, 59
	or r15, rax
	shr rbp, 5
	mov rax, rsi
	shl rax, 59
	or rbp, rax
	shr rsi, 5
	add rbx, 5
	jmp 212f
211:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	mov rax, r15
	shl rax, 63
	or r14, rax
	shr r15, 1
	mov rax, rbp
	shl rax, 63
	or r15, rax
	shr rbp, 1
	mov rax, rsi
	shl rax, 63
	or rbp, rax
	shr rsi, 1
	add rbx, 1
212:
	cmp rbx, 577
	jb 210b
	mov r10, rdi
	add r10, 2440
	vpxorq ymm0, ymm0, ymm0
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4032]
	vpermq ymm0, ymm0, 212
	vmovdqu64 ymm1, YMMWORD PTR [rdi+4064]
	vpermq ymm1, ymm1, 212
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4096]
	vpermq ymm2, ymm2, 212
	vmovdqu64 ymm3, YMMWORD PTR [rdi+4128]
	vpermq ymm3, ymm3, 212
	vmovdqu64 ymm4, YMMWORD PTR [rdi+4160]
	vpermq ymm4, ymm4, 212
	vmovdqu64 ymm5, YMMWORD PTR [rdi+4192]
	vpermq ymm5, ymm5, 212
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4224]
	vpermq ymm6, ymm6, 212
	vmovdqu64 ymm7, YMMWORD PTR [rdi+4256]
	vpermq ymm7, ymm7, 212
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4288]
	vpermq ymm8, ymm8, 212
	vmovdqu64 ymm9, YMMWORD PTR [rdi+4320]
	vpermq ymm9, ymm9, 212
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4352]
	vpermq ymm10, ymm10, 212
	xor r15d, r15d
	mov ebx, 522
214:
	sub rbx, 1
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+152]
	vpermq ymm11, ymm0, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3680]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm0, ymm0, ymm11
	vpsubq ymm0, ymm0, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm11, ymm1, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3712]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm1, ymm1, ymm11
	vpsubq ymm1, ymm1, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm11, ymm2, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3744]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm2, ymm2, ymm11
	vpsubq ymm2, ymm2, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm11, ymm3, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3776]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm3, ymm3, ymm11
	vpsubq ymm3, ymm3, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm11, ymm4, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3808]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm4, ymm4, ymm11
	vpsubq ymm4, ymm4, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm11, ymm5, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3840]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm5, ymm5, ymm11
	vpsubq ymm5, ymm5, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm11, ymm6, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3872]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm6, ymm6, ymm11
	vpsubq ymm6, ymm6, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm11, ymm7, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3904]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm7, ymm7, ymm11
	vpsubq ymm7, ymm7, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm11, ymm8, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3936]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpsubq ymm8, ymm8, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm11, ymm9, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3968]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm9, ymm9, ymm11
	vpsubq ymm9, ymm9, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm11, ymm10, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+4000]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4032]
	vpermq ymm13, ymm0, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4384]
	vpsubq ymm11, ymm0, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3680]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm0, ymm30, 216
	vmovdqa64 ymm0, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4064]
	vpermq ymm13, ymm1, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4416]
	vpsubq ymm11, ymm1, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm1, ymm30, 216
	vmovdqa64 ymm1, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4096]
	vpermq ymm13, ymm2, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4448]
	vpsubq ymm11, ymm2, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3744]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm2, ymm30, 216
	vmovdqa64 ymm2, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4128]
	vpermq ymm13, ymm3, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4480]
	vpsubq ymm11, ymm3, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3776]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm3, ymm30, 216
	vmovdqa64 ymm3, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4160]
	vpermq ymm13, ymm4, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4512]
	vpsubq ymm11, ymm4, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3808]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm4, ymm30, 216
	vmovdqa64 ymm4, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4192]
	vpermq ymm13, ymm5, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4544]
	vpsubq ymm11, ymm5, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3840]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm5, ymm30, 216
	vmovdqa64 ymm5, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4224]
	vpermq ymm13, ymm6, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4576]
	vpsubq ymm11, ymm6, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3872]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm6, ymm30, 216
	vmovdqa64 ymm6, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4256]
	vpermq ymm13, ymm7, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4608]
	vpsubq ymm11, ymm7, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3904]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm7, ymm30, 216
	vmovdqa64 ymm7, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4288]
	vpermq ymm13, ymm8, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4640]
	vpsubq ymm11, ymm8, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3936]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm8, ymm30, 216
	vmovdqa64 ymm8, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4320]
	vpermq ymm13, ymm9, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4672]
	vpsubq ymm11, ymm9, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3968]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm9, ymm30, 216
	vmovdqa64 ymm9, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4352]
	vpermq ymm13, ymm10, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4704]
	vpsubq ymm11, ymm10, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+4000]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm10, ymm30, 216
	vmovdqa64 ymm10, ymm11
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm11
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+168]
	vpermq ymm11, ymm0, 2
	vpermq ymm12, ymm0, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4384]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm0, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqa64 ymm0, ymm14
	vpermq ymm11, ymm1, 2
	vpermq ymm12, ymm1, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4416]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm1, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqa64 ymm1, ymm14
	vpermq ymm11, ymm2, 2
	vpermq ymm12, ymm2, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4448]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm2, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqa64 ymm2, ymm14
	vpermq ymm11, ymm3, 2
	vpermq ymm12, ymm3, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4480]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm3, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqa64 ymm3, ymm14
	vpermq ymm11, ymm4, 2
	vpermq ymm12, ymm4, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4512]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm4, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqa64 ymm4, ymm14
	vpermq ymm11, ymm5, 2
	vpermq ymm12, ymm5, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4544]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm5, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqa64 ymm5, ymm14
	vpermq ymm11, ymm6, 2
	vpermq ymm12, ymm6, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4576]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm6, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqa64 ymm6, ymm14
	vpermq ymm11, ymm7, 2
	vpermq ymm12, ymm7, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4608]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm7, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqa64 ymm7, ymm14
	vpermq ymm11, ymm8, 2
	vpermq ymm12, ymm8, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4640]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm8, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqa64 ymm8, ymm14
	vpermq ymm11, ymm9, 2
	vpermq ymm12, ymm9, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4672]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm9, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqa64 ymm9, ymm14
	vpermq ymm11, ymm10, 2
	vpermq ymm12, ymm10, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4704]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm10, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	vmovdqa64 ymm10, ymm14
	movzx r8d, BYTE PTR [rdi+rbx*1+1656]
	test r8, r8
	je 215f
	mov rax, r8
	shr rax, 7
	xor r9d, r9d
	sub r9, rax
	xor r8, r9
	sub r8, r9
	and r8, 255
	mov rax, r8
	shr rax, 1
	mov ecx, 352
	mul rcx
	mov rdx, rax
	add rdx, rdi
	add rdx, 5376
	vmovdqu64 ymm0, YMMWORD PTR [rdx]
	vmovdqu64 ymm1, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rdx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx+256]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+288]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+320]
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vpxorq ymm8, ymm8, ymm30
	vpsubq ymm8, ymm8, ymm30
	vpxorq ymm9, ymm9, ymm30
	vpsubq ymm9, ymm9, ymm30
	vpxorq ymm10, ymm10, ymm30
	vpsubq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
	call {vg_p521_add_ifma}
215:
	movzx r8d, BYTE PTR [rdi+rbx*1+1072]
	test r8, r8
	je 216f
	mov rax, r8
	shr rax, 7
	xor r9d, r9d
	sub r9, rax
	xor r8, r9
	sub r8, r9
	and r8, 255
	mov rax, r8
	sub rax, 1
	mov ecx, 144
	mul rcx
	lea rdx, {VG_P521_COMB}
	add rdx, rax
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm26, YMMWORD PTR [r10+128]
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpandq ymm27, ymm27, ymm26
	vpandq ymm28, ymm28, ymm26
	vpbroadcastq ymm0, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpsrlq ymm0, ymm0, 7
	vpandq ymm0, ymm0, ymm28
	vpbroadcastq ymm1, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpsrlq ymm1, ymm1, 7
	vpandq ymm1, ymm1, ymm27
	vpbroadcastq ymm2, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+90]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpsrlq ymm2, ymm2, 6
	vpandq ymm2, ymm2, ymm28
	vpbroadcastq ymm3, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+96]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpsrlq ymm3, ymm3, 6
	vpandq ymm3, ymm3, ymm27
	vpbroadcastq ymm4, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+102]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpsrlq ymm4, ymm4, 5
	vpandq ymm4, ymm4, ymm27
	vpbroadcastq ymm5, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+108]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpsrlq ymm5, ymm5, 4
	vpandq ymm5, ymm5, ymm28
	vpbroadcastq ymm6, QWORD PTR [rdx+42]
	vpbroadcastq ymm17, QWORD PTR [rdx+114]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpsrlq ymm6, ymm6, 4
	vpandq ymm6, ymm6, ymm27
	vpbroadcastq ymm7, QWORD PTR [rdx+48]
	vpbroadcastq ymm17, QWORD PTR [rdx+120]
	vpternlogq ymm7, ymm17, ymm29, 216
	vpsrlq ymm7, ymm7, 3
	vpandq ymm7, ymm7, ymm27
	vpbroadcastq ymm8, QWORD PTR [rdx+54]
	vpbroadcastq ymm17, QWORD PTR [rdx+126]
	vpternlogq ymm8, ymm17, ymm29, 216
	vpsrlq ymm8, ymm8, 2
	vpandq ymm8, ymm8, ymm28
	vpbroadcastq ymm9, QWORD PTR [rdx+60]
	vpbroadcastq ymm17, QWORD PTR [rdx+132]
	vpternlogq ymm9, ymm17, ymm29, 216
	vpsrlq ymm9, ymm9, 2
	vpbroadcastq ymm18, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm18, ymm17, ymm29, 216
	vpsllq ymm18, ymm18, 39
	vpaddq ymm9, ymm9, ymm18
	vpandq ymm9, ymm9, ymm27
	vpbroadcastq ymm10, QWORD PTR [rdx+1]
	vpbroadcastq ymm17, QWORD PTR [rdx+73]
	vpternlogq ymm10, ymm17, ymm29, 216
	vpsrlq ymm10, ymm10, 0
	vpandq ymm10, ymm10, ymm27
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vpxorq ymm8, ymm8, ymm30
	vpsubq ymm8, ymm8, ymm30
	vpxorq ymm9, ymm9, ymm30
	vpsubq ymm9, ymm9, ymm30
	vpxorq ymm10, ymm10, ymm30
	vpsubq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
	call {vg_p521_add_ifma}
216:
	test rbx, rbx
	jne 214b
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4032]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm0, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm0, ymm23, ymm29, 216
	vpternlogq ymm0, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4064]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm1, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm1, ymm23, ymm29, 216
	vpternlogq ymm1, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4096]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm2, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm2, ymm23, ymm29, 216
	vpternlogq ymm2, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4128]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm3, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm3, ymm23, ymm29, 216
	vpternlogq ymm3, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4160]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm4, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm4, ymm23, ymm29, 216
	vpternlogq ymm4, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4192]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm5, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm5, ymm23, ymm29, 216
	vpternlogq ymm5, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4224]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm6, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm6, ymm23, ymm29, 216
	vpternlogq ymm6, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4256]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm7, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm7, ymm23, ymm29, 216
	vpternlogq ymm7, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4288]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm8, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm8, ymm23, ymm29, 216
	vpternlogq ymm8, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4320]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm9, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm9, ymm23, ymm29, 216
	vpternlogq ymm9, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4352]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm10, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm10, ymm23, ymm29, 216
	vpternlogq ymm10, ymm26, ymm30, 216
	call {vg_p521_words_ifma}
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	add rdi, 1144
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1144
	add rdi, 1216
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	mov r12, rsi
	mov esi, 1072
	mov edx, 1072
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+1216]
	or rdx, QWORD PTR [rdi+1224]
	or rdx, QWORD PTR [rdi+1232]
	or rdx, QWORD PTR [rdi+1240]
	or rdx, QWORD PTR [rdi+1248]
	or rdx, QWORD PTR [rdi+1256]
	or rdx, QWORD PTR [rdi+1264]
	or rdx, QWORD PTR [rdi+1272]
	or rdx, QWORD PTR [rdi+1280]
	test rdx, rdx
	je 217f
	jmp 218f
217:
	mov rax, QWORD PTR [rdi+3016]
	mov QWORD PTR [rdi+2512], rax
	mov rax, QWORD PTR [rdi+3024]
	mov QWORD PTR [rdi+2520], rax
	mov rax, QWORD PTR [rdi+3032]
	mov QWORD PTR [rdi+2528], rax
	mov rax, QWORD PTR [rdi+3040]
	mov QWORD PTR [rdi+2536], rax
	mov rax, QWORD PTR [rdi+3048]
	mov QWORD PTR [rdi+2544], rax
	mov rax, QWORD PTR [rdi+3056]
	mov QWORD PTR [rdi+2552], rax
	mov rax, QWORD PTR [rdi+3064]
	mov QWORD PTR [rdi+2560], rax
	mov rax, QWORD PTR [rdi+3072]
	mov QWORD PTR [rdi+2568], rax
	mov rax, QWORD PTR [rdi+3080]
	mov QWORD PTR [rdi+2576], rax
	mov rax, QWORD PTR [rdi+3088]
	mov QWORD PTR [rdi+2584], rax
	mov rax, QWORD PTR [rdi+3096]
	mov QWORD PTR [rdi+2592], rax
	mov rax, QWORD PTR [rdi+3104]
	mov QWORD PTR [rdi+2600], rax
	mov rax, QWORD PTR [rdi+3112]
	mov QWORD PTR [rdi+2608], rax
	mov rax, QWORD PTR [rdi+3120]
	mov QWORD PTR [rdi+2616], rax
	mov rax, QWORD PTR [rdi+3128]
	mov QWORD PTR [rdi+2624], rax
	mov rax, QWORD PTR [rdi+3136]
	mov QWORD PTR [rdi+2632], rax
	mov rax, QWORD PTR [rdi+3144]
	mov QWORD PTR [rdi+2640], rax
	mov rax, QWORD PTR [rdi+3152]
	mov QWORD PTR [rdi+2648], rax
	call {vg_p521_joint_adx}
218:
	call {vg_ecdsa_p521_verify_tail_adx}
	lea rsp, [rsp+88]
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
	lea rsp, [rsp-96]
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	lea rsp, [rsp+96]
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

vg_ecdsa_p521_verify:
	lea rsp, [rsp-88]
	mov r9, rsp
	add r9, 8
	cmp rdx, 66
	jb 20f
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r9], r10b
	movzx r10d, BYTE PTR [rsi+1]
	mov BYTE PTR [r9+1], r10b
	movzx r10d, BYTE PTR [rsi+2]
	mov BYTE PTR [r9+2], r10b
	movzx r10d, BYTE PTR [rsi+3]
	mov BYTE PTR [r9+3], r10b
	movzx r10d, BYTE PTR [rsi+4]
	mov BYTE PTR [r9+4], r10b
	movzx r10d, BYTE PTR [rsi+5]
	mov BYTE PTR [r9+5], r10b
	movzx r10d, BYTE PTR [rsi+6]
	mov BYTE PTR [r9+6], r10b
	movzx r10d, BYTE PTR [rsi+7]
	mov BYTE PTR [r9+7], r10b
	movzx r10d, BYTE PTR [rsi+8]
	mov BYTE PTR [r9+8], r10b
	movzx r10d, BYTE PTR [rsi+9]
	mov BYTE PTR [r9+9], r10b
	movzx r10d, BYTE PTR [rsi+10]
	mov BYTE PTR [r9+10], r10b
	movzx r10d, BYTE PTR [rsi+11]
	mov BYTE PTR [r9+11], r10b
	movzx r10d, BYTE PTR [rsi+12]
	mov BYTE PTR [r9+12], r10b
	movzx r10d, BYTE PTR [rsi+13]
	mov BYTE PTR [r9+13], r10b
	movzx r10d, BYTE PTR [rsi+14]
	mov BYTE PTR [r9+14], r10b
	movzx r10d, BYTE PTR [rsi+15]
	mov BYTE PTR [r9+15], r10b
	movzx r10d, BYTE PTR [rsi+16]
	mov BYTE PTR [r9+16], r10b
	movzx r10d, BYTE PTR [rsi+17]
	mov BYTE PTR [r9+17], r10b
	movzx r10d, BYTE PTR [rsi+18]
	mov BYTE PTR [r9+18], r10b
	movzx r10d, BYTE PTR [rsi+19]
	mov BYTE PTR [r9+19], r10b
	movzx r10d, BYTE PTR [rsi+20]
	mov BYTE PTR [r9+20], r10b
	movzx r10d, BYTE PTR [rsi+21]
	mov BYTE PTR [r9+21], r10b
	movzx r10d, BYTE PTR [rsi+22]
	mov BYTE PTR [r9+22], r10b
	movzx r10d, BYTE PTR [rsi+23]
	mov BYTE PTR [r9+23], r10b
	movzx r10d, BYTE PTR [rsi+24]
	mov BYTE PTR [r9+24], r10b
	movzx r10d, BYTE PTR [rsi+25]
	mov BYTE PTR [r9+25], r10b
	movzx r10d, BYTE PTR [rsi+26]
	mov BYTE PTR [r9+26], r10b
	movzx r10d, BYTE PTR [rsi+27]
	mov BYTE PTR [r9+27], r10b
	movzx r10d, BYTE PTR [rsi+28]
	mov BYTE PTR [r9+28], r10b
	movzx r10d, BYTE PTR [rsi+29]
	mov BYTE PTR [r9+29], r10b
	movzx r10d, BYTE PTR [rsi+30]
	mov BYTE PTR [r9+30], r10b
	movzx r10d, BYTE PTR [rsi+31]
	mov BYTE PTR [r9+31], r10b
	movzx r10d, BYTE PTR [rsi+32]
	mov BYTE PTR [r9+32], r10b
	movzx r10d, BYTE PTR [rsi+33]
	mov BYTE PTR [r9+33], r10b
	movzx r10d, BYTE PTR [rsi+34]
	mov BYTE PTR [r9+34], r10b
	movzx r10d, BYTE PTR [rsi+35]
	mov BYTE PTR [r9+35], r10b
	movzx r10d, BYTE PTR [rsi+36]
	mov BYTE PTR [r9+36], r10b
	movzx r10d, BYTE PTR [rsi+37]
	mov BYTE PTR [r9+37], r10b
	movzx r10d, BYTE PTR [rsi+38]
	mov BYTE PTR [r9+38], r10b
	movzx r10d, BYTE PTR [rsi+39]
	mov BYTE PTR [r9+39], r10b
	movzx r10d, BYTE PTR [rsi+40]
	mov BYTE PTR [r9+40], r10b
	movzx r10d, BYTE PTR [rsi+41]
	mov BYTE PTR [r9+41], r10b
	movzx r10d, BYTE PTR [rsi+42]
	mov BYTE PTR [r9+42], r10b
	movzx r10d, BYTE PTR [rsi+43]
	mov BYTE PTR [r9+43], r10b
	movzx r10d, BYTE PTR [rsi+44]
	mov BYTE PTR [r9+44], r10b
	movzx r10d, BYTE PTR [rsi+45]
	mov BYTE PTR [r9+45], r10b
	movzx r10d, BYTE PTR [rsi+46]
	mov BYTE PTR [r9+46], r10b
	movzx r10d, BYTE PTR [rsi+47]
	mov BYTE PTR [r9+47], r10b
	movzx r10d, BYTE PTR [rsi+48]
	mov BYTE PTR [r9+48], r10b
	movzx r10d, BYTE PTR [rsi+49]
	mov BYTE PTR [r9+49], r10b
	movzx r10d, BYTE PTR [rsi+50]
	mov BYTE PTR [r9+50], r10b
	movzx r10d, BYTE PTR [rsi+51]
	mov BYTE PTR [r9+51], r10b
	movzx r10d, BYTE PTR [rsi+52]
	mov BYTE PTR [r9+52], r10b
	movzx r10d, BYTE PTR [rsi+53]
	mov BYTE PTR [r9+53], r10b
	movzx r10d, BYTE PTR [rsi+54]
	mov BYTE PTR [r9+54], r10b
	movzx r10d, BYTE PTR [rsi+55]
	mov BYTE PTR [r9+55], r10b
	movzx r10d, BYTE PTR [rsi+56]
	mov BYTE PTR [r9+56], r10b
	movzx r10d, BYTE PTR [rsi+57]
	mov BYTE PTR [r9+57], r10b
	movzx r10d, BYTE PTR [rsi+58]
	mov BYTE PTR [r9+58], r10b
	movzx r10d, BYTE PTR [rsi+59]
	mov BYTE PTR [r9+59], r10b
	movzx r10d, BYTE PTR [rsi+60]
	mov BYTE PTR [r9+60], r10b
	movzx r10d, BYTE PTR [rsi+61]
	mov BYTE PTR [r9+61], r10b
	movzx r10d, BYTE PTR [rsi+62]
	mov BYTE PTR [r9+62], r10b
	movzx r10d, BYTE PTR [rsi+63]
	mov BYTE PTR [r9+63], r10b
	movzx r10d, BYTE PTR [rsi+64]
	mov BYTE PTR [r9+64], r10b
	movzx r10d, BYTE PTR [rsi+65]
	mov BYTE PTR [r9+65], r10b
	jmp 21f
20:
	xor r10d, r10d
	mov BYTE PTR [r9], r10b
	mov BYTE PTR [r9+1], r10b
	mov BYTE PTR [r9+2], r10b
	mov BYTE PTR [r9+3], r10b
	mov BYTE PTR [r9+4], r10b
	mov BYTE PTR [r9+5], r10b
	mov BYTE PTR [r9+6], r10b
	mov BYTE PTR [r9+7], r10b
	mov BYTE PTR [r9+8], r10b
	mov BYTE PTR [r9+9], r10b
	mov BYTE PTR [r9+10], r10b
	mov BYTE PTR [r9+11], r10b
	mov BYTE PTR [r9+12], r10b
	mov BYTE PTR [r9+13], r10b
	mov BYTE PTR [r9+14], r10b
	mov BYTE PTR [r9+15], r10b
	mov BYTE PTR [r9+16], r10b
	mov BYTE PTR [r9+17], r10b
	mov BYTE PTR [r9+18], r10b
	mov BYTE PTR [r9+19], r10b
	mov BYTE PTR [r9+20], r10b
	mov BYTE PTR [r9+21], r10b
	mov BYTE PTR [r9+22], r10b
	mov BYTE PTR [r9+23], r10b
	mov BYTE PTR [r9+24], r10b
	mov BYTE PTR [r9+25], r10b
	mov BYTE PTR [r9+26], r10b
	mov BYTE PTR [r9+27], r10b
	mov BYTE PTR [r9+28], r10b
	mov BYTE PTR [r9+29], r10b
	mov BYTE PTR [r9+30], r10b
	mov BYTE PTR [r9+31], r10b
	mov BYTE PTR [r9+32], r10b
	mov BYTE PTR [r9+33], r10b
	mov BYTE PTR [r9+34], r10b
	mov BYTE PTR [r9+35], r10b
	mov BYTE PTR [r9+36], r10b
	mov BYTE PTR [r9+37], r10b
	mov BYTE PTR [r9+38], r10b
	mov BYTE PTR [r9+39], r10b
	mov BYTE PTR [r9+40], r10b
	mov BYTE PTR [r9+41], r10b
	mov BYTE PTR [r9+42], r10b
	mov BYTE PTR [r9+43], r10b
	mov BYTE PTR [r9+44], r10b
	mov BYTE PTR [r9+45], r10b
	mov BYTE PTR [r9+46], r10b
	mov BYTE PTR [r9+47], r10b
	mov BYTE PTR [r9+48], r10b
	mov BYTE PTR [r9+49], r10b
	mov BYTE PTR [r9+50], r10b
	mov BYTE PTR [r9+51], r10b
	mov BYTE PTR [r9+52], r10b
	mov BYTE PTR [r9+53], r10b
	mov BYTE PTR [r9+54], r10b
	mov BYTE PTR [r9+55], r10b
	mov BYTE PTR [r9+56], r10b
	mov BYTE PTR [r9+57], r10b
	mov BYTE PTR [r9+58], r10b
	mov BYTE PTR [r9+59], r10b
	mov BYTE PTR [r9+60], r10b
	mov BYTE PTR [r9+61], r10b
	mov BYTE PTR [r9+62], r10b
	mov BYTE PTR [r9+63], r10b
	mov BYTE PTR [r9+64], r10b
	mov BYTE PTR [r9+65], r10b
	mov BYTE PTR [r9+66], r10b
	mov BYTE PTR [r9+67], r10b
	mov BYTE PTR [r9+68], r10b
	mov BYTE PTR [r9+69], r10b
	mov BYTE PTR [r9+70], r10b
	mov BYTE PTR [r9+71], r10b
	mov r11, r9
	add r11, 66
	sub r11, rdx
	test rdx, rdx
	je 22f
23:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 23b
22:
	movzx r10d, BYTE PTR [r9]
	movzx r11d, BYTE PTR [r9+1]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9], r10b
	movzx r10d, BYTE PTR [r9+1]
	movzx r11d, BYTE PTR [r9+2]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+1], r10b
	movzx r10d, BYTE PTR [r9+2]
	movzx r11d, BYTE PTR [r9+3]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+2], r10b
	movzx r10d, BYTE PTR [r9+3]
	movzx r11d, BYTE PTR [r9+4]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+3], r10b
	movzx r10d, BYTE PTR [r9+4]
	movzx r11d, BYTE PTR [r9+5]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+4], r10b
	movzx r10d, BYTE PTR [r9+5]
	movzx r11d, BYTE PTR [r9+6]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+5], r10b
	movzx r10d, BYTE PTR [r9+6]
	movzx r11d, BYTE PTR [r9+7]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+6], r10b
	movzx r10d, BYTE PTR [r9+7]
	movzx r11d, BYTE PTR [r9+8]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+7], r10b
	movzx r10d, BYTE PTR [r9+8]
	movzx r11d, BYTE PTR [r9+9]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+8], r10b
	movzx r10d, BYTE PTR [r9+9]
	movzx r11d, BYTE PTR [r9+10]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+9], r10b
	movzx r10d, BYTE PTR [r9+10]
	movzx r11d, BYTE PTR [r9+11]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+10], r10b
	movzx r10d, BYTE PTR [r9+11]
	movzx r11d, BYTE PTR [r9+12]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+11], r10b
	movzx r10d, BYTE PTR [r9+12]
	movzx r11d, BYTE PTR [r9+13]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+12], r10b
	movzx r10d, BYTE PTR [r9+13]
	movzx r11d, BYTE PTR [r9+14]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+13], r10b
	movzx r10d, BYTE PTR [r9+14]
	movzx r11d, BYTE PTR [r9+15]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+14], r10b
	movzx r10d, BYTE PTR [r9+15]
	movzx r11d, BYTE PTR [r9+16]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+15], r10b
	movzx r10d, BYTE PTR [r9+16]
	movzx r11d, BYTE PTR [r9+17]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+16], r10b
	movzx r10d, BYTE PTR [r9+17]
	movzx r11d, BYTE PTR [r9+18]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+17], r10b
	movzx r10d, BYTE PTR [r9+18]
	movzx r11d, BYTE PTR [r9+19]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+18], r10b
	movzx r10d, BYTE PTR [r9+19]
	movzx r11d, BYTE PTR [r9+20]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+19], r10b
	movzx r10d, BYTE PTR [r9+20]
	movzx r11d, BYTE PTR [r9+21]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+20], r10b
	movzx r10d, BYTE PTR [r9+21]
	movzx r11d, BYTE PTR [r9+22]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+21], r10b
	movzx r10d, BYTE PTR [r9+22]
	movzx r11d, BYTE PTR [r9+23]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+22], r10b
	movzx r10d, BYTE PTR [r9+23]
	movzx r11d, BYTE PTR [r9+24]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+23], r10b
	movzx r10d, BYTE PTR [r9+24]
	movzx r11d, BYTE PTR [r9+25]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+24], r10b
	movzx r10d, BYTE PTR [r9+25]
	movzx r11d, BYTE PTR [r9+26]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+25], r10b
	movzx r10d, BYTE PTR [r9+26]
	movzx r11d, BYTE PTR [r9+27]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+26], r10b
	movzx r10d, BYTE PTR [r9+27]
	movzx r11d, BYTE PTR [r9+28]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+27], r10b
	movzx r10d, BYTE PTR [r9+28]
	movzx r11d, BYTE PTR [r9+29]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+28], r10b
	movzx r10d, BYTE PTR [r9+29]
	movzx r11d, BYTE PTR [r9+30]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+29], r10b
	movzx r10d, BYTE PTR [r9+30]
	movzx r11d, BYTE PTR [r9+31]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+30], r10b
	movzx r10d, BYTE PTR [r9+31]
	movzx r11d, BYTE PTR [r9+32]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+31], r10b
	movzx r10d, BYTE PTR [r9+32]
	movzx r11d, BYTE PTR [r9+33]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+32], r10b
	movzx r10d, BYTE PTR [r9+33]
	movzx r11d, BYTE PTR [r9+34]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+33], r10b
	movzx r10d, BYTE PTR [r9+34]
	movzx r11d, BYTE PTR [r9+35]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+34], r10b
	movzx r10d, BYTE PTR [r9+35]
	movzx r11d, BYTE PTR [r9+36]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+35], r10b
	movzx r10d, BYTE PTR [r9+36]
	movzx r11d, BYTE PTR [r9+37]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+36], r10b
	movzx r10d, BYTE PTR [r9+37]
	movzx r11d, BYTE PTR [r9+38]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+37], r10b
	movzx r10d, BYTE PTR [r9+38]
	movzx r11d, BYTE PTR [r9+39]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+38], r10b
	movzx r10d, BYTE PTR [r9+39]
	movzx r11d, BYTE PTR [r9+40]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+39], r10b
	movzx r10d, BYTE PTR [r9+40]
	movzx r11d, BYTE PTR [r9+41]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+40], r10b
	movzx r10d, BYTE PTR [r9+41]
	movzx r11d, BYTE PTR [r9+42]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+41], r10b
	movzx r10d, BYTE PTR [r9+42]
	movzx r11d, BYTE PTR [r9+43]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+42], r10b
	movzx r10d, BYTE PTR [r9+43]
	movzx r11d, BYTE PTR [r9+44]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+43], r10b
	movzx r10d, BYTE PTR [r9+44]
	movzx r11d, BYTE PTR [r9+45]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+44], r10b
	movzx r10d, BYTE PTR [r9+45]
	movzx r11d, BYTE PTR [r9+46]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+45], r10b
	movzx r10d, BYTE PTR [r9+46]
	movzx r11d, BYTE PTR [r9+47]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+46], r10b
	movzx r10d, BYTE PTR [r9+47]
	movzx r11d, BYTE PTR [r9+48]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+47], r10b
	movzx r10d, BYTE PTR [r9+48]
	movzx r11d, BYTE PTR [r9+49]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+48], r10b
	movzx r10d, BYTE PTR [r9+49]
	movzx r11d, BYTE PTR [r9+50]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+49], r10b
	movzx r10d, BYTE PTR [r9+50]
	movzx r11d, BYTE PTR [r9+51]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+50], r10b
	movzx r10d, BYTE PTR [r9+51]
	movzx r11d, BYTE PTR [r9+52]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+51], r10b
	movzx r10d, BYTE PTR [r9+52]
	movzx r11d, BYTE PTR [r9+53]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+52], r10b
	movzx r10d, BYTE PTR [r9+53]
	movzx r11d, BYTE PTR [r9+54]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+53], r10b
	movzx r10d, BYTE PTR [r9+54]
	movzx r11d, BYTE PTR [r9+55]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+54], r10b
	movzx r10d, BYTE PTR [r9+55]
	movzx r11d, BYTE PTR [r9+56]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+55], r10b
	movzx r10d, BYTE PTR [r9+56]
	movzx r11d, BYTE PTR [r9+57]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+56], r10b
	movzx r10d, BYTE PTR [r9+57]
	movzx r11d, BYTE PTR [r9+58]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+57], r10b
	movzx r10d, BYTE PTR [r9+58]
	movzx r11d, BYTE PTR [r9+59]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+58], r10b
	movzx r10d, BYTE PTR [r9+59]
	movzx r11d, BYTE PTR [r9+60]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+59], r10b
	movzx r10d, BYTE PTR [r9+60]
	movzx r11d, BYTE PTR [r9+61]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+60], r10b
	movzx r10d, BYTE PTR [r9+61]
	movzx r11d, BYTE PTR [r9+62]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+61], r10b
	movzx r10d, BYTE PTR [r9+62]
	movzx r11d, BYTE PTR [r9+63]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+62], r10b
	movzx r10d, BYTE PTR [r9+63]
	movzx r11d, BYTE PTR [r9+64]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+63], r10b
	movzx r10d, BYTE PTR [r9+64]
	movzx r11d, BYTE PTR [r9+65]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+64], r10b
	movzx r10d, BYTE PTR [r9+65]
	movzx r11d, BYTE PTR [r9+66]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+65], r10b
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 66
	mov rdx, rdi
	add rdx, 1
	call {vg_p521_setup_d}
	mov rax, QWORD PTR [r10+58]
	bswap rax
	mov QWORD PTR [rdi+2224], rax
	mov rax, QWORD PTR [r10+50]
	bswap rax
	mov QWORD PTR [rdi+2232], rax
	mov rax, QWORD PTR [r10+42]
	bswap rax
	mov QWORD PTR [rdi+2240], rax
	mov rax, QWORD PTR [r10+34]
	bswap rax
	mov QWORD PTR [rdi+2248], rax
	mov rax, QWORD PTR [r10+26]
	bswap rax
	mov QWORD PTR [rdi+2256], rax
	mov rax, QWORD PTR [r10+18]
	bswap rax
	mov QWORD PTR [rdi+2264], rax
	mov rax, QWORD PTR [r10+10]
	bswap rax
	mov QWORD PTR [rdi+2272], rax
	mov rax, QWORD PTR [r10+2]
	bswap rax
	mov QWORD PTR [rdi+2280], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+2288], rax
	call {vg_p521_peer}
	call {vg_p521_check_point}
	mov rdx, QWORD PTR [rdi+2296]
	sub rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2304]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2312]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2320]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2328]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2336]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2344]
	sbb rdx, QWORD PTR [rdi+184]
	mov rdx, QWORD PTR [rdi+2352]
	sbb rdx, QWORD PTR [rdi+192]
	mov rdx, QWORD PTR [rdi+2360]
	sbb rdx, QWORD PTR [rdi+200]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+2296]
	or rdx, QWORD PTR [rdi+2304]
	or rdx, QWORD PTR [rdi+2312]
	or rdx, QWORD PTR [rdi+2320]
	or rdx, QWORD PTR [rdi+2328]
	or rdx, QWORD PTR [rdi+2336]
	or rdx, QWORD PTR [rdi+2344]
	or rdx, QWORD PTR [rdi+2352]
	or rdx, QWORD PTR [rdi+2360]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov rdx, QWORD PTR [rdi+2224]
	sub rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2232]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2240]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2248]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2256]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2264]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2272]
	sbb rdx, QWORD PTR [rdi+184]
	mov rdx, QWORD PTR [rdi+2280]
	sbb rdx, QWORD PTR [rdi+192]
	mov rdx, QWORD PTR [rdi+2288]
	sbb rdx, QWORD PTR [rdi+200]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+2224]
	or rdx, QWORD PTR [rdi+2232]
	or rdx, QWORD PTR [rdi+2240]
	or rdx, QWORD PTR [rdi+2248]
	or rdx, QWORD PTR [rdi+2256]
	or rdx, QWORD PTR [rdi+2264]
	or rdx, QWORD PTR [rdi+2272]
	or rdx, QWORD PTR [rdi+2280]
	or rdx, QWORD PTR [rdi+2288]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov r12, rsi
	mov esi, 2728
	mov edx, 2224
	mov ecx, 784
	call {vg_p521_mul_mod_n}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+160]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+168]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+2728]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+2736]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+2744]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+2752]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+2760]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+2768]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+2776]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+2784]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+2792]
	mov QWORD PTR [rdi+1424], rax
	movabs rax, 2103001588584519111
	mov QWORD PTR [rdi+4024], rax
	movabs rax, 4185764464993146949
	mov QWORD PTR [rdi+2224], rax
	movabs rax, -5021947663285952473
	mov QWORD PTR [rdi+2232], rax
	movabs rax, -1621275893718385203
	mov QWORD PTR [rdi+2240], rax
	movabs rax, -1417377165607420463
	mov QWORD PTR [rdi+2248], rax
	movabs rax, 3232461819851969665
	mov QWORD PTR [rdi+2256], rax
	movabs rax, 4531758017202235944
	mov QWORD PTR [rdi+2264], rax
	movabs rax, 8212009841636504142
	mov QWORD PTR [rdi+2272], rax
	movabs rax, 4460392799855295403
	mov QWORD PTR [rdi+2280], rax
	mov eax, 299
	mov QWORD PTR [rdi+2288], rax
	call {vg_inv9}
	mov r12, rsi
	mov esi, 2944
	mov edx, 2368
	mov ecx, 784
	call {vg_p521_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2872
	mov edx, 2296
	mov ecx, 784
	call {vg_p521_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 3016
	mov edx, 2944
	mov ecx, 2152
	call {vg_p521_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 3088
	mov edx, 2872
	mov ecx, 2152
	call {vg_p521_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2512
	mov edx, 3016
	mov ecx, 352
	call {vg_p521_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2584
	mov edx, 3088
	mov ecx, 352
	call {vg_p521_mul_mod_n}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+2512]
	mov r9, QWORD PTR [rdi+2520]
	mov r10, QWORD PTR [rdi+2528]
	mov r11, QWORD PTR [rdi+2536]
	mov r12, QWORD PTR [rdi+2544]
	mov r13, QWORD PTR [rdi+2552]
	mov r14, QWORD PTR [rdi+2560]
	mov r15, QWORD PTR [rdi+2568]
	mov rbp, QWORD PTR [rdi+2576]
	xor esi, esi
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+3304], rax
	mov QWORD PTR [rdi+3312], rax
	mov QWORD PTR [rdi+3320], rax
	mov QWORD PTR [rdi+3328], rax
	mov QWORD PTR [rdi+3336], rax
	mov QWORD PTR [rdi+3344], rax
	mov QWORD PTR [rdi+3352], rax
	mov QWORD PTR [rdi+3360], rax
	mov QWORD PTR [rdi+3368], rax
	mov QWORD PTR [rdi+3376], rax
	mov QWORD PTR [rdi+3384], rax
	mov QWORD PTR [rdi+3392], rax
	mov QWORD PTR [rdi+3400], rax
	mov QWORD PTR [rdi+3408], rax
	mov QWORD PTR [rdi+3416], rax
	mov QWORD PTR [rdi+3424], rax
	mov QWORD PTR [rdi+3432], rax
	mov QWORD PTR [rdi+3440], rax
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3456], rax
	mov QWORD PTR [rdi+3464], rax
	mov QWORD PTR [rdi+3472], rax
	mov QWORD PTR [rdi+3480], rax
	mov QWORD PTR [rdi+3488], rax
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov QWORD PTR [rdi+3520], rax
	mov QWORD PTR [rdi+3528], rax
	mov QWORD PTR [rdi+3536], rax
	mov QWORD PTR [rdi+3544], rax
	mov QWORD PTR [rdi+3552], rax
	mov QWORD PTR [rdi+3560], rax
	mov QWORD PTR [rdi+3568], rax
	mov QWORD PTR [rdi+3576], rax
	mov QWORD PTR [rdi+3584], rax
	mov QWORD PTR [rdi+3592], rax
	mov QWORD PTR [rdi+3600], rax
	mov QWORD PTR [rdi+3608], rax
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
	mov QWORD PTR [rdi+3776], rax
	mov QWORD PTR [rdi+3784], rax
	mov QWORD PTR [rdi+3792], rax
	mov QWORD PTR [rdi+3800], rax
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
24:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 25f
	mov rcx, r8
	and rcx, 127
	cmp rcx, 64
	jb 27f
	sub rcx, 128
27:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	sbb r15, rdx
	sbb rbp, rdx
	sbb rsi, rdx
	mov BYTE PTR [rdi+rbx*1+3304], cl
	shr r8, 7
	mov rax, r9
	shl rax, 57
	or r8, rax
	shr r9, 7
	mov rax, r10
	shl rax, 57
	or r9, rax
	shr r10, 7
	mov rax, r11
	shl rax, 57
	or r10, rax
	shr r11, 7
	mov rax, r12
	shl rax, 57
	or r11, rax
	shr r12, 7
	mov rax, r13
	shl rax, 57
	or r12, rax
	shr r13, 7
	mov rax, r14
	shl rax, 57
	or r13, rax
	shr r14, 7
	mov rax, r15
	shl rax, 57
	or r14, rax
	shr r15, 7
	mov rax, rbp
	shl rax, 57
	or r15, rax
	shr rbp, 7
	mov rax, rsi
	shl rax, 57
	or rbp, rax
	shr rsi, 7
	add rbx, 7
	jmp 26f
25:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	mov rax, r15
	shl rax, 63
	or r14, rax
	shr r15, 1
	mov rax, rbp
	shl rax, 63
	or r15, rax
	shr rbp, 1
	mov rax, rsi
	shl rax, 63
	or rbp, rax
	shr rsi, 1
	add rbx, 1
26:
	cmp rbx, 577
	jb 24b
	mov r8, QWORD PTR [rdi+2584]
	mov r9, QWORD PTR [rdi+2592]
	mov r10, QWORD PTR [rdi+2600]
	mov r11, QWORD PTR [rdi+2608]
	mov r12, QWORD PTR [rdi+2616]
	mov r13, QWORD PTR [rdi+2624]
	mov r14, QWORD PTR [rdi+2632]
	mov r15, QWORD PTR [rdi+2640]
	mov rbp, QWORD PTR [rdi+2648]
	xor esi, esi
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+5320], rax
	mov QWORD PTR [rdi+5328], rax
	mov QWORD PTR [rdi+5336], rax
	mov QWORD PTR [rdi+5344], rax
	mov QWORD PTR [rdi+5352], rax
	mov QWORD PTR [rdi+5360], rax
	mov QWORD PTR [rdi+5368], rax
	mov QWORD PTR [rdi+5376], rax
	mov QWORD PTR [rdi+5384], rax
	mov QWORD PTR [rdi+5392], rax
	mov QWORD PTR [rdi+5400], rax
	mov QWORD PTR [rdi+5408], rax
	mov QWORD PTR [rdi+5416], rax
	mov QWORD PTR [rdi+5424], rax
	mov QWORD PTR [rdi+5432], rax
	mov QWORD PTR [rdi+5440], rax
	mov QWORD PTR [rdi+5448], rax
	mov QWORD PTR [rdi+5456], rax
	mov QWORD PTR [rdi+5464], rax
	mov QWORD PTR [rdi+5472], rax
	mov QWORD PTR [rdi+5480], rax
	mov QWORD PTR [rdi+5488], rax
	mov QWORD PTR [rdi+5496], rax
	mov QWORD PTR [rdi+5504], rax
	mov QWORD PTR [rdi+5512], rax
	mov QWORD PTR [rdi+5520], rax
	mov QWORD PTR [rdi+5528], rax
	mov QWORD PTR [rdi+5536], rax
	mov QWORD PTR [rdi+5544], rax
	mov QWORD PTR [rdi+5552], rax
	mov QWORD PTR [rdi+5560], rax
	mov QWORD PTR [rdi+5568], rax
	mov QWORD PTR [rdi+5576], rax
	mov QWORD PTR [rdi+5584], rax
	mov QWORD PTR [rdi+5592], rax
	mov QWORD PTR [rdi+5600], rax
	mov QWORD PTR [rdi+5608], rax
	mov QWORD PTR [rdi+5616], rax
	mov QWORD PTR [rdi+5624], rax
	mov QWORD PTR [rdi+5632], rax
	mov QWORD PTR [rdi+5640], rax
	mov QWORD PTR [rdi+5648], rax
	mov QWORD PTR [rdi+5656], rax
	mov QWORD PTR [rdi+5664], rax
	mov QWORD PTR [rdi+5672], rax
	mov QWORD PTR [rdi+5680], rax
	mov QWORD PTR [rdi+5688], rax
	mov QWORD PTR [rdi+5696], rax
	mov QWORD PTR [rdi+5704], rax
	mov QWORD PTR [rdi+5712], rax
	mov QWORD PTR [rdi+5720], rax
	mov QWORD PTR [rdi+5728], rax
	mov QWORD PTR [rdi+5736], rax
	mov QWORD PTR [rdi+5744], rax
	mov QWORD PTR [rdi+5752], rax
	mov QWORD PTR [rdi+5760], rax
	mov QWORD PTR [rdi+5768], rax
	mov QWORD PTR [rdi+5776], rax
	mov QWORD PTR [rdi+5784], rax
	mov QWORD PTR [rdi+5792], rax
	mov QWORD PTR [rdi+5800], rax
	mov QWORD PTR [rdi+5808], rax
	mov QWORD PTR [rdi+5816], rax
	mov QWORD PTR [rdi+5824], rax
	mov QWORD PTR [rdi+5832], rax
	mov QWORD PTR [rdi+5840], rax
	mov QWORD PTR [rdi+5848], rax
	mov QWORD PTR [rdi+5856], rax
	mov QWORD PTR [rdi+5864], rax
	mov QWORD PTR [rdi+5872], rax
	mov QWORD PTR [rdi+5880], rax
	mov QWORD PTR [rdi+5888], rax
	mov QWORD PTR [rdi+5896], rax
28:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 29f
	mov rcx, r8
	and rcx, 31
	cmp rcx, 16
	jb 211f
	sub rcx, 32
211:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	sbb r15, rdx
	sbb rbp, rdx
	sbb rsi, rdx
	mov BYTE PTR [rdi+rbx*1+5320], cl
	shr r8, 5
	mov rax, r9
	shl rax, 59
	or r8, rax
	shr r9, 5
	mov rax, r10
	shl rax, 59
	or r9, rax
	shr r10, 5
	mov rax, r11
	shl rax, 59
	or r10, rax
	shr r11, 5
	mov rax, r12
	shl rax, 59
	or r11, rax
	shr r12, 5
	mov rax, r13
	shl rax, 59
	or r12, rax
	shr r13, 5
	mov rax, r14
	shl rax, 59
	or r13, rax
	shr r14, 5
	mov rax, r15
	shl rax, 59
	or r14, rax
	shr r15, 5
	mov rax, rbp
	shl rax, 59
	or r15, rax
	shr rbp, 5
	mov rax, rsi
	shl rax, 59
	or rbp, rax
	shr rsi, 5
	add rbx, 5
	jmp 210f
29:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	mov rax, r15
	shl rax, 63
	or r14, rax
	shr r15, 1
	mov rax, rbp
	shl rax, 63
	or r15, rax
	shr rbp, 1
	mov rax, rsi
	shl rax, 63
	or rbp, rax
	shr rsi, 1
	add rbx, 1
210:
	cmp rbx, 577
	jb 28b
	mov r12, rsi
	mov esi, 1720
	mov edx, 424
	mov ecx, 424
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 3160
	mov ecx, 3160
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	mov r12, rsi
	mov esi, 1864
	mov edx, 2800
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 2800
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -1080
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 216
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 2800
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -1080
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 6120
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 7840
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 7840
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 5904
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 7840
	add rdi, 7840
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -5904
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	mov r12, rsi
	mov esi, 7984
	mov edx, 3160
	mov ecx, 424
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 7984
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 7984
	mov r12, rsi
	mov esi, 7840
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 7840
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -5976
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 5976
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 7840
	add rdi, 7840
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -5976
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 5976
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 7840
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 5976
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 7912
	mov r12, rsi
	mov esi, 7912
	mov edx, 1936
	mov ecx, 7912
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1792
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 7912
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -6120
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 6120
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 7912
	mov rax, QWORD PTR [rdi+2800]
	mov QWORD PTR [rdi+6112], rax
	mov rax, QWORD PTR [rdi+2808]
	mov QWORD PTR [rdi+6120], rax
	mov rax, QWORD PTR [rdi+2816]
	mov QWORD PTR [rdi+6128], rax
	mov rax, QWORD PTR [rdi+2824]
	mov QWORD PTR [rdi+6136], rax
	mov rax, QWORD PTR [rdi+2832]
	mov QWORD PTR [rdi+6144], rax
	mov rax, QWORD PTR [rdi+2840]
	mov QWORD PTR [rdi+6152], rax
	mov rax, QWORD PTR [rdi+2848]
	mov QWORD PTR [rdi+6160], rax
	mov rax, QWORD PTR [rdi+2856]
	mov QWORD PTR [rdi+6168], rax
	mov rax, QWORD PTR [rdi+2864]
	mov QWORD PTR [rdi+6176], rax
	mov rax, QWORD PTR [rdi+3160]
	mov QWORD PTR [rdi+6184], rax
	mov rax, QWORD PTR [rdi+3168]
	mov QWORD PTR [rdi+6192], rax
	mov rax, QWORD PTR [rdi+3176]
	mov QWORD PTR [rdi+6200], rax
	mov rax, QWORD PTR [rdi+3184]
	mov QWORD PTR [rdi+6208], rax
	mov rax, QWORD PTR [rdi+3192]
	mov QWORD PTR [rdi+6216], rax
	mov rax, QWORD PTR [rdi+3200]
	mov QWORD PTR [rdi+6224], rax
	mov rax, QWORD PTR [rdi+3208]
	mov QWORD PTR [rdi+6232], rax
	mov rax, QWORD PTR [rdi+3216]
	mov QWORD PTR [rdi+6240], rax
	mov rax, QWORD PTR [rdi+3224]
	mov QWORD PTR [rdi+6248], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [rdi+6256], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [rdi+6264], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [rdi+6272], rax
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [rdi+6280], rax
	mov rax, QWORD PTR [rdi+456]
	mov QWORD PTR [rdi+6288], rax
	mov rax, QWORD PTR [rdi+464]
	mov QWORD PTR [rdi+6296], rax
	mov rax, QWORD PTR [rdi+472]
	mov QWORD PTR [rdi+6304], rax
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [rdi+6312], rax
	mov rax, QWORD PTR [rdi+488]
	mov QWORD PTR [rdi+6320], rax
	mov rax, QWORD PTR [rdi+2800]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+2808]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+2816]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+2824]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+2832]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+2840]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+2848]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+2856]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+2864]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+3160]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+3168]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+3176]
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+3184]
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+3192]
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+3200]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+3208]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+3216]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+3224]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [rdi+456]
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+464]
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+472]
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [rdi+488]
	mov QWORD PTR [rdi+1280], rax
	mov ebx, 1
212:
	mov rdx, QWORD PTR [rdi+1216]
	or rdx, QWORD PTR [rdi+1224]
	or rdx, QWORD PTR [rdi+1232]
	or rdx, QWORD PTR [rdi+1240]
	or rdx, QWORD PTR [rdi+1248]
	or rdx, QWORD PTR [rdi+1256]
	or rdx, QWORD PTR [rdi+1264]
	or rdx, QWORD PTR [rdi+1272]
	or rdx, QWORD PTR [rdi+1280]
	test rdx, rdx
	je 213f
	mov rdx, QWORD PTR [rdi+7984]
	or rdx, QWORD PTR [rdi+7992]
	or rdx, QWORD PTR [rdi+8000]
	or rdx, QWORD PTR [rdi+8008]
	or rdx, QWORD PTR [rdi+8016]
	or rdx, QWORD PTR [rdi+8024]
	or rdx, QWORD PTR [rdi+8032]
	or rdx, QWORD PTR [rdi+8040]
	or rdx, QWORD PTR [rdi+8048]
	test rdx, rdx
	je 215f
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 7984
	mov ecx, 7984
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1072
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1936
	mov edx, 7840
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2008
	mov edx, 1144
	mov ecx, 7984
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 7912
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 2080
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 2080
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2080
	mov rdx, QWORD PTR [rdi+1936]
	or rdx, QWORD PTR [rdi+1944]
	or rdx, QWORD PTR [rdi+1952]
	or rdx, QWORD PTR [rdi+1960]
	or rdx, QWORD PTR [rdi+1968]
	or rdx, QWORD PTR [rdi+1976]
	or rdx, QWORD PTR [rdi+1984]
	or rdx, QWORD PTR [rdi+1992]
	or rdx, QWORD PTR [rdi+2000]
	test rdx, rdx
	je 217f
	mov r12, rsi
	mov esi, 1720
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1720
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1864
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1288
	mov edx, 2080
	mov ecx, 2080
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1360
	mov edx, 2080
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -648
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1432
	mov edx, 1216
	mov ecx, 7984
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1432
	mov edx, 1432
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	jmp 218f
217:
	mov rdx, QWORD PTR [rdi+2080]
	or rdx, QWORD PTR [rdi+2088]
	or rdx, QWORD PTR [rdi+2096]
	or rdx, QWORD PTR [rdi+2104]
	or rdx, QWORD PTR [rdi+2112]
	or rdx, QWORD PTR [rdi+2120]
	or rdx, QWORD PTR [rdi+2128]
	or rdx, QWORD PTR [rdi+2136]
	or rdx, QWORD PTR [rdi+2144]
	test rdx, rdx
	je 219f
	xor eax, eax
	mov QWORD PTR [rdi+1288], rax
	mov QWORD PTR [rdi+1296], rax
	mov QWORD PTR [rdi+1304], rax
	mov QWORD PTR [rdi+1312], rax
	mov QWORD PTR [rdi+1320], rax
	mov QWORD PTR [rdi+1328], rax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov QWORD PTR [rdi+1352], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+1360], rax
	xor eax, eax
	mov QWORD PTR [rdi+1368], rax
	mov QWORD PTR [rdi+1376], rax
	mov QWORD PTR [rdi+1384], rax
	mov QWORD PTR [rdi+1392], rax
	mov QWORD PTR [rdi+1400], rax
	mov QWORD PTR [rdi+1408], rax
	mov QWORD PTR [rdi+1416], rax
	mov QWORD PTR [rdi+1424], rax
	xor eax, eax
	mov QWORD PTR [rdi+1432], rax
	mov QWORD PTR [rdi+1440], rax
	mov QWORD PTR [rdi+1448], rax
	mov QWORD PTR [rdi+1456], rax
	mov QWORD PTR [rdi+1464], rax
	mov QWORD PTR [rdi+1472], rax
	mov QWORD PTR [rdi+1480], rax
	mov QWORD PTR [rdi+1488], rax
	mov QWORD PTR [rdi+1496], rax
	jmp 220f
219:
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1144
	mov ecx, 1144
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	mov r12, rsi
	mov esi, 1864
	mov edx, 1072
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 216
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -432
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, -648
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	mov r12, rsi
	mov esi, 1432
	mov edx, 1144
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	mov r12, rsi
	mov esi, 1288
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1360
	mov edx, 1936
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1792
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 432
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -432
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
220:
218:
	jmp 216f
215:
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1168]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1176]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1184]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1192]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1200]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1208]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1496], rax
216:
	jmp 214f
213:
	mov rax, QWORD PTR [rdi+7840]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+7848]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+7856]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+7864]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+7872]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+7880]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+7888]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+7896]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+7904]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+7912]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7920]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7928]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+8032]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+8040]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+8048]
	mov QWORD PTR [rdi+1496], rax
214:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+1280], rax
	mov rax, rbx
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1072]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1088]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1104]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1120]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1136]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1152]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+1168]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+1184]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+1200]
	movdqu XMMWORD PTR [rdx+128], xmm8
	movdqu xmm9, XMMWORD PTR [rdi+1216]
	movdqu XMMWORD PTR [rdx+144], xmm9
	movdqu xmm10, XMMWORD PTR [rdi+1232]
	movdqu XMMWORD PTR [rdx+160], xmm10
	movdqu xmm11, XMMWORD PTR [rdi+1248]
	movdqu XMMWORD PTR [rdx+176], xmm11
	movdqu xmm12, XMMWORD PTR [rdi+1264]
	movdqu XMMWORD PTR [rdx+192], xmm12
	movdqu xmm13, XMMWORD PTR [rdi+1272]
	movdqu XMMWORD PTR [rdx+200], xmm13
	add rbx, 1
	cmp rbx, 8
	jb 212b
	xor ebx, ebx
	mov rax, rbx
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+144]
	movdqu XMMWORD PTR [rdi+1648], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+160]
	movdqu XMMWORD PTR [rdi+1664], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+176]
	movdqu XMMWORD PTR [rdi+1680], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+192]
	movdqu XMMWORD PTR [rdi+1696], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+200]
	movdqu XMMWORD PTR [rdi+1704], xmm4
	mov r12, rsi
	mov esi, 1504
	mov edx, 1648
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1576
	mov edx, 1504
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1504]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1520]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1536]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1552]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1568]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1584]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+1600]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+1616]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+1632]
	movdqu XMMWORD PTR [rdx+128], xmm8
	add rbx, 1
	cmp rbx, 8
	mov rax, rbx
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+144]
	movdqu XMMWORD PTR [rdi+1648], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+160]
	movdqu XMMWORD PTR [rdi+1664], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+176]
	movdqu XMMWORD PTR [rdi+1680], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+192]
	movdqu XMMWORD PTR [rdi+1696], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+200]
	movdqu XMMWORD PTR [rdi+1704], xmm4
	mov r12, rsi
	mov esi, 1504
	mov edx, 1648
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1576
	mov edx, 1504
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1504]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1520]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1536]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1552]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1568]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1584]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+1600]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+1616]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+1632]
	movdqu XMMWORD PTR [rdx+128], xmm8
	add rbx, 1
	cmp rbx, 8
	mov rax, rbx
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+144]
	movdqu XMMWORD PTR [rdi+1648], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+160]
	movdqu XMMWORD PTR [rdi+1664], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+176]
	movdqu XMMWORD PTR [rdi+1680], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+192]
	movdqu XMMWORD PTR [rdi+1696], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+200]
	movdqu XMMWORD PTR [rdi+1704], xmm4
	mov r12, rsi
	mov esi, 1504
	mov edx, 1648
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1576
	mov edx, 1504
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1504]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1520]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1536]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1552]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1568]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1584]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+1600]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+1616]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+1632]
	movdqu XMMWORD PTR [rdx+128], xmm8
	add rbx, 1
	cmp rbx, 8
	mov rax, rbx
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+144]
	movdqu XMMWORD PTR [rdi+1648], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+160]
	movdqu XMMWORD PTR [rdi+1664], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+176]
	movdqu XMMWORD PTR [rdi+1680], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+192]
	movdqu XMMWORD PTR [rdi+1696], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+200]
	movdqu XMMWORD PTR [rdi+1704], xmm4
	mov r12, rsi
	mov esi, 1504
	mov edx, 1648
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1576
	mov edx, 1504
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1504]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1520]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1536]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1552]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1568]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1584]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+1600]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+1616]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+1632]
	movdqu XMMWORD PTR [rdx+128], xmm8
	add rbx, 1
	cmp rbx, 8
	mov rax, rbx
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+144]
	movdqu XMMWORD PTR [rdi+1648], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+160]
	movdqu XMMWORD PTR [rdi+1664], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+176]
	movdqu XMMWORD PTR [rdi+1680], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+192]
	movdqu XMMWORD PTR [rdi+1696], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+200]
	movdqu XMMWORD PTR [rdi+1704], xmm4
	mov r12, rsi
	mov esi, 1504
	mov edx, 1648
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1576
	mov edx, 1504
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1504]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1520]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1536]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1552]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1568]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1584]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+1600]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+1616]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+1632]
	movdqu XMMWORD PTR [rdx+128], xmm8
	add rbx, 1
	cmp rbx, 8
	mov rax, rbx
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+144]
	movdqu XMMWORD PTR [rdi+1648], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+160]
	movdqu XMMWORD PTR [rdi+1664], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+176]
	movdqu XMMWORD PTR [rdi+1680], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+192]
	movdqu XMMWORD PTR [rdi+1696], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+200]
	movdqu XMMWORD PTR [rdi+1704], xmm4
	mov r12, rsi
	mov esi, 1504
	mov edx, 1648
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1576
	mov edx, 1504
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1504]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1520]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1536]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1552]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1568]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1584]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+1600]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+1616]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+1632]
	movdqu XMMWORD PTR [rdx+128], xmm8
	add rbx, 1
	cmp rbx, 8
	mov rax, rbx
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+144]
	movdqu XMMWORD PTR [rdi+1648], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+160]
	movdqu XMMWORD PTR [rdi+1664], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+176]
	movdqu XMMWORD PTR [rdi+1680], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+192]
	movdqu XMMWORD PTR [rdi+1696], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+200]
	movdqu XMMWORD PTR [rdi+1704], xmm4
	mov r12, rsi
	mov esi, 1504
	mov edx, 1648
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1576
	mov edx, 1504
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1504]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1520]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1536]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1552]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1568]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1584]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+1600]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+1616]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+1632]
	movdqu XMMWORD PTR [rdx+128], xmm8
	add rbx, 1
	cmp rbx, 8
	mov rax, rbx
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+144]
	movdqu XMMWORD PTR [rdi+1648], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+160]
	movdqu XMMWORD PTR [rdi+1664], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+176]
	movdqu XMMWORD PTR [rdi+1680], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+192]
	movdqu XMMWORD PTR [rdi+1696], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+200]
	movdqu XMMWORD PTR [rdi+1704], xmm4
	mov r12, rsi
	mov esi, 1504
	mov edx, 1648
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1576
	mov edx, 1504
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1504]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1520]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1536]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1552]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1568]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1584]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+1600]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+1616]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+1632]
	movdqu XMMWORD PTR [rdx+128], xmm8
	add rbx, 1
	cmp rbx, 8
	xor eax, eax
	mov QWORD PTR [rdi+1072], rax
	mov QWORD PTR [rdi+1080], rax
	mov QWORD PTR [rdi+1088], rax
	mov QWORD PTR [rdi+1096], rax
	mov QWORD PTR [rdi+1104], rax
	mov QWORD PTR [rdi+1112], rax
	mov QWORD PTR [rdi+1120], rax
	mov QWORD PTR [rdi+1128], rax
	mov QWORD PTR [rdi+1136], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+1144], rax
	xor eax, eax
	mov QWORD PTR [rdi+1152], rax
	mov QWORD PTR [rdi+1160], rax
	mov QWORD PTR [rdi+1168], rax
	mov QWORD PTR [rdi+1176], rax
	mov QWORD PTR [rdi+1184], rax
	mov QWORD PTR [rdi+1192], rax
	mov QWORD PTR [rdi+1200], rax
	mov QWORD PTR [rdi+1208], rax
	xor eax, eax
	mov QWORD PTR [rdi+1216], rax
	mov QWORD PTR [rdi+1224], rax
	mov QWORD PTR [rdi+1232], rax
	mov QWORD PTR [rdi+1240], rax
	mov QWORD PTR [rdi+1248], rax
	mov QWORD PTR [rdi+1256], rax
	mov QWORD PTR [rdi+1264], rax
	mov QWORD PTR [rdi+1272], rax
	mov QWORD PTR [rdi+1280], rax
	mov ebx, 522
221:
	sub rbx, 1
	cmp rbx, 521
	je 222f
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1144
	mov ecx, 1144
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	mov r12, rsi
	mov esi, 1864
	mov edx, 1072
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 216
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -432
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, -648
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	mov r12, rsi
	mov esi, 1432
	mov edx, 1144
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	mov r12, rsi
	mov esi, 1288
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1360
	mov edx, 1936
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1792
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 432
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -432
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+1280], rax
222:
	movzx r8d, BYTE PTR [rdi+rbx*1+5320]
	test r8, r8
	je 223f
	cmp r8, 128
	jb 224f
	mov eax, 256
	sub rax, r8
	mov r8, rax
	mov rax, r8
	sub rax, 1
	shr rax, 1
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1504], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1520], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1536], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1552], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1568], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1584], xmm5
	movdqu xmm6, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+1600], xmm6
	movdqu xmm7, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+1616], xmm7
	movdqu xmm8, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+1632], xmm8
	movdqu xmm9, XMMWORD PTR [rdx+144]
	movdqu XMMWORD PTR [rdi+1648], xmm9
	movdqu xmm10, XMMWORD PTR [rdx+160]
	movdqu XMMWORD PTR [rdi+1664], xmm10
	movdqu xmm11, XMMWORD PTR [rdx+176]
	movdqu XMMWORD PTR [rdi+1680], xmm11
	movdqu xmm12, XMMWORD PTR [rdx+192]
	movdqu XMMWORD PTR [rdi+1696], xmm12
	movdqu xmm13, XMMWORD PTR [rdx+200]
	movdqu XMMWORD PTR [rdi+1704], xmm13
	mov rax, r8
	sub rax, 1
	mov ecx, 72
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+5968], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+5984], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+6000], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+6016], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+6032], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+6048], xmm5
	movdqu xmm6, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+6064], xmm6
	movdqu xmm7, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+6080], xmm7
	movdqu xmm8, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+6096], xmm8
	add rdi, 280
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 1296
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1576
	jmp 225f
224:
	mov rax, r8
	sub rax, 1
	shr rax, 1
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1504], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1520], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1536], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1552], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1568], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1584], xmm5
	movdqu xmm6, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+1600], xmm6
	movdqu xmm7, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+1616], xmm7
	movdqu xmm8, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+1632], xmm8
	movdqu xmm9, XMMWORD PTR [rdx+144]
	movdqu XMMWORD PTR [rdi+1648], xmm9
	movdqu xmm10, XMMWORD PTR [rdx+160]
	movdqu XMMWORD PTR [rdi+1664], xmm10
	movdqu xmm11, XMMWORD PTR [rdx+176]
	movdqu XMMWORD PTR [rdi+1680], xmm11
	movdqu xmm12, XMMWORD PTR [rdx+192]
	movdqu XMMWORD PTR [rdi+1696], xmm12
	movdqu xmm13, XMMWORD PTR [rdx+200]
	movdqu XMMWORD PTR [rdi+1704], xmm13
	mov rax, r8
	sub rax, 1
	mov ecx, 72
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+5968], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+5984], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+6000], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+6016], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+6032], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+6048], xmm5
	movdqu xmm6, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+6064], xmm6
	movdqu xmm7, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+6080], xmm7
	movdqu xmm8, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+6096], xmm8
225:
	mov rdx, QWORD PTR [rdi+1216]
	or rdx, QWORD PTR [rdi+1224]
	or rdx, QWORD PTR [rdi+1232]
	or rdx, QWORD PTR [rdi+1240]
	or rdx, QWORD PTR [rdi+1248]
	or rdx, QWORD PTR [rdi+1256]
	or rdx, QWORD PTR [rdi+1264]
	or rdx, QWORD PTR [rdi+1272]
	or rdx, QWORD PTR [rdi+1280]
	test rdx, rdx
	je 226f
	mov rdx, QWORD PTR [rdi+1648]
	or rdx, QWORD PTR [rdi+1656]
	or rdx, QWORD PTR [rdi+1664]
	or rdx, QWORD PTR [rdi+1672]
	or rdx, QWORD PTR [rdi+1680]
	or rdx, QWORD PTR [rdi+1688]
	or rdx, QWORD PTR [rdi+1696]
	or rdx, QWORD PTR [rdi+1704]
	or rdx, QWORD PTR [rdi+1712]
	test rdx, rdx
	je 228f
	mov r12, rsi
	mov esi, 1432
	mov edx, 1216
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1072
	mov ecx, 5968
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1936
	mov edx, 1504
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2008
	mov edx, 1144
	mov ecx, 6040
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 1576
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 2080
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 2080
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2080
	mov rdx, QWORD PTR [rdi+1936]
	or rdx, QWORD PTR [rdi+1944]
	or rdx, QWORD PTR [rdi+1952]
	or rdx, QWORD PTR [rdi+1960]
	or rdx, QWORD PTR [rdi+1968]
	or rdx, QWORD PTR [rdi+1976]
	or rdx, QWORD PTR [rdi+1984]
	or rdx, QWORD PTR [rdi+1992]
	or rdx, QWORD PTR [rdi+2000]
	test rdx, rdx
	je 230f
	mov r12, rsi
	mov esi, 1720
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1720
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1864
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1288
	mov edx, 2080
	mov ecx, 2080
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1360
	mov edx, 2080
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -648
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1432
	mov edx, 1432
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	jmp 231f
230:
	mov rdx, QWORD PTR [rdi+2080]
	or rdx, QWORD PTR [rdi+2088]
	or rdx, QWORD PTR [rdi+2096]
	or rdx, QWORD PTR [rdi+2104]
	or rdx, QWORD PTR [rdi+2112]
	or rdx, QWORD PTR [rdi+2120]
	or rdx, QWORD PTR [rdi+2128]
	or rdx, QWORD PTR [rdi+2136]
	or rdx, QWORD PTR [rdi+2144]
	test rdx, rdx
	je 232f
	xor eax, eax
	mov QWORD PTR [rdi+1288], rax
	mov QWORD PTR [rdi+1296], rax
	mov QWORD PTR [rdi+1304], rax
	mov QWORD PTR [rdi+1312], rax
	mov QWORD PTR [rdi+1320], rax
	mov QWORD PTR [rdi+1328], rax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov QWORD PTR [rdi+1352], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+1360], rax
	xor eax, eax
	mov QWORD PTR [rdi+1368], rax
	mov QWORD PTR [rdi+1376], rax
	mov QWORD PTR [rdi+1384], rax
	mov QWORD PTR [rdi+1392], rax
	mov QWORD PTR [rdi+1400], rax
	mov QWORD PTR [rdi+1408], rax
	mov QWORD PTR [rdi+1416], rax
	mov QWORD PTR [rdi+1424], rax
	xor eax, eax
	mov QWORD PTR [rdi+1432], rax
	mov QWORD PTR [rdi+1440], rax
	mov QWORD PTR [rdi+1448], rax
	mov QWORD PTR [rdi+1456], rax
	mov QWORD PTR [rdi+1464], rax
	mov QWORD PTR [rdi+1472], rax
	mov QWORD PTR [rdi+1480], rax
	mov QWORD PTR [rdi+1488], rax
	mov QWORD PTR [rdi+1496], rax
	jmp 233f
232:
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1144
	mov ecx, 1144
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	mov r12, rsi
	mov esi, 1864
	mov edx, 1072
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 216
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -432
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, -648
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	mov r12, rsi
	mov esi, 1432
	mov edx, 1144
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	mov r12, rsi
	mov esi, 1288
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1360
	mov edx, 1936
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1792
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 432
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -432
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
233:
231:
	jmp 229f
228:
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1168]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1176]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1184]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1192]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1200]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1208]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1496], rax
229:
	jmp 227f
226:
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1600]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1608]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1616]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1624]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1632]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1640]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1648]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1656]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1664]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+1672]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1680]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+1688]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1696]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+1704]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+1712]
	mov QWORD PTR [rdi+1496], rax
227:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+1280], rax
223:
	movzx r8d, BYTE PTR [rdi+rbx*1+3304]
	test r8, r8
	je 234f
	cmp r8, 128
	jb 235f
	mov eax, 256
	sub rax, r8
	mov r8, rax
	mov rax, r8
	sub rax, 1
	mov ecx, 144
	mul rcx
	lea rdx, {VG_P521_COMB}
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1504], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1520], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1536], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1552], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1568], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1584], xmm5
	movdqu xmm6, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+1600], xmm6
	movdqu xmm7, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+1616], xmm7
	movdqu xmm8, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+1632], xmm8
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+1648], rax
	xor eax, eax
	mov QWORD PTR [rdi+1656], rax
	mov QWORD PTR [rdi+1664], rax
	mov QWORD PTR [rdi+1672], rax
	mov QWORD PTR [rdi+1680], rax
	mov QWORD PTR [rdi+1688], rax
	mov QWORD PTR [rdi+1696], rax
	mov QWORD PTR [rdi+1704], rax
	mov QWORD PTR [rdi+1712], rax
	add rdi, 280
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 1296
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1576
	jmp 236f
235:
	mov rax, r8
	sub rax, 1
	mov ecx, 144
	mul rcx
	lea rdx, {VG_P521_COMB}
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1504], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1520], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1536], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1552], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1568], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1584], xmm5
	movdqu xmm6, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+1600], xmm6
	movdqu xmm7, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+1616], xmm7
	movdqu xmm8, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+1632], xmm8
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+1648], rax
	xor eax, eax
	mov QWORD PTR [rdi+1656], rax
	mov QWORD PTR [rdi+1664], rax
	mov QWORD PTR [rdi+1672], rax
	mov QWORD PTR [rdi+1680], rax
	mov QWORD PTR [rdi+1688], rax
	mov QWORD PTR [rdi+1696], rax
	mov QWORD PTR [rdi+1704], rax
	mov QWORD PTR [rdi+1712], rax
236:
	mov rdx, QWORD PTR [rdi+1216]
	or rdx, QWORD PTR [rdi+1224]
	or rdx, QWORD PTR [rdi+1232]
	or rdx, QWORD PTR [rdi+1240]
	or rdx, QWORD PTR [rdi+1248]
	or rdx, QWORD PTR [rdi+1256]
	or rdx, QWORD PTR [rdi+1264]
	or rdx, QWORD PTR [rdi+1272]
	or rdx, QWORD PTR [rdi+1280]
	test rdx, rdx
	je 237f
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+1864], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+1872], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+1880], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+1888], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+1896], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+1904], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+1912], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+1920], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+1928], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+2008], rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+2016], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+2024], rax
	mov rax, QWORD PTR [rdi+1168]
	mov QWORD PTR [rdi+2032], rax
	mov rax, QWORD PTR [rdi+1176]
	mov QWORD PTR [rdi+2040], rax
	mov rax, QWORD PTR [rdi+1184]
	mov QWORD PTR [rdi+2048], rax
	mov rax, QWORD PTR [rdi+1192]
	mov QWORD PTR [rdi+2056], rax
	mov rax, QWORD PTR [rdi+1200]
	mov QWORD PTR [rdi+2064], rax
	mov rax, QWORD PTR [rdi+1208]
	mov QWORD PTR [rdi+2072], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1496], rax
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1936
	mov edx, 1504
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 1576
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 2080
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 2080
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2080
	mov rdx, QWORD PTR [rdi+1936]
	or rdx, QWORD PTR [rdi+1944]
	or rdx, QWORD PTR [rdi+1952]
	or rdx, QWORD PTR [rdi+1960]
	or rdx, QWORD PTR [rdi+1968]
	or rdx, QWORD PTR [rdi+1976]
	or rdx, QWORD PTR [rdi+1984]
	or rdx, QWORD PTR [rdi+1992]
	or rdx, QWORD PTR [rdi+2000]
	test rdx, rdx
	je 239f
	mov r12, rsi
	mov esi, 1720
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1720
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1864
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1288
	mov edx, 2080
	mov ecx, 2080
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1360
	mov edx, 2080
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -648
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1432
	mov edx, 1432
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	jmp 240f
239:
	mov rdx, QWORD PTR [rdi+2080]
	or rdx, QWORD PTR [rdi+2088]
	or rdx, QWORD PTR [rdi+2096]
	or rdx, QWORD PTR [rdi+2104]
	or rdx, QWORD PTR [rdi+2112]
	or rdx, QWORD PTR [rdi+2120]
	or rdx, QWORD PTR [rdi+2128]
	or rdx, QWORD PTR [rdi+2136]
	or rdx, QWORD PTR [rdi+2144]
	test rdx, rdx
	je 241f
	xor eax, eax
	mov QWORD PTR [rdi+1288], rax
	mov QWORD PTR [rdi+1296], rax
	mov QWORD PTR [rdi+1304], rax
	mov QWORD PTR [rdi+1312], rax
	mov QWORD PTR [rdi+1320], rax
	mov QWORD PTR [rdi+1328], rax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov QWORD PTR [rdi+1352], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+1360], rax
	xor eax, eax
	mov QWORD PTR [rdi+1368], rax
	mov QWORD PTR [rdi+1376], rax
	mov QWORD PTR [rdi+1384], rax
	mov QWORD PTR [rdi+1392], rax
	mov QWORD PTR [rdi+1400], rax
	mov QWORD PTR [rdi+1408], rax
	mov QWORD PTR [rdi+1416], rax
	mov QWORD PTR [rdi+1424], rax
	xor eax, eax
	mov QWORD PTR [rdi+1432], rax
	mov QWORD PTR [rdi+1440], rax
	mov QWORD PTR [rdi+1448], rax
	mov QWORD PTR [rdi+1456], rax
	mov QWORD PTR [rdi+1464], rax
	mov QWORD PTR [rdi+1472], rax
	mov QWORD PTR [rdi+1480], rax
	mov QWORD PTR [rdi+1488], rax
	mov QWORD PTR [rdi+1496], rax
	jmp 242f
241:
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1144
	mov ecx, 1144
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	mov r12, rsi
	mov esi, 1864
	mov edx, 1072
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 216
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -432
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, -648
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	mov r12, rsi
	mov esi, 1432
	mov edx, 1144
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	mov r12, rsi
	mov esi, 1288
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1360
	mov edx, 1936
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1792
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 432
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -432
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
242:
240:
	jmp 238f
237:
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1600]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1608]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1616]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1624]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1632]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1640]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1648]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1656]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1664]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+1672]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1680]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+1688]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1696]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+1704]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+1712]
	mov QWORD PTR [rdi+1496], rax
238:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+1280], rax
234:
	test rbx, rbx
	jne 221b
	mov r12, rsi
	mov esi, 1216
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	xor eax, eax
	mov QWORD PTR [rdi+2512], rax
	movabs rax, 70368744177664
	mov QWORD PTR [rdi+2520], rax
	xor eax, eax
	mov QWORD PTR [rdi+2528], rax
	mov QWORD PTR [rdi+2536], rax
	mov QWORD PTR [rdi+2544], rax
	mov QWORD PTR [rdi+2552], rax
	mov QWORD PTR [rdi+2560], rax
	mov QWORD PTR [rdi+2568], rax
	mov QWORD PTR [rdi+2576], rax
	movabs rax, 360287970189639679
	mov QWORD PTR [rdi+2152], rax
	movabs rax, -2927982029091333070
	mov QWORD PTR [rdi+2160], rax
	movabs rax, -1720978806102766045
	mov QWORD PTR [rdi+2168], rax
	movabs rax, 3873067094995862738
	mov QWORD PTR [rdi+2176], rax
	movabs rax, -204699087262476341
	mov QWORD PTR [rdi+2184], rax
	mov rax, -1
	mov QWORD PTR [rdi+2192], rax
	mov QWORD PTR [rdi+2200], rax
	mov QWORD PTR [rdi+2208], rax
	mov eax, 511
	mov QWORD PTR [rdi+2216], rax
	movabs rax, 4940528924288850934
	mov QWORD PTR [rdi+136], rax
	movabs rax, -4302566813442262959
	mov QWORD PTR [rdi+144], rax
	movabs rax, -9208736750959699409
	mov QWORD PTR [rdi+152], rax
	movabs rax, -5874531763869423212
	mov QWORD PTR [rdi+160], rax
	mov eax, 5
	mov QWORD PTR [rdi+168], rax
	xor eax, eax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov QWORD PTR [rdi+200], rax
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+2512]
	mov rax, QWORD PTR [rdi+2296]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov QWORD PTR [rdi+4024], r9
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+2520]
	mov rax, QWORD PTR [rdi+2296]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2512]
	mov rax, QWORD PTR [rdi+2304]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+4032], r10
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+2528]
	mov rax, QWORD PTR [rdi+2296]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2520]
	mov rax, QWORD PTR [rdi+2304]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2512]
	mov rax, QWORD PTR [rdi+2312]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov QWORD PTR [rdi+4040], r11
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+2536]
	mov rax, QWORD PTR [rdi+2296]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2528]
	mov rax, QWORD PTR [rdi+2304]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2520]
	mov rax, QWORD PTR [rdi+2312]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2512]
	mov rax, QWORD PTR [rdi+2320]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov QWORD PTR [rdi+4048], r9
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+2544]
	mov rax, QWORD PTR [rdi+2296]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2536]
	mov rax, QWORD PTR [rdi+2304]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2528]
	mov rax, QWORD PTR [rdi+2312]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2520]
	mov rax, QWORD PTR [rdi+2320]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2512]
	mov rax, QWORD PTR [rdi+2328]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+4056], r10
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+2552]
	mov rax, QWORD PTR [rdi+2296]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2544]
	mov rax, QWORD PTR [rdi+2304]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2536]
	mov rax, QWORD PTR [rdi+2312]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2528]
	mov rax, QWORD PTR [rdi+2320]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2520]
	mov rax, QWORD PTR [rdi+2328]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2512]
	mov rax, QWORD PTR [rdi+2336]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov QWORD PTR [rdi+4064], r11
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+2560]
	mov rax, QWORD PTR [rdi+2296]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2552]
	mov rax, QWORD PTR [rdi+2304]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2544]
	mov rax, QWORD PTR [rdi+2312]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2536]
	mov rax, QWORD PTR [rdi+2320]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2528]
	mov rax, QWORD PTR [rdi+2328]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2520]
	mov rax, QWORD PTR [rdi+2336]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2512]
	mov rax, QWORD PTR [rdi+2344]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov QWORD PTR [rdi+4072], r9
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+2568]
	mov rax, QWORD PTR [rdi+2296]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2560]
	mov rax, QWORD PTR [rdi+2304]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2552]
	mov rax, QWORD PTR [rdi+2312]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2544]
	mov rax, QWORD PTR [rdi+2320]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2536]
	mov rax, QWORD PTR [rdi+2328]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2528]
	mov rax, QWORD PTR [rdi+2336]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2520]
	mov rax, QWORD PTR [rdi+2344]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2512]
	mov rax, QWORD PTR [rdi+2352]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+4080], r10
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+2576]
	mov rax, QWORD PTR [rdi+2296]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2568]
	mov rax, QWORD PTR [rdi+2304]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2560]
	mov rax, QWORD PTR [rdi+2312]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2552]
	mov rax, QWORD PTR [rdi+2320]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2544]
	mov rax, QWORD PTR [rdi+2328]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2536]
	mov rax, QWORD PTR [rdi+2336]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2528]
	mov rax, QWORD PTR [rdi+2344]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2520]
	mov rax, QWORD PTR [rdi+2352]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2512]
	mov rax, QWORD PTR [rdi+2360]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, 512
	mov rax, QWORD PTR [rdi+4024]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov QWORD PTR [rdi+4088], r11
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+2576]
	mov rax, QWORD PTR [rdi+2304]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2568]
	mov rax, QWORD PTR [rdi+2312]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2560]
	mov rax, QWORD PTR [rdi+2320]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2552]
	mov rax, QWORD PTR [rdi+2328]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2544]
	mov rax, QWORD PTR [rdi+2336]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2536]
	mov rax, QWORD PTR [rdi+2344]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2528]
	mov rax, QWORD PTR [rdi+2352]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2520]
	mov rax, QWORD PTR [rdi+2360]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, 512
	mov rax, QWORD PTR [rdi+4032]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov QWORD PTR [rdi+4024], r9
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+2576]
	mov rax, QWORD PTR [rdi+2312]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2568]
	mov rax, QWORD PTR [rdi+2320]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2560]
	mov rax, QWORD PTR [rdi+2328]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2552]
	mov rax, QWORD PTR [rdi+2336]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2544]
	mov rax, QWORD PTR [rdi+2344]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2536]
	mov rax, QWORD PTR [rdi+2352]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2528]
	mov rax, QWORD PTR [rdi+2360]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, 512
	mov rax, QWORD PTR [rdi+4040]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+4032], r10
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+2576]
	mov rax, QWORD PTR [rdi+2320]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2568]
	mov rax, QWORD PTR [rdi+2328]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2560]
	mov rax, QWORD PTR [rdi+2336]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2552]
	mov rax, QWORD PTR [rdi+2344]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2544]
	mov rax, QWORD PTR [rdi+2352]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2536]
	mov rax, QWORD PTR [rdi+2360]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, 512
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov QWORD PTR [rdi+4040], r11
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+2576]
	mov rax, QWORD PTR [rdi+2328]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2568]
	mov rax, QWORD PTR [rdi+2336]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2560]
	mov rax, QWORD PTR [rdi+2344]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2552]
	mov rax, QWORD PTR [rdi+2352]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2544]
	mov rax, QWORD PTR [rdi+2360]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, 512
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov QWORD PTR [rdi+4048], r9
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+2576]
	mov rax, QWORD PTR [rdi+2336]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2568]
	mov rax, QWORD PTR [rdi+2344]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2560]
	mov rax, QWORD PTR [rdi+2352]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+2552]
	mov rax, QWORD PTR [rdi+2360]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, 512
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+4056], r10
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+2576]
	mov rax, QWORD PTR [rdi+2344]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2568]
	mov rax, QWORD PTR [rdi+2352]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+2560]
	mov rax, QWORD PTR [rdi+2360]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, 512
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov QWORD PTR [rdi+4064], r11
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+2576]
	mov rax, QWORD PTR [rdi+2352]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+2568]
	mov rax, QWORD PTR [rdi+2360]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, 512
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov QWORD PTR [rdi+4072], r9
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+2576]
	mov rax, QWORD PTR [rdi+2360]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, 512
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+4080], r10
	xor r10d, r10d
	mov QWORD PTR [rdi+4088], r11
	xor r11d, r11d
	mov r8, QWORD PTR [rdi+4024]
	sub r8, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+2512], r8
	mov r8, QWORD PTR [rdi+4032]
	sbb r8, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+2520], r8
	mov r8, QWORD PTR [rdi+4040]
	sbb r8, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+2528], r8
	mov r8, QWORD PTR [rdi+4048]
	sbb r8, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+2536], r8
	mov r8, QWORD PTR [rdi+4056]
	sbb r8, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+2544], r8
	mov r8, QWORD PTR [rdi+4064]
	sbb r8, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+2552], r8
	mov r8, QWORD PTR [rdi+4072]
	sbb r8, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+2560], r8
	mov r8, QWORD PTR [rdi+4080]
	sbb r8, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+2568], r8
	mov r8, QWORD PTR [rdi+4088]
	sbb r8, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+2576], r8
	mov rax, r9
	sbb rax, 0
	sbb rax, rax
	xor rax, -1
	mov rdx, QWORD PTR [rdi+2512]
	mov r8, QWORD PTR [rdi+4024]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2512], rdx
	mov rdx, QWORD PTR [rdi+2520]
	mov r8, QWORD PTR [rdi+4032]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2520], rdx
	mov rdx, QWORD PTR [rdi+2528]
	mov r8, QWORD PTR [rdi+4040]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2528], rdx
	mov rdx, QWORD PTR [rdi+2536]
	mov r8, QWORD PTR [rdi+4048]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2536], rdx
	mov rdx, QWORD PTR [rdi+2544]
	mov r8, QWORD PTR [rdi+4056]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2544], rdx
	mov rdx, QWORD PTR [rdi+2552]
	mov r8, QWORD PTR [rdi+4064]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2552], rdx
	mov rdx, QWORD PTR [rdi+2560]
	mov r8, QWORD PTR [rdi+4072]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2560], rdx
	mov rdx, QWORD PTR [rdi+2568]
	mov r8, QWORD PTR [rdi+4080]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2568], rdx
	mov rdx, QWORD PTR [rdi+2576]
	mov r8, QWORD PTR [rdi+4088]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+2576], rdx
	mov r12, rsi
	mov esi, 2584
	mov edx, 2512
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 1512
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 360
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2944
	add rdi, 2512
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -360
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 360
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2512
	mov r12, rsi
	mov esi, 2584
	mov edx, 2512
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 1512
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 216
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2800
	mov rdx, QWORD PTR [rdi+2944]
	or rdx, QWORD PTR [rdi+2952]
	or rdx, QWORD PTR [rdi+2960]
	or rdx, QWORD PTR [rdi+2968]
	or rdx, QWORD PTR [rdi+2976]
	or rdx, QWORD PTR [rdi+2984]
	or rdx, QWORD PTR [rdi+2992]
	or rdx, QWORD PTR [rdi+3000]
	or rdx, QWORD PTR [rdi+3008]
	cmp rdx, 1
	sbb rdx, rdx
	mov rbp, rdx
	mov rdx, QWORD PTR [rdi+2296]
	sub rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2304]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2312]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2320]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2328]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2336]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2344]
	sbb rdx, QWORD PTR [rdi+184]
	mov rdx, QWORD PTR [rdi+2352]
	sbb rdx, QWORD PTR [rdi+192]
	mov rdx, QWORD PTR [rdi+2360]
	sbb rdx, QWORD PTR [rdi+200]
	sbb rax, rax
	mov r12, rax
	mov rdx, QWORD PTR [rdi+2800]
	or rdx, QWORD PTR [rdi+2808]
	or rdx, QWORD PTR [rdi+2816]
	or rdx, QWORD PTR [rdi+2824]
	or rdx, QWORD PTR [rdi+2832]
	or rdx, QWORD PTR [rdi+2840]
	or rdx, QWORD PTR [rdi+2848]
	or rdx, QWORD PTR [rdi+2856]
	or rdx, QWORD PTR [rdi+2864]
	cmp rdx, 1
	sbb rdx, rdx
	and rdx, r12
	or rdx, rbp
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov rdx, QWORD PTR [rdi+1216]
	or rdx, QWORD PTR [rdi+1224]
	or rdx, QWORD PTR [rdi+1232]
	or rdx, QWORD PTR [rdi+1240]
	or rdx, QWORD PTR [rdi+1248]
	or rdx, QWORD PTR [rdi+1256]
	or rdx, QWORD PTR [rdi+1264]
	or rdx, QWORD PTR [rdi+1272]
	or rdx, QWORD PTR [rdi+1280]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov rax, QWORD PTR [rdi+3232]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	lea rsp, [rsp+88]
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
	lea rsp, [rsp-88]
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+88]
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

vg_ecdsa_p521_verify_adx:
	lea rsp, [rsp-88]
	mov r9, rsp
	add r9, 8
	cmp rdx, 66
	jb 20f
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r9], r10b
	movzx r10d, BYTE PTR [rsi+1]
	mov BYTE PTR [r9+1], r10b
	movzx r10d, BYTE PTR [rsi+2]
	mov BYTE PTR [r9+2], r10b
	movzx r10d, BYTE PTR [rsi+3]
	mov BYTE PTR [r9+3], r10b
	movzx r10d, BYTE PTR [rsi+4]
	mov BYTE PTR [r9+4], r10b
	movzx r10d, BYTE PTR [rsi+5]
	mov BYTE PTR [r9+5], r10b
	movzx r10d, BYTE PTR [rsi+6]
	mov BYTE PTR [r9+6], r10b
	movzx r10d, BYTE PTR [rsi+7]
	mov BYTE PTR [r9+7], r10b
	movzx r10d, BYTE PTR [rsi+8]
	mov BYTE PTR [r9+8], r10b
	movzx r10d, BYTE PTR [rsi+9]
	mov BYTE PTR [r9+9], r10b
	movzx r10d, BYTE PTR [rsi+10]
	mov BYTE PTR [r9+10], r10b
	movzx r10d, BYTE PTR [rsi+11]
	mov BYTE PTR [r9+11], r10b
	movzx r10d, BYTE PTR [rsi+12]
	mov BYTE PTR [r9+12], r10b
	movzx r10d, BYTE PTR [rsi+13]
	mov BYTE PTR [r9+13], r10b
	movzx r10d, BYTE PTR [rsi+14]
	mov BYTE PTR [r9+14], r10b
	movzx r10d, BYTE PTR [rsi+15]
	mov BYTE PTR [r9+15], r10b
	movzx r10d, BYTE PTR [rsi+16]
	mov BYTE PTR [r9+16], r10b
	movzx r10d, BYTE PTR [rsi+17]
	mov BYTE PTR [r9+17], r10b
	movzx r10d, BYTE PTR [rsi+18]
	mov BYTE PTR [r9+18], r10b
	movzx r10d, BYTE PTR [rsi+19]
	mov BYTE PTR [r9+19], r10b
	movzx r10d, BYTE PTR [rsi+20]
	mov BYTE PTR [r9+20], r10b
	movzx r10d, BYTE PTR [rsi+21]
	mov BYTE PTR [r9+21], r10b
	movzx r10d, BYTE PTR [rsi+22]
	mov BYTE PTR [r9+22], r10b
	movzx r10d, BYTE PTR [rsi+23]
	mov BYTE PTR [r9+23], r10b
	movzx r10d, BYTE PTR [rsi+24]
	mov BYTE PTR [r9+24], r10b
	movzx r10d, BYTE PTR [rsi+25]
	mov BYTE PTR [r9+25], r10b
	movzx r10d, BYTE PTR [rsi+26]
	mov BYTE PTR [r9+26], r10b
	movzx r10d, BYTE PTR [rsi+27]
	mov BYTE PTR [r9+27], r10b
	movzx r10d, BYTE PTR [rsi+28]
	mov BYTE PTR [r9+28], r10b
	movzx r10d, BYTE PTR [rsi+29]
	mov BYTE PTR [r9+29], r10b
	movzx r10d, BYTE PTR [rsi+30]
	mov BYTE PTR [r9+30], r10b
	movzx r10d, BYTE PTR [rsi+31]
	mov BYTE PTR [r9+31], r10b
	movzx r10d, BYTE PTR [rsi+32]
	mov BYTE PTR [r9+32], r10b
	movzx r10d, BYTE PTR [rsi+33]
	mov BYTE PTR [r9+33], r10b
	movzx r10d, BYTE PTR [rsi+34]
	mov BYTE PTR [r9+34], r10b
	movzx r10d, BYTE PTR [rsi+35]
	mov BYTE PTR [r9+35], r10b
	movzx r10d, BYTE PTR [rsi+36]
	mov BYTE PTR [r9+36], r10b
	movzx r10d, BYTE PTR [rsi+37]
	mov BYTE PTR [r9+37], r10b
	movzx r10d, BYTE PTR [rsi+38]
	mov BYTE PTR [r9+38], r10b
	movzx r10d, BYTE PTR [rsi+39]
	mov BYTE PTR [r9+39], r10b
	movzx r10d, BYTE PTR [rsi+40]
	mov BYTE PTR [r9+40], r10b
	movzx r10d, BYTE PTR [rsi+41]
	mov BYTE PTR [r9+41], r10b
	movzx r10d, BYTE PTR [rsi+42]
	mov BYTE PTR [r9+42], r10b
	movzx r10d, BYTE PTR [rsi+43]
	mov BYTE PTR [r9+43], r10b
	movzx r10d, BYTE PTR [rsi+44]
	mov BYTE PTR [r9+44], r10b
	movzx r10d, BYTE PTR [rsi+45]
	mov BYTE PTR [r9+45], r10b
	movzx r10d, BYTE PTR [rsi+46]
	mov BYTE PTR [r9+46], r10b
	movzx r10d, BYTE PTR [rsi+47]
	mov BYTE PTR [r9+47], r10b
	movzx r10d, BYTE PTR [rsi+48]
	mov BYTE PTR [r9+48], r10b
	movzx r10d, BYTE PTR [rsi+49]
	mov BYTE PTR [r9+49], r10b
	movzx r10d, BYTE PTR [rsi+50]
	mov BYTE PTR [r9+50], r10b
	movzx r10d, BYTE PTR [rsi+51]
	mov BYTE PTR [r9+51], r10b
	movzx r10d, BYTE PTR [rsi+52]
	mov BYTE PTR [r9+52], r10b
	movzx r10d, BYTE PTR [rsi+53]
	mov BYTE PTR [r9+53], r10b
	movzx r10d, BYTE PTR [rsi+54]
	mov BYTE PTR [r9+54], r10b
	movzx r10d, BYTE PTR [rsi+55]
	mov BYTE PTR [r9+55], r10b
	movzx r10d, BYTE PTR [rsi+56]
	mov BYTE PTR [r9+56], r10b
	movzx r10d, BYTE PTR [rsi+57]
	mov BYTE PTR [r9+57], r10b
	movzx r10d, BYTE PTR [rsi+58]
	mov BYTE PTR [r9+58], r10b
	movzx r10d, BYTE PTR [rsi+59]
	mov BYTE PTR [r9+59], r10b
	movzx r10d, BYTE PTR [rsi+60]
	mov BYTE PTR [r9+60], r10b
	movzx r10d, BYTE PTR [rsi+61]
	mov BYTE PTR [r9+61], r10b
	movzx r10d, BYTE PTR [rsi+62]
	mov BYTE PTR [r9+62], r10b
	movzx r10d, BYTE PTR [rsi+63]
	mov BYTE PTR [r9+63], r10b
	movzx r10d, BYTE PTR [rsi+64]
	mov BYTE PTR [r9+64], r10b
	movzx r10d, BYTE PTR [rsi+65]
	mov BYTE PTR [r9+65], r10b
	jmp 21f
20:
	xor r10d, r10d
	mov BYTE PTR [r9], r10b
	mov BYTE PTR [r9+1], r10b
	mov BYTE PTR [r9+2], r10b
	mov BYTE PTR [r9+3], r10b
	mov BYTE PTR [r9+4], r10b
	mov BYTE PTR [r9+5], r10b
	mov BYTE PTR [r9+6], r10b
	mov BYTE PTR [r9+7], r10b
	mov BYTE PTR [r9+8], r10b
	mov BYTE PTR [r9+9], r10b
	mov BYTE PTR [r9+10], r10b
	mov BYTE PTR [r9+11], r10b
	mov BYTE PTR [r9+12], r10b
	mov BYTE PTR [r9+13], r10b
	mov BYTE PTR [r9+14], r10b
	mov BYTE PTR [r9+15], r10b
	mov BYTE PTR [r9+16], r10b
	mov BYTE PTR [r9+17], r10b
	mov BYTE PTR [r9+18], r10b
	mov BYTE PTR [r9+19], r10b
	mov BYTE PTR [r9+20], r10b
	mov BYTE PTR [r9+21], r10b
	mov BYTE PTR [r9+22], r10b
	mov BYTE PTR [r9+23], r10b
	mov BYTE PTR [r9+24], r10b
	mov BYTE PTR [r9+25], r10b
	mov BYTE PTR [r9+26], r10b
	mov BYTE PTR [r9+27], r10b
	mov BYTE PTR [r9+28], r10b
	mov BYTE PTR [r9+29], r10b
	mov BYTE PTR [r9+30], r10b
	mov BYTE PTR [r9+31], r10b
	mov BYTE PTR [r9+32], r10b
	mov BYTE PTR [r9+33], r10b
	mov BYTE PTR [r9+34], r10b
	mov BYTE PTR [r9+35], r10b
	mov BYTE PTR [r9+36], r10b
	mov BYTE PTR [r9+37], r10b
	mov BYTE PTR [r9+38], r10b
	mov BYTE PTR [r9+39], r10b
	mov BYTE PTR [r9+40], r10b
	mov BYTE PTR [r9+41], r10b
	mov BYTE PTR [r9+42], r10b
	mov BYTE PTR [r9+43], r10b
	mov BYTE PTR [r9+44], r10b
	mov BYTE PTR [r9+45], r10b
	mov BYTE PTR [r9+46], r10b
	mov BYTE PTR [r9+47], r10b
	mov BYTE PTR [r9+48], r10b
	mov BYTE PTR [r9+49], r10b
	mov BYTE PTR [r9+50], r10b
	mov BYTE PTR [r9+51], r10b
	mov BYTE PTR [r9+52], r10b
	mov BYTE PTR [r9+53], r10b
	mov BYTE PTR [r9+54], r10b
	mov BYTE PTR [r9+55], r10b
	mov BYTE PTR [r9+56], r10b
	mov BYTE PTR [r9+57], r10b
	mov BYTE PTR [r9+58], r10b
	mov BYTE PTR [r9+59], r10b
	mov BYTE PTR [r9+60], r10b
	mov BYTE PTR [r9+61], r10b
	mov BYTE PTR [r9+62], r10b
	mov BYTE PTR [r9+63], r10b
	mov BYTE PTR [r9+64], r10b
	mov BYTE PTR [r9+65], r10b
	mov BYTE PTR [r9+66], r10b
	mov BYTE PTR [r9+67], r10b
	mov BYTE PTR [r9+68], r10b
	mov BYTE PTR [r9+69], r10b
	mov BYTE PTR [r9+70], r10b
	mov BYTE PTR [r9+71], r10b
	mov r11, r9
	add r11, 66
	sub r11, rdx
	test rdx, rdx
	je 22f
23:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 23b
22:
	movzx r10d, BYTE PTR [r9]
	movzx r11d, BYTE PTR [r9+1]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9], r10b
	movzx r10d, BYTE PTR [r9+1]
	movzx r11d, BYTE PTR [r9+2]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+1], r10b
	movzx r10d, BYTE PTR [r9+2]
	movzx r11d, BYTE PTR [r9+3]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+2], r10b
	movzx r10d, BYTE PTR [r9+3]
	movzx r11d, BYTE PTR [r9+4]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+3], r10b
	movzx r10d, BYTE PTR [r9+4]
	movzx r11d, BYTE PTR [r9+5]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+4], r10b
	movzx r10d, BYTE PTR [r9+5]
	movzx r11d, BYTE PTR [r9+6]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+5], r10b
	movzx r10d, BYTE PTR [r9+6]
	movzx r11d, BYTE PTR [r9+7]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+6], r10b
	movzx r10d, BYTE PTR [r9+7]
	movzx r11d, BYTE PTR [r9+8]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+7], r10b
	movzx r10d, BYTE PTR [r9+8]
	movzx r11d, BYTE PTR [r9+9]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+8], r10b
	movzx r10d, BYTE PTR [r9+9]
	movzx r11d, BYTE PTR [r9+10]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+9], r10b
	movzx r10d, BYTE PTR [r9+10]
	movzx r11d, BYTE PTR [r9+11]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+10], r10b
	movzx r10d, BYTE PTR [r9+11]
	movzx r11d, BYTE PTR [r9+12]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+11], r10b
	movzx r10d, BYTE PTR [r9+12]
	movzx r11d, BYTE PTR [r9+13]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+12], r10b
	movzx r10d, BYTE PTR [r9+13]
	movzx r11d, BYTE PTR [r9+14]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+13], r10b
	movzx r10d, BYTE PTR [r9+14]
	movzx r11d, BYTE PTR [r9+15]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+14], r10b
	movzx r10d, BYTE PTR [r9+15]
	movzx r11d, BYTE PTR [r9+16]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+15], r10b
	movzx r10d, BYTE PTR [r9+16]
	movzx r11d, BYTE PTR [r9+17]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+16], r10b
	movzx r10d, BYTE PTR [r9+17]
	movzx r11d, BYTE PTR [r9+18]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+17], r10b
	movzx r10d, BYTE PTR [r9+18]
	movzx r11d, BYTE PTR [r9+19]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+18], r10b
	movzx r10d, BYTE PTR [r9+19]
	movzx r11d, BYTE PTR [r9+20]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+19], r10b
	movzx r10d, BYTE PTR [r9+20]
	movzx r11d, BYTE PTR [r9+21]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+20], r10b
	movzx r10d, BYTE PTR [r9+21]
	movzx r11d, BYTE PTR [r9+22]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+21], r10b
	movzx r10d, BYTE PTR [r9+22]
	movzx r11d, BYTE PTR [r9+23]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+22], r10b
	movzx r10d, BYTE PTR [r9+23]
	movzx r11d, BYTE PTR [r9+24]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+23], r10b
	movzx r10d, BYTE PTR [r9+24]
	movzx r11d, BYTE PTR [r9+25]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+24], r10b
	movzx r10d, BYTE PTR [r9+25]
	movzx r11d, BYTE PTR [r9+26]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+25], r10b
	movzx r10d, BYTE PTR [r9+26]
	movzx r11d, BYTE PTR [r9+27]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+26], r10b
	movzx r10d, BYTE PTR [r9+27]
	movzx r11d, BYTE PTR [r9+28]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+27], r10b
	movzx r10d, BYTE PTR [r9+28]
	movzx r11d, BYTE PTR [r9+29]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+28], r10b
	movzx r10d, BYTE PTR [r9+29]
	movzx r11d, BYTE PTR [r9+30]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+29], r10b
	movzx r10d, BYTE PTR [r9+30]
	movzx r11d, BYTE PTR [r9+31]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+30], r10b
	movzx r10d, BYTE PTR [r9+31]
	movzx r11d, BYTE PTR [r9+32]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+31], r10b
	movzx r10d, BYTE PTR [r9+32]
	movzx r11d, BYTE PTR [r9+33]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+32], r10b
	movzx r10d, BYTE PTR [r9+33]
	movzx r11d, BYTE PTR [r9+34]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+33], r10b
	movzx r10d, BYTE PTR [r9+34]
	movzx r11d, BYTE PTR [r9+35]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+34], r10b
	movzx r10d, BYTE PTR [r9+35]
	movzx r11d, BYTE PTR [r9+36]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+35], r10b
	movzx r10d, BYTE PTR [r9+36]
	movzx r11d, BYTE PTR [r9+37]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+36], r10b
	movzx r10d, BYTE PTR [r9+37]
	movzx r11d, BYTE PTR [r9+38]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+37], r10b
	movzx r10d, BYTE PTR [r9+38]
	movzx r11d, BYTE PTR [r9+39]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+38], r10b
	movzx r10d, BYTE PTR [r9+39]
	movzx r11d, BYTE PTR [r9+40]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+39], r10b
	movzx r10d, BYTE PTR [r9+40]
	movzx r11d, BYTE PTR [r9+41]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+40], r10b
	movzx r10d, BYTE PTR [r9+41]
	movzx r11d, BYTE PTR [r9+42]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+41], r10b
	movzx r10d, BYTE PTR [r9+42]
	movzx r11d, BYTE PTR [r9+43]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+42], r10b
	movzx r10d, BYTE PTR [r9+43]
	movzx r11d, BYTE PTR [r9+44]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+43], r10b
	movzx r10d, BYTE PTR [r9+44]
	movzx r11d, BYTE PTR [r9+45]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+44], r10b
	movzx r10d, BYTE PTR [r9+45]
	movzx r11d, BYTE PTR [r9+46]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+45], r10b
	movzx r10d, BYTE PTR [r9+46]
	movzx r11d, BYTE PTR [r9+47]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+46], r10b
	movzx r10d, BYTE PTR [r9+47]
	movzx r11d, BYTE PTR [r9+48]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+47], r10b
	movzx r10d, BYTE PTR [r9+48]
	movzx r11d, BYTE PTR [r9+49]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+48], r10b
	movzx r10d, BYTE PTR [r9+49]
	movzx r11d, BYTE PTR [r9+50]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+49], r10b
	movzx r10d, BYTE PTR [r9+50]
	movzx r11d, BYTE PTR [r9+51]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+50], r10b
	movzx r10d, BYTE PTR [r9+51]
	movzx r11d, BYTE PTR [r9+52]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+51], r10b
	movzx r10d, BYTE PTR [r9+52]
	movzx r11d, BYTE PTR [r9+53]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+52], r10b
	movzx r10d, BYTE PTR [r9+53]
	movzx r11d, BYTE PTR [r9+54]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+53], r10b
	movzx r10d, BYTE PTR [r9+54]
	movzx r11d, BYTE PTR [r9+55]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+54], r10b
	movzx r10d, BYTE PTR [r9+55]
	movzx r11d, BYTE PTR [r9+56]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+55], r10b
	movzx r10d, BYTE PTR [r9+56]
	movzx r11d, BYTE PTR [r9+57]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+56], r10b
	movzx r10d, BYTE PTR [r9+57]
	movzx r11d, BYTE PTR [r9+58]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+57], r10b
	movzx r10d, BYTE PTR [r9+58]
	movzx r11d, BYTE PTR [r9+59]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+58], r10b
	movzx r10d, BYTE PTR [r9+59]
	movzx r11d, BYTE PTR [r9+60]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+59], r10b
	movzx r10d, BYTE PTR [r9+60]
	movzx r11d, BYTE PTR [r9+61]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+60], r10b
	movzx r10d, BYTE PTR [r9+61]
	movzx r11d, BYTE PTR [r9+62]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+61], r10b
	movzx r10d, BYTE PTR [r9+62]
	movzx r11d, BYTE PTR [r9+63]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+62], r10b
	movzx r10d, BYTE PTR [r9+63]
	movzx r11d, BYTE PTR [r9+64]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+63], r10b
	movzx r10d, BYTE PTR [r9+64]
	movzx r11d, BYTE PTR [r9+65]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+64], r10b
	movzx r10d, BYTE PTR [r9+65]
	movzx r11d, BYTE PTR [r9+66]
	shl r10, 7
	shr r11, 1
	add r10, r11
	mov BYTE PTR [r9+65], r10b
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 66
	mov rdx, rdi
	add rdx, 1
	call {vg_p521_setup_d}
	mov rax, QWORD PTR [r10+58]
	bswap rax
	mov QWORD PTR [rdi+2224], rax
	mov rax, QWORD PTR [r10+50]
	bswap rax
	mov QWORD PTR [rdi+2232], rax
	mov rax, QWORD PTR [r10+42]
	bswap rax
	mov QWORD PTR [rdi+2240], rax
	mov rax, QWORD PTR [r10+34]
	bswap rax
	mov QWORD PTR [rdi+2248], rax
	mov rax, QWORD PTR [r10+26]
	bswap rax
	mov QWORD PTR [rdi+2256], rax
	mov rax, QWORD PTR [r10+18]
	bswap rax
	mov QWORD PTR [rdi+2264], rax
	mov rax, QWORD PTR [r10+10]
	bswap rax
	mov QWORD PTR [rdi+2272], rax
	mov rax, QWORD PTR [r10+2]
	bswap rax
	mov QWORD PTR [rdi+2280], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+2288], rax
	call {vg_p521_peer}
	call {vg_p521_check_point_adx}
	call {vg_ecdsa_p521_verify_scalars_adx}
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+160]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+168]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+2728]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+2736]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+2744]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+2752]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+2760]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+2768]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+2776]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+2784]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+2792]
	mov QWORD PTR [rdi+1424], rax
	movabs rax, 2103001588584519111
	mov QWORD PTR [rdi+4024], rax
	movabs rax, 4185764464993146949
	mov QWORD PTR [rdi+2224], rax
	movabs rax, -5021947663285952473
	mov QWORD PTR [rdi+2232], rax
	movabs rax, -1621275893718385203
	mov QWORD PTR [rdi+2240], rax
	movabs rax, -1417377165607420463
	mov QWORD PTR [rdi+2248], rax
	movabs rax, 3232461819851969665
	mov QWORD PTR [rdi+2256], rax
	movabs rax, 4531758017202235944
	mov QWORD PTR [rdi+2264], rax
	movabs rax, 8212009841636504142
	mov QWORD PTR [rdi+2272], rax
	movabs rax, 4460392799855295403
	mov QWORD PTR [rdi+2280], rax
	mov eax, 299
	mov QWORD PTR [rdi+2288], rax
	call {vg_inv9}
	call {vg_ecdsa_p521_verify_uv_adx}
	call {vg_p521_joint_adx}
	call {vg_ecdsa_p521_verify_tail_adx}
	lea rsp, [rsp+88]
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
	lea rsp, [rsp-96]
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+96]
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

vg_ecdsa_p521_sign_ifma:
	mov rcx, r8
	mov r10, QWORD PTR [r9+32]
	mov r11, QWORD PTR [r9+40]
	push r9
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push r11
	push r10
	push rdi
	push rsi
	push rdx
	push rcx
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	xor eax, eax
	mov QWORD PTR [rsp+320], rax
	xor eax, eax
	mov QWORD PTR [rsp+328], rax
	xor eax, eax
	mov QWORD PTR [rsp+336], rax
	xor eax, eax
	mov QWORD PTR [rsp+344], rax
	xor eax, eax
	mov QWORD PTR [rsp+352], rax
	xor eax, eax
	mov QWORD PTR [rsp+360], rax
	xor eax, eax
	mov QWORD PTR [rsp+368], rax
	xor eax, eax
	mov QWORD PTR [rsp+376], rax
	xor eax, eax
	mov QWORD PTR [rsp+384], rax
	mov rcx, QWORD PTR [rsp+216]
	mov eax, 66
	cmp rcx, rax
	cmovae rcx, rax
	mov rdi, rsp
	add rdi, 386
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
20:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 20b
	xor eax, eax
	mov QWORD PTR [rsp+392], rax
	xor eax, eax
	mov QWORD PTR [rsp+400], rax
	xor eax, eax
	mov QWORD PTR [rsp+408], rax
	xor eax, eax
	mov QWORD PTR [rsp+416], rax
	xor eax, eax
	mov QWORD PTR [rsp+424], rax
	xor eax, eax
	mov QWORD PTR [rsp+432], rax
	xor eax, eax
	mov QWORD PTR [rsp+440], rax
	xor eax, eax
	mov QWORD PTR [rsp+448], rax
	xor eax, eax
	mov QWORD PTR [rsp+456], rax
	mov rcx, QWORD PTR [rsp+216]
	mov rdi, rsp
	add rdi, 457
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
21:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 21b
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, rsp
	add rsi, 392
	mov rax, QWORD PTR [rsi+58]
	bswap rax
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rsi+50]
	bswap rax
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rsi+42]
	bswap rax
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rsi+34]
	bswap rax
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rsi+26]
	bswap rax
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rsi+18]
	bswap rax
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rsi+10]
	bswap rax
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rsi+2]
	bswap rax
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+3856], rax
	mov rax, QWORD PTR [rdi+3792]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3800]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3800]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3808]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3808]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3816]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3816]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3824]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3824]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3832]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3832]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3840]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3840]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3848]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rdi+3848]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3856]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rdi+3856]
	shr rax, 1
	mov QWORD PTR [rdi+3856], rax
	mov rcx, -1
	mov rax, QWORD PTR [rdi+3792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+450], rax
	mov rax, QWORD PTR [rdi+3800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+442], rax
	mov rax, QWORD PTR [rdi+3808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+434], rax
	mov rax, QWORD PTR [rdi+3816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+426], rax
	mov rax, QWORD PTR [rdi+3824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+418], rax
	mov rax, QWORD PTR [rdi+3832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+410], rax
	mov rax, QWORD PTR [rdi+3840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+402], rax
	mov rax, QWORD PTR [rdi+3848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+394], rax
	mov rax, QWORD PTR [rdi+3856]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsp+392], dl
	mov rdx, rax
	mov BYTE PTR [rsp+393], dl
	movabs rax, 72340172838076673
	xor ecx, ecx
	mov QWORD PTR [rsp+64], rax
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+72], rax
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+80], rax
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+88], rax
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+96], rax
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+104], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+112], rax
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+120], rax
	mov QWORD PTR [rsp+56], rcx
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsi+58]
	mov QWORD PTR [rdi+3547], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rdi+3555], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rdi+3563], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rdi+3571], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rdi+3579], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rdi+3587], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rdi+3595], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rdi+3603], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rdi+3611], rax
	mov rax, QWORD PTR [rsp+378]
	mov QWORD PTR [rdi+3613], rax
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 133
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 133
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 1
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsi+58]
	mov QWORD PTR [rdi+3547], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rdi+3555], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rdi+3563], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rdi+3571], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rdi+3579], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rdi+3587], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rdi+3595], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rdi+3603], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rdi+3611], rax
	mov rax, QWORD PTR [rsp+378]
	mov QWORD PTR [rdi+3613], rax
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 133
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 133
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov eax, 8
	mov QWORD PTR [rsp+176], rax
22:
	xor eax, eax
	mov QWORD PTR [rsp+128], rax
23:
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, rsp
	add rsi, 64
	mov rdi, rsp
	add rdi, 464
	add rdi, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+216]
	xor r8d, r8d
24:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 24b
	mov rax, QWORD PTR [rsp+128]
	add rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+128], rax
	cmp rax, 66
	jb 23b
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, rsp
	add rsi, 464
	mov rax, QWORD PTR [rsi+58]
	bswap rax
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rsi+50]
	bswap rax
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rsi+42]
	bswap rax
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rsi+34]
	bswap rax
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rsi+26]
	bswap rax
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rsi+18]
	bswap rax
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rsi+10]
	bswap rax
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rsi+2]
	bswap rax
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+3856], rax
	mov rax, QWORD PTR [rdi+3792]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3800]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3800]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3808]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3808]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3816]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3816]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3824]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3824]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3832]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3832]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3840]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3840]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3848]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rdi+3848]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3856]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rdi+3856]
	shr rax, 7
	mov QWORD PTR [rdi+3856], rax
	mov rcx, -1
	mov rax, QWORD PTR [rdi+3792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+522], rax
	mov rax, QWORD PTR [rdi+3800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+514], rax
	mov rax, QWORD PTR [rdi+3808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+506], rax
	mov rax, QWORD PTR [rdi+3816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+498], rax
	mov rax, QWORD PTR [rdi+3824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+490], rax
	mov rax, QWORD PTR [rdi+3832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+482], rax
	mov rax, QWORD PTR [rdi+3840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+474], rax
	mov rax, QWORD PTR [rdi+3848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+466], rax
	mov rax, QWORD PTR [rdi+3856]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsp+464], dl
	mov rdx, rax
	mov BYTE PTR [rsp+465], dl
	mov rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+200]
	mov rdx, rsp
	add rdx, 392
	mov rcx, rsp
	add rcx, 464
	mov r8, QWORD PTR [rsp+184]
	call {vg_ecdsa_p521_sign_k_ifma}
	mov rcx, QWORD PTR [rsp+176]
	sub rcx, 1
	mov QWORD PTR [rsp+176], rcx
	cmp eax, 1
	sbb rdx, rdx
	and rdx, rcx
	test rdx, rdx
	jne 25f
	xor edx, edx
	jmp 26f
25:
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 1
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 1
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov edx, 1
	test rdx, rdx
26:
	jne 22b
	xor ecx, ecx
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+56], rcx
	mov QWORD PTR [rsp+64], rcx
	mov QWORD PTR [rsp+72], rcx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], rcx
	mov QWORD PTR [rsp+96], rcx
	mov QWORD PTR [rsp+104], rcx
	mov QWORD PTR [rsp+112], rcx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+232], rcx
	mov QWORD PTR [rsp+240], rcx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rcx
	mov QWORD PTR [rsp+264], rcx
	mov QWORD PTR [rsp+272], rcx
	mov QWORD PTR [rsp+280], rcx
	mov QWORD PTR [rsp+288], rcx
	mov QWORD PTR [rsp+296], rcx
	mov QWORD PTR [rsp+304], rcx
	mov QWORD PTR [rsp+312], rcx
	mov QWORD PTR [rsp+320], rcx
	mov QWORD PTR [rsp+328], rcx
	mov QWORD PTR [rsp+336], rcx
	mov QWORD PTR [rsp+344], rcx
	mov QWORD PTR [rsp+352], rcx
	mov QWORD PTR [rsp+360], rcx
	mov QWORD PTR [rsp+368], rcx
	mov QWORD PTR [rsp+376], rcx
	mov QWORD PTR [rsp+384], rcx
	mov QWORD PTR [rsp+392], rcx
	mov QWORD PTR [rsp+400], rcx
	mov QWORD PTR [rsp+408], rcx
	mov QWORD PTR [rsp+416], rcx
	mov QWORD PTR [rsp+424], rcx
	mov QWORD PTR [rsp+432], rcx
	mov QWORD PTR [rsp+440], rcx
	mov QWORD PTR [rsp+448], rcx
	mov QWORD PTR [rsp+456], rcx
	mov QWORD PTR [rsp+464], rcx
	mov QWORD PTR [rsp+472], rcx
	mov QWORD PTR [rsp+480], rcx
	mov QWORD PTR [rsp+488], rcx
	mov QWORD PTR [rsp+496], rcx
	mov QWORD PTR [rsp+504], rcx
	mov QWORD PTR [rsp+512], rcx
	mov QWORD PTR [rsp+520], rcx
	mov QWORD PTR [rsp+528], rcx
	mov QWORD PTR [rsp+536], rcx
	mov QWORD PTR [rsp+544], rcx
	mov QWORD PTR [rsp+552], rcx
	mov QWORD PTR [rsp+560], rcx
	mov QWORD PTR [rsp+568], rcx
	mov QWORD PTR [rsp+576], rcx
	mov QWORD PTR [rsp+584], rcx
	mov QWORD PTR [rsp+592], rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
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
	lea rsp, [rsp-632]
	vmovdqu YMMWORD PTR [rsp+600], ymm0
	vmovdqu YMMWORD PTR [rsp+568], ymm0
	vmovdqu YMMWORD PTR [rsp+536], ymm0
	vmovdqu YMMWORD PTR [rsp+504], ymm0
	vmovdqu YMMWORD PTR [rsp+472], ymm0
	vmovdqu YMMWORD PTR [rsp+440], ymm0
	vmovdqu YMMWORD PTR [rsp+408], ymm0
	vmovdqu YMMWORD PTR [rsp+376], ymm0
	vmovdqu YMMWORD PTR [rsp+344], ymm0
	vmovdqu YMMWORD PTR [rsp+312], ymm0
	vmovdqu YMMWORD PTR [rsp+280], ymm0
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	vmovdqu YMMWORD PTR [rsp+184], ymm0
	vmovdqu YMMWORD PTR [rsp+152], ymm0
	vmovdqu YMMWORD PTR [rsp+120], ymm0
	vmovdqu YMMWORD PTR [rsp+88], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+632]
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

vg_ecdsa_p521_sign:
	mov rcx, r8
	mov r10, QWORD PTR [r9+32]
	mov r11, QWORD PTR [r9+40]
	push r9
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push r11
	push r10
	push rdi
	push rsi
	push rdx
	push rcx
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	xor eax, eax
	mov QWORD PTR [rsp+320], rax
	xor eax, eax
	mov QWORD PTR [rsp+328], rax
	xor eax, eax
	mov QWORD PTR [rsp+336], rax
	xor eax, eax
	mov QWORD PTR [rsp+344], rax
	xor eax, eax
	mov QWORD PTR [rsp+352], rax
	xor eax, eax
	mov QWORD PTR [rsp+360], rax
	xor eax, eax
	mov QWORD PTR [rsp+368], rax
	xor eax, eax
	mov QWORD PTR [rsp+376], rax
	xor eax, eax
	mov QWORD PTR [rsp+384], rax
	mov rcx, QWORD PTR [rsp+216]
	mov eax, 66
	cmp rcx, rax
	cmovae rcx, rax
	mov rdi, rsp
	add rdi, 386
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
20:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 20b
	xor eax, eax
	mov QWORD PTR [rsp+392], rax
	xor eax, eax
	mov QWORD PTR [rsp+400], rax
	xor eax, eax
	mov QWORD PTR [rsp+408], rax
	xor eax, eax
	mov QWORD PTR [rsp+416], rax
	xor eax, eax
	mov QWORD PTR [rsp+424], rax
	xor eax, eax
	mov QWORD PTR [rsp+432], rax
	xor eax, eax
	mov QWORD PTR [rsp+440], rax
	xor eax, eax
	mov QWORD PTR [rsp+448], rax
	xor eax, eax
	mov QWORD PTR [rsp+456], rax
	mov rcx, QWORD PTR [rsp+216]
	mov rdi, rsp
	add rdi, 457
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
21:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 21b
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, rsp
	add rsi, 392
	mov rax, QWORD PTR [rsi+58]
	bswap rax
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rsi+50]
	bswap rax
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rsi+42]
	bswap rax
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rsi+34]
	bswap rax
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rsi+26]
	bswap rax
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rsi+18]
	bswap rax
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rsi+10]
	bswap rax
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rsi+2]
	bswap rax
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+3856], rax
	mov rax, QWORD PTR [rdi+3792]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3800]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3800]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3808]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3808]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3816]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3816]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3824]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3824]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3832]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3832]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3840]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3840]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3848]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rdi+3848]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3856]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rdi+3856]
	shr rax, 1
	mov QWORD PTR [rdi+3856], rax
	mov rcx, -1
	mov rax, QWORD PTR [rdi+3792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+450], rax
	mov rax, QWORD PTR [rdi+3800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+442], rax
	mov rax, QWORD PTR [rdi+3808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+434], rax
	mov rax, QWORD PTR [rdi+3816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+426], rax
	mov rax, QWORD PTR [rdi+3824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+418], rax
	mov rax, QWORD PTR [rdi+3832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+410], rax
	mov rax, QWORD PTR [rdi+3840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+402], rax
	mov rax, QWORD PTR [rdi+3848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+394], rax
	mov rax, QWORD PTR [rdi+3856]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsp+392], dl
	mov rdx, rax
	mov BYTE PTR [rsp+393], dl
	movabs rax, 72340172838076673
	xor ecx, ecx
	mov QWORD PTR [rsp+64], rax
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+72], rax
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+80], rax
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+88], rax
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+96], rax
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+104], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+112], rax
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+120], rax
	mov QWORD PTR [rsp+56], rcx
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsi+58]
	mov QWORD PTR [rdi+3547], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rdi+3555], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rdi+3563], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rdi+3571], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rdi+3579], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rdi+3587], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rdi+3595], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rdi+3603], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rdi+3611], rax
	mov rax, QWORD PTR [rsp+378]
	mov QWORD PTR [rdi+3613], rax
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 133
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 133
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 1
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsi+58]
	mov QWORD PTR [rdi+3547], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rdi+3555], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rdi+3563], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rdi+3571], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rdi+3579], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rdi+3587], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rdi+3595], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rdi+3603], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rdi+3611], rax
	mov rax, QWORD PTR [rsp+378]
	mov QWORD PTR [rdi+3613], rax
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 133
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 133
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov eax, 8
	mov QWORD PTR [rsp+176], rax
22:
	xor eax, eax
	mov QWORD PTR [rsp+128], rax
23:
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, rsp
	add rsi, 64
	mov rdi, rsp
	add rdi, 464
	add rdi, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+216]
	xor r8d, r8d
24:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 24b
	mov rax, QWORD PTR [rsp+128]
	add rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+128], rax
	cmp rax, 66
	jb 23b
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, rsp
	add rsi, 464
	mov rax, QWORD PTR [rsi+58]
	bswap rax
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rsi+50]
	bswap rax
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rsi+42]
	bswap rax
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rsi+34]
	bswap rax
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rsi+26]
	bswap rax
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rsi+18]
	bswap rax
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rsi+10]
	bswap rax
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rsi+2]
	bswap rax
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+3856], rax
	mov rax, QWORD PTR [rdi+3792]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3800]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3800]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3808]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3808]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3816]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3816]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3824]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3824]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3832]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3832]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3840]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3840]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3848]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rdi+3848]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3856]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rdi+3856]
	shr rax, 7
	mov QWORD PTR [rdi+3856], rax
	mov rcx, -1
	mov rax, QWORD PTR [rdi+3792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+522], rax
	mov rax, QWORD PTR [rdi+3800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+514], rax
	mov rax, QWORD PTR [rdi+3808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+506], rax
	mov rax, QWORD PTR [rdi+3816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+498], rax
	mov rax, QWORD PTR [rdi+3824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+490], rax
	mov rax, QWORD PTR [rdi+3832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+482], rax
	mov rax, QWORD PTR [rdi+3840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+474], rax
	mov rax, QWORD PTR [rdi+3848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+466], rax
	mov rax, QWORD PTR [rdi+3856]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsp+464], dl
	mov rdx, rax
	mov BYTE PTR [rsp+465], dl
	mov rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+200]
	mov rdx, rsp
	add rdx, 392
	mov rcx, rsp
	add rcx, 464
	mov r8, QWORD PTR [rsp+184]
	call {vg_ecdsa_p521_sign_k}
	mov rcx, QWORD PTR [rsp+176]
	sub rcx, 1
	mov QWORD PTR [rsp+176], rcx
	cmp eax, 1
	sbb rdx, rdx
	and rdx, rcx
	test rdx, rdx
	jne 25f
	xor edx, edx
	jmp 26f
25:
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 1
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 1
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov edx, 1
	test rdx, rdx
26:
	jne 22b
	xor ecx, ecx
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+56], rcx
	mov QWORD PTR [rsp+64], rcx
	mov QWORD PTR [rsp+72], rcx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], rcx
	mov QWORD PTR [rsp+96], rcx
	mov QWORD PTR [rsp+104], rcx
	mov QWORD PTR [rsp+112], rcx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+232], rcx
	mov QWORD PTR [rsp+240], rcx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rcx
	mov QWORD PTR [rsp+264], rcx
	mov QWORD PTR [rsp+272], rcx
	mov QWORD PTR [rsp+280], rcx
	mov QWORD PTR [rsp+288], rcx
	mov QWORD PTR [rsp+296], rcx
	mov QWORD PTR [rsp+304], rcx
	mov QWORD PTR [rsp+312], rcx
	mov QWORD PTR [rsp+320], rcx
	mov QWORD PTR [rsp+328], rcx
	mov QWORD PTR [rsp+336], rcx
	mov QWORD PTR [rsp+344], rcx
	mov QWORD PTR [rsp+352], rcx
	mov QWORD PTR [rsp+360], rcx
	mov QWORD PTR [rsp+368], rcx
	mov QWORD PTR [rsp+376], rcx
	mov QWORD PTR [rsp+384], rcx
	mov QWORD PTR [rsp+392], rcx
	mov QWORD PTR [rsp+400], rcx
	mov QWORD PTR [rsp+408], rcx
	mov QWORD PTR [rsp+416], rcx
	mov QWORD PTR [rsp+424], rcx
	mov QWORD PTR [rsp+432], rcx
	mov QWORD PTR [rsp+440], rcx
	mov QWORD PTR [rsp+448], rcx
	mov QWORD PTR [rsp+456], rcx
	mov QWORD PTR [rsp+464], rcx
	mov QWORD PTR [rsp+472], rcx
	mov QWORD PTR [rsp+480], rcx
	mov QWORD PTR [rsp+488], rcx
	mov QWORD PTR [rsp+496], rcx
	mov QWORD PTR [rsp+504], rcx
	mov QWORD PTR [rsp+512], rcx
	mov QWORD PTR [rsp+520], rcx
	mov QWORD PTR [rsp+528], rcx
	mov QWORD PTR [rsp+536], rcx
	mov QWORD PTR [rsp+544], rcx
	mov QWORD PTR [rsp+552], rcx
	mov QWORD PTR [rsp+560], rcx
	mov QWORD PTR [rsp+568], rcx
	mov QWORD PTR [rsp+576], rcx
	mov QWORD PTR [rsp+584], rcx
	mov QWORD PTR [rsp+592], rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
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
	lea rsp, [rsp-632]
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+632]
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

vg_ecdsa_p521_sign_adx:
	mov rcx, r8
	mov r10, QWORD PTR [r9+32]
	mov r11, QWORD PTR [r9+40]
	push r9
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push r11
	push r10
	push rdi
	push rsi
	push rdx
	push rcx
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	xor eax, eax
	mov QWORD PTR [rsp+320], rax
	xor eax, eax
	mov QWORD PTR [rsp+328], rax
	xor eax, eax
	mov QWORD PTR [rsp+336], rax
	xor eax, eax
	mov QWORD PTR [rsp+344], rax
	xor eax, eax
	mov QWORD PTR [rsp+352], rax
	xor eax, eax
	mov QWORD PTR [rsp+360], rax
	xor eax, eax
	mov QWORD PTR [rsp+368], rax
	xor eax, eax
	mov QWORD PTR [rsp+376], rax
	xor eax, eax
	mov QWORD PTR [rsp+384], rax
	mov rcx, QWORD PTR [rsp+216]
	mov eax, 66
	cmp rcx, rax
	cmovae rcx, rax
	mov rdi, rsp
	add rdi, 386
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
20:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 20b
	xor eax, eax
	mov QWORD PTR [rsp+392], rax
	xor eax, eax
	mov QWORD PTR [rsp+400], rax
	xor eax, eax
	mov QWORD PTR [rsp+408], rax
	xor eax, eax
	mov QWORD PTR [rsp+416], rax
	xor eax, eax
	mov QWORD PTR [rsp+424], rax
	xor eax, eax
	mov QWORD PTR [rsp+432], rax
	xor eax, eax
	mov QWORD PTR [rsp+440], rax
	xor eax, eax
	mov QWORD PTR [rsp+448], rax
	xor eax, eax
	mov QWORD PTR [rsp+456], rax
	mov rcx, QWORD PTR [rsp+216]
	mov rdi, rsp
	add rdi, 457
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
21:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 21b
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, rsp
	add rsi, 392
	mov rax, QWORD PTR [rsi+58]
	bswap rax
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rsi+50]
	bswap rax
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rsi+42]
	bswap rax
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rsi+34]
	bswap rax
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rsi+26]
	bswap rax
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rsi+18]
	bswap rax
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rsi+10]
	bswap rax
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rsi+2]
	bswap rax
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+3856], rax
	mov rax, QWORD PTR [rdi+3792]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3800]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3800]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3808]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3808]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3816]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3816]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3824]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3824]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3832]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3832]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3840]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3840]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3848]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rdi+3848]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3856]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rdi+3856]
	shr rax, 1
	mov QWORD PTR [rdi+3856], rax
	mov rcx, -1
	mov rax, QWORD PTR [rdi+3792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+450], rax
	mov rax, QWORD PTR [rdi+3800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+442], rax
	mov rax, QWORD PTR [rdi+3808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+434], rax
	mov rax, QWORD PTR [rdi+3816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+426], rax
	mov rax, QWORD PTR [rdi+3824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+418], rax
	mov rax, QWORD PTR [rdi+3832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+410], rax
	mov rax, QWORD PTR [rdi+3840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+402], rax
	mov rax, QWORD PTR [rdi+3848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+394], rax
	mov rax, QWORD PTR [rdi+3856]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsp+392], dl
	mov rdx, rax
	mov BYTE PTR [rsp+393], dl
	movabs rax, 72340172838076673
	xor ecx, ecx
	mov QWORD PTR [rsp+64], rax
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+72], rax
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+80], rax
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+88], rax
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+96], rax
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+104], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+112], rax
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+120], rax
	mov QWORD PTR [rsp+56], rcx
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsi+58]
	mov QWORD PTR [rdi+3547], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rdi+3555], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rdi+3563], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rdi+3571], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rdi+3579], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rdi+3587], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rdi+3595], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rdi+3603], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rdi+3611], rax
	mov rax, QWORD PTR [rsp+378]
	mov QWORD PTR [rdi+3613], rax
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 133
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 133
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 1
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsi+58]
	mov QWORD PTR [rdi+3547], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rdi+3555], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rdi+3563], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rdi+3571], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rdi+3579], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rdi+3587], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rdi+3595], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rdi+3603], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rdi+3611], rax
	mov rax, QWORD PTR [rsp+378]
	mov QWORD PTR [rdi+3613], rax
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 133
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 133
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov eax, 8
	mov QWORD PTR [rsp+176], rax
22:
	xor eax, eax
	mov QWORD PTR [rsp+128], rax
23:
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, rsp
	add rsi, 64
	mov rdi, rsp
	add rdi, 464
	add rdi, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+216]
	xor r8d, r8d
24:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 24b
	mov rax, QWORD PTR [rsp+128]
	add rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+128], rax
	cmp rax, 66
	jb 23b
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, rsp
	add rsi, 464
	mov rax, QWORD PTR [rsi+58]
	bswap rax
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rsi+50]
	bswap rax
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rsi+42]
	bswap rax
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rsi+34]
	bswap rax
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rsi+26]
	bswap rax
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rsi+18]
	bswap rax
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rsi+10]
	bswap rax
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rsi+2]
	bswap rax
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+3856], rax
	mov rax, QWORD PTR [rdi+3792]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3800]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3800]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3808]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3808]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3816]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3816]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3824]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3824]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3832]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3832]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3840]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3840]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3848]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rdi+3848]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3856]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rdi+3856]
	shr rax, 7
	mov QWORD PTR [rdi+3856], rax
	mov rcx, -1
	mov rax, QWORD PTR [rdi+3792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+522], rax
	mov rax, QWORD PTR [rdi+3800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+514], rax
	mov rax, QWORD PTR [rdi+3808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+506], rax
	mov rax, QWORD PTR [rdi+3816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+498], rax
	mov rax, QWORD PTR [rdi+3824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+490], rax
	mov rax, QWORD PTR [rdi+3832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+482], rax
	mov rax, QWORD PTR [rdi+3840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+474], rax
	mov rax, QWORD PTR [rdi+3848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+466], rax
	mov rax, QWORD PTR [rdi+3856]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsp+464], dl
	mov rdx, rax
	mov BYTE PTR [rsp+465], dl
	mov rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+200]
	mov rdx, rsp
	add rdx, 392
	mov rcx, rsp
	add rcx, 464
	mov r8, QWORD PTR [rsp+184]
	call {vg_ecdsa_p521_sign_k_adx}
	mov rcx, QWORD PTR [rsp+176]
	sub rcx, 1
	mov QWORD PTR [rsp+176], rcx
	cmp eax, 1
	sbb rdx, rdx
	and rdx, rcx
	test rdx, rdx
	jne 25f
	xor edx, edx
	jmp 26f
25:
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 1
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 1
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov edx, 1
	test rdx, rdx
26:
	jne 22b
	xor ecx, ecx
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+56], rcx
	mov QWORD PTR [rsp+64], rcx
	mov QWORD PTR [rsp+72], rcx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], rcx
	mov QWORD PTR [rsp+96], rcx
	mov QWORD PTR [rsp+104], rcx
	mov QWORD PTR [rsp+112], rcx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+232], rcx
	mov QWORD PTR [rsp+240], rcx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rcx
	mov QWORD PTR [rsp+264], rcx
	mov QWORD PTR [rsp+272], rcx
	mov QWORD PTR [rsp+280], rcx
	mov QWORD PTR [rsp+288], rcx
	mov QWORD PTR [rsp+296], rcx
	mov QWORD PTR [rsp+304], rcx
	mov QWORD PTR [rsp+312], rcx
	mov QWORD PTR [rsp+320], rcx
	mov QWORD PTR [rsp+328], rcx
	mov QWORD PTR [rsp+336], rcx
	mov QWORD PTR [rsp+344], rcx
	mov QWORD PTR [rsp+352], rcx
	mov QWORD PTR [rsp+360], rcx
	mov QWORD PTR [rsp+368], rcx
	mov QWORD PTR [rsp+376], rcx
	mov QWORD PTR [rsp+384], rcx
	mov QWORD PTR [rsp+392], rcx
	mov QWORD PTR [rsp+400], rcx
	mov QWORD PTR [rsp+408], rcx
	mov QWORD PTR [rsp+416], rcx
	mov QWORD PTR [rsp+424], rcx
	mov QWORD PTR [rsp+432], rcx
	mov QWORD PTR [rsp+440], rcx
	mov QWORD PTR [rsp+448], rcx
	mov QWORD PTR [rsp+456], rcx
	mov QWORD PTR [rsp+464], rcx
	mov QWORD PTR [rsp+472], rcx
	mov QWORD PTR [rsp+480], rcx
	mov QWORD PTR [rsp+488], rcx
	mov QWORD PTR [rsp+496], rcx
	mov QWORD PTR [rsp+504], rcx
	mov QWORD PTR [rsp+512], rcx
	mov QWORD PTR [rsp+520], rcx
	mov QWORD PTR [rsp+528], rcx
	mov QWORD PTR [rsp+536], rcx
	mov QWORD PTR [rsp+544], rcx
	mov QWORD PTR [rsp+552], rcx
	mov QWORD PTR [rsp+560], rcx
	mov QWORD PTR [rsp+568], rcx
	mov QWORD PTR [rsp+576], rcx
	mov QWORD PTR [rsp+584], rcx
	mov QWORD PTR [rsp+592], rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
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
	lea rsp, [rsp-632]
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+632]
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
