// The functions of `src/ec_brainpoolp512r1.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp512r1_public_key:
	mov r12, r2
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov lr, r0
	ldr r4, [r1, #60]
	rev r4, r4
	str r4, [r12, #2048]
	ldr r4, [r1, #56]
	rev r4, r4
	str r4, [r12, #2052]
	ldr r4, [r1, #52]
	rev r4, r4
	str r4, [r12, #2056]
	ldr r4, [r1, #48]
	rev r4, r4
	str r4, [r12, #2060]
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #2064]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #2068]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #2072]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #2076]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #2080]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #2084]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #2088]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #2092]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #2096]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #2100]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #2104]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #2108]
	ldr r4, [r1, #60]
	rev r4, r4
	str r4, [r12, #2112]
	ldr r4, [r1, #56]
	rev r4, r4
	str r4, [r12, #2116]
	ldr r4, [r1, #52]
	rev r4, r4
	str r4, [r12, #2120]
	ldr r4, [r1, #48]
	rev r4, r4
	str r4, [r12, #2124]
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #2128]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #2132]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #2136]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #2140]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #2144]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #2148]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #2152]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #2156]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #2160]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #2164]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #2168]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #2172]
	ldr r4, [r1, #60]
	rev r4, r4
	str r4, [r12, #2176]
	ldr r4, [r1, #56]
	rev r4, r4
	str r4, [r12, #2180]
	ldr r4, [r1, #52]
	rev r4, r4
	str r4, [r12, #2184]
	ldr r4, [r1, #48]
	rev r4, r4
	str r4, [r12, #2188]
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #2192]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #2196]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #2200]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #2204]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #2208]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #2212]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #2216]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #2220]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #2224]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #2228]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #2232]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #2236]
	movw r10, #:lower16:({VG_BRAINPOOLP512R1_FRAME_CONSTS}
	movt r10, #:upper16:({VG_BRAINPOOLP512R1_FRAME_CONSTS}
2:
	add r10, pc
3:
	mov r9, r12
	mov r11, #17
20:
	sub r11, r11, #1
	ldr r4, [r10, #0]
	ldr r5, [r10, #4]
	str r4, [r9, #64]
	str r5, [r9, #68]
	ldr r4, [r10, #8]
	ldr r5, [r10, #12]
	str r4, [r9, #72]
	str r5, [r9, #76]
	ldr r4, [r10, #16]
	ldr r5, [r10, #20]
	str r4, [r9, #80]
	str r5, [r9, #84]
	ldr r4, [r10, #24]
	ldr r5, [r10, #28]
	str r4, [r9, #88]
	str r5, [r9, #92]
	ldr r4, [r10, #32]
	ldr r5, [r10, #36]
	str r4, [r9, #96]
	str r5, [r9, #100]
	ldr r4, [r10, #40]
	ldr r5, [r10, #44]
	str r4, [r9, #104]
	str r5, [r9, #108]
	ldr r4, [r10, #48]
	ldr r5, [r10, #52]
	str r4, [r9, #112]
	str r5, [r9, #116]
	ldr r4, [r10, #56]
	ldr r5, [r10, #60]
	str r4, [r9, #120]
	str r5, [r9, #124]
	add r10, r10, #64
	add r9, r9, #64
	cmp r11, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #2880]
	mov r11, #64
21:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #2048]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #0]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #2]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #3]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #4]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #5]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #6]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #7]
	cmp r11, #0
	bne 21b
	mov r11, #64
22:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #832]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #512]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #513]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #514]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #515]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #516]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #517]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #518]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #519]
	cmp r11, #0
	bne 22b
	mov r11, #64
23:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #896]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #1024]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1025]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #1026]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #1027]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #1028]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #1029]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #1030]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #1031]
	cmp r11, #0
	bne 23b
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp512r1_mul_g}
	mov lr, r10
	ldr r4, [r12, #384]
	str r4, [r12, #1920]
	ldr r4, [r12, #388]
	str r4, [r12, #1924]
	ldr r4, [r12, #392]
	str r4, [r12, #1928]
	ldr r4, [r12, #396]
	str r4, [r12, #1932]
	ldr r4, [r12, #400]
	str r4, [r12, #1936]
	ldr r4, [r12, #404]
	str r4, [r12, #1940]
	ldr r4, [r12, #408]
	str r4, [r12, #1944]
	ldr r4, [r12, #412]
	str r4, [r12, #1948]
	ldr r4, [r12, #416]
	str r4, [r12, #1952]
	ldr r4, [r12, #420]
	str r4, [r12, #1956]
	ldr r4, [r12, #424]
	str r4, [r12, #1960]
	ldr r4, [r12, #428]
	str r4, [r12, #1964]
	ldr r4, [r12, #432]
	str r4, [r12, #1968]
	ldr r4, [r12, #436]
	str r4, [r12, #1972]
	ldr r4, [r12, #440]
	str r4, [r12, #1976]
	ldr r4, [r12, #444]
	str r4, [r12, #1980]
	mov r11, #512
24:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #1920
	movw r2, #1920
	movw r3, #1920
	bl {vg_brainpoolp512r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1984
	movw r2, #1920
	movw r3, #1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #512]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #1920]
	ldr r5, [r12, #1984]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1920]
	ldr r4, [r12, #1924]
	ldr r5, [r12, #1988]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1924]
	ldr r4, [r12, #1928]
	ldr r5, [r12, #1992]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1928]
	ldr r4, [r12, #1932]
	ldr r5, [r12, #1996]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1932]
	ldr r4, [r12, #1936]
	ldr r5, [r12, #2000]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1936]
	ldr r4, [r12, #1940]
	ldr r5, [r12, #2004]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1940]
	ldr r4, [r12, #1944]
	ldr r5, [r12, #2008]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1944]
	ldr r4, [r12, #1948]
	ldr r5, [r12, #2012]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1948]
	ldr r4, [r12, #1952]
	ldr r5, [r12, #2016]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1952]
	ldr r4, [r12, #1956]
	ldr r5, [r12, #2020]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1956]
	ldr r4, [r12, #1960]
	ldr r5, [r12, #2024]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1960]
	ldr r4, [r12, #1964]
	ldr r5, [r12, #2028]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1964]
	ldr r4, [r12, #1968]
	ldr r5, [r12, #2032]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1968]
	ldr r4, [r12, #1972]
	ldr r5, [r12, #2036]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1972]
	ldr r4, [r12, #1976]
	ldr r5, [r12, #2040]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1976]
	ldr r4, [r12, #1980]
	ldr r5, [r12, #2044]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1980]
	cmp r11, #0
	bne 24b
	mov r10, lr
	mov r0, r12
	movw r1, #2240
	movw r2, #960
	movw r3, #1920
	bl {vg_brainpoolp512r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2304
	movw r2, #2240
	movw r3, #320
	bl {vg_brainpoolp512r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2496
	movw r2, #1024
	movw r3, #1920
	bl {vg_brainpoolp512r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2816
	movw r2, #2496
	movw r3, #320
	bl {vg_brainpoolp512r1_mul_mod_p}
	mov lr, r10
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #2112]
	ldr r8, [r12, #128]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2116]
	ldr r8, [r12, #132]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2120]
	ldr r8, [r12, #136]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2124]
	ldr r8, [r12, #140]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2128]
	ldr r8, [r12, #144]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2132]
	ldr r8, [r12, #148]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2136]
	ldr r8, [r12, #152]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2140]
	ldr r8, [r12, #156]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2144]
	ldr r8, [r12, #160]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2148]
	ldr r8, [r12, #164]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2152]
	ldr r8, [r12, #168]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2156]
	ldr r8, [r12, #172]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2160]
	ldr r8, [r12, #176]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2164]
	ldr r8, [r12, #180]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2168]
	ldr r8, [r12, #184]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2172]
	ldr r8, [r12, #188]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	mov r9, r5
	ldr r5, [r12, #2112]
	ldr r4, [r12, #2116]
	orr r5, r5, r4
	ldr r4, [r12, #2120]
	orr r5, r5, r4
	ldr r4, [r12, #2124]
	orr r5, r5, r4
	ldr r4, [r12, #2128]
	orr r5, r5, r4
	ldr r4, [r12, #2132]
	orr r5, r5, r4
	ldr r4, [r12, #2136]
	orr r5, r5, r4
	ldr r4, [r12, #2140]
	orr r5, r5, r4
	ldr r4, [r12, #2144]
	orr r5, r5, r4
	ldr r4, [r12, #2148]
	orr r5, r5, r4
	ldr r4, [r12, #2152]
	orr r5, r5, r4
	ldr r4, [r12, #2156]
	orr r5, r5, r4
	ldr r4, [r12, #2160]
	orr r5, r5, r4
	ldr r4, [r12, #2164]
	orr r5, r5, r4
	ldr r4, [r12, #2168]
	orr r5, r5, r4
	ldr r4, [r12, #2172]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #2880]
	and r4, r4, r5
	str r4, [r12, #2880]
	ldr r5, [r12, #1088]
	ldr r4, [r12, #1092]
	orr r5, r5, r4
	ldr r4, [r12, #1096]
	orr r5, r5, r4
	ldr r4, [r12, #1100]
	orr r5, r5, r4
	ldr r4, [r12, #1104]
	orr r5, r5, r4
	ldr r4, [r12, #1108]
	orr r5, r5, r4
	ldr r4, [r12, #1112]
	orr r5, r5, r4
	ldr r4, [r12, #1116]
	orr r5, r5, r4
	ldr r4, [r12, #1120]
	orr r5, r5, r4
	ldr r4, [r12, #1124]
	orr r5, r5, r4
	ldr r4, [r12, #1128]
	orr r5, r5, r4
	ldr r4, [r12, #1132]
	orr r5, r5, r4
	ldr r4, [r12, #1136]
	orr r5, r5, r4
	ldr r4, [r12, #1140]
	orr r5, r5, r4
	ldr r4, [r12, #1144]
	orr r5, r5, r4
	ldr r4, [r12, #1148]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #2880]
	and r4, r4, r5
	str r4, [r12, #2880]
	ldr r10, [r12, #2880]
	mov r4, #4
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #2304]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #61]
	ldr r4, [r12, #2308]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #57]
	ldr r4, [r12, #2312]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #53]
	ldr r4, [r12, #2316]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #49]
	ldr r4, [r12, #2320]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #45]
	ldr r4, [r12, #2324]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #41]
	ldr r4, [r12, #2328]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #37]
	ldr r4, [r12, #2332]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #33]
	ldr r4, [r12, #2336]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #2340]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	ldr r4, [r12, #2344]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #2348]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #2352]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #2356]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #2360]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #2364]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	ldr r4, [r12, #2816]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #125]
	ldr r4, [r12, #2820]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #121]
	ldr r4, [r12, #2824]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #117]
	ldr r4, [r12, #2828]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #113]
	ldr r4, [r12, #2832]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #109]
	ldr r4, [r12, #2836]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #105]
	ldr r4, [r12, #2840]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #101]
	ldr r4, [r12, #2844]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #97]
	ldr r4, [r12, #2848]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #93]
	ldr r4, [r12, #2852]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #89]
	ldr r4, [r12, #2856]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #85]
	ldr r4, [r12, #2860]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #81]
	ldr r4, [r12, #2864]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #77]
	ldr r4, [r12, #2868]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #73]
	ldr r4, [r12, #2872]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #69]
	ldr r4, [r12, #2876]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #65]
	and r0, r10, #1
	ldr r4, [r12, #0]
	ldr r5, [r12, #4]
	ldr r6, [r12, #8]
	ldr r7, [r12, #12]
	ldr r8, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr r11, [r12, #28]
	ldr lr, [r12, #32]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_ec_brainpoolp512r1_public_key_umaal:
	mov r12, r2
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov lr, r0
	ldr r4, [r1, #60]
	rev r4, r4
	str r4, [r12, #2048]
	ldr r4, [r1, #56]
	rev r4, r4
	str r4, [r12, #2052]
	ldr r4, [r1, #52]
	rev r4, r4
	str r4, [r12, #2056]
	ldr r4, [r1, #48]
	rev r4, r4
	str r4, [r12, #2060]
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #2064]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #2068]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #2072]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #2076]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #2080]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #2084]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #2088]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #2092]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #2096]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #2100]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #2104]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #2108]
	ldr r4, [r1, #60]
	rev r4, r4
	str r4, [r12, #2112]
	ldr r4, [r1, #56]
	rev r4, r4
	str r4, [r12, #2116]
	ldr r4, [r1, #52]
	rev r4, r4
	str r4, [r12, #2120]
	ldr r4, [r1, #48]
	rev r4, r4
	str r4, [r12, #2124]
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #2128]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #2132]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #2136]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #2140]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #2144]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #2148]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #2152]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #2156]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #2160]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #2164]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #2168]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #2172]
	ldr r4, [r1, #60]
	rev r4, r4
	str r4, [r12, #2176]
	ldr r4, [r1, #56]
	rev r4, r4
	str r4, [r12, #2180]
	ldr r4, [r1, #52]
	rev r4, r4
	str r4, [r12, #2184]
	ldr r4, [r1, #48]
	rev r4, r4
	str r4, [r12, #2188]
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #2192]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #2196]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #2200]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #2204]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #2208]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #2212]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #2216]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #2220]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #2224]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #2228]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #2232]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #2236]
	movw r10, #:lower16:({VG_BRAINPOOLP512R1_FRAME_CONSTS}
	movt r10, #:upper16:({VG_BRAINPOOLP512R1_FRAME_CONSTS}
2:
	add r10, pc
3:
	mov r9, r12
	mov r11, #17
20:
	sub r11, r11, #1
	ldr r4, [r10, #0]
	ldr r5, [r10, #4]
	str r4, [r9, #64]
	str r5, [r9, #68]
	ldr r4, [r10, #8]
	ldr r5, [r10, #12]
	str r4, [r9, #72]
	str r5, [r9, #76]
	ldr r4, [r10, #16]
	ldr r5, [r10, #20]
	str r4, [r9, #80]
	str r5, [r9, #84]
	ldr r4, [r10, #24]
	ldr r5, [r10, #28]
	str r4, [r9, #88]
	str r5, [r9, #92]
	ldr r4, [r10, #32]
	ldr r5, [r10, #36]
	str r4, [r9, #96]
	str r5, [r9, #100]
	ldr r4, [r10, #40]
	ldr r5, [r10, #44]
	str r4, [r9, #104]
	str r5, [r9, #108]
	ldr r4, [r10, #48]
	ldr r5, [r10, #52]
	str r4, [r9, #112]
	str r5, [r9, #116]
	ldr r4, [r10, #56]
	ldr r5, [r10, #60]
	str r4, [r9, #120]
	str r5, [r9, #124]
	add r10, r10, #64
	add r9, r9, #64
	cmp r11, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #2880]
	mov r11, #64
21:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #2048]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #0]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #2]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #3]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #4]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #5]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #6]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #7]
	cmp r11, #0
	bne 21b
	mov r11, #64
22:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #832]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #512]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #513]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #514]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #515]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #516]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #517]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #518]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #519]
	cmp r11, #0
	bne 22b
	mov r11, #64
23:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #896]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #1024]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1025]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #1026]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #1027]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #1028]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #1029]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #1030]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #1031]
	cmp r11, #0
	bne 23b
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp512r1_mul_g_umaal}
	mov lr, r10
	ldr r4, [r12, #384]
	str r4, [r12, #1920]
	ldr r4, [r12, #388]
	str r4, [r12, #1924]
	ldr r4, [r12, #392]
	str r4, [r12, #1928]
	ldr r4, [r12, #396]
	str r4, [r12, #1932]
	ldr r4, [r12, #400]
	str r4, [r12, #1936]
	ldr r4, [r12, #404]
	str r4, [r12, #1940]
	ldr r4, [r12, #408]
	str r4, [r12, #1944]
	ldr r4, [r12, #412]
	str r4, [r12, #1948]
	ldr r4, [r12, #416]
	str r4, [r12, #1952]
	ldr r4, [r12, #420]
	str r4, [r12, #1956]
	ldr r4, [r12, #424]
	str r4, [r12, #1960]
	ldr r4, [r12, #428]
	str r4, [r12, #1964]
	ldr r4, [r12, #432]
	str r4, [r12, #1968]
	ldr r4, [r12, #436]
	str r4, [r12, #1972]
	ldr r4, [r12, #440]
	str r4, [r12, #1976]
	ldr r4, [r12, #444]
	str r4, [r12, #1980]
	mov r11, #512
24:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #1920
	movw r2, #1920
	movw r3, #1920
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1984
	movw r2, #1920
	movw r3, #1088
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #512]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #1920]
	ldr r5, [r12, #1984]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1920]
	ldr r4, [r12, #1924]
	ldr r5, [r12, #1988]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1924]
	ldr r4, [r12, #1928]
	ldr r5, [r12, #1992]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1928]
	ldr r4, [r12, #1932]
	ldr r5, [r12, #1996]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1932]
	ldr r4, [r12, #1936]
	ldr r5, [r12, #2000]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1936]
	ldr r4, [r12, #1940]
	ldr r5, [r12, #2004]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1940]
	ldr r4, [r12, #1944]
	ldr r5, [r12, #2008]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1944]
	ldr r4, [r12, #1948]
	ldr r5, [r12, #2012]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1948]
	ldr r4, [r12, #1952]
	ldr r5, [r12, #2016]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1952]
	ldr r4, [r12, #1956]
	ldr r5, [r12, #2020]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1956]
	ldr r4, [r12, #1960]
	ldr r5, [r12, #2024]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1960]
	ldr r4, [r12, #1964]
	ldr r5, [r12, #2028]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1964]
	ldr r4, [r12, #1968]
	ldr r5, [r12, #2032]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1968]
	ldr r4, [r12, #1972]
	ldr r5, [r12, #2036]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1972]
	ldr r4, [r12, #1976]
	ldr r5, [r12, #2040]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1976]
	ldr r4, [r12, #1980]
	ldr r5, [r12, #2044]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1980]
	cmp r11, #0
	bne 24b
	mov r10, lr
	mov r0, r12
	movw r1, #2240
	movw r2, #960
	movw r3, #1920
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2304
	movw r2, #2240
	movw r3, #320
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2496
	movw r2, #1024
	movw r3, #1920
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2816
	movw r2, #2496
	movw r3, #320
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #2112]
	ldr r8, [r12, #128]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2116]
	ldr r8, [r12, #132]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2120]
	ldr r8, [r12, #136]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2124]
	ldr r8, [r12, #140]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2128]
	ldr r8, [r12, #144]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2132]
	ldr r8, [r12, #148]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2136]
	ldr r8, [r12, #152]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2140]
	ldr r8, [r12, #156]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2144]
	ldr r8, [r12, #160]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2148]
	ldr r8, [r12, #164]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2152]
	ldr r8, [r12, #168]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2156]
	ldr r8, [r12, #172]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2160]
	ldr r8, [r12, #176]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2164]
	ldr r8, [r12, #180]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2168]
	ldr r8, [r12, #184]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #2172]
	ldr r8, [r12, #188]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	mov r9, r5
	ldr r5, [r12, #2112]
	ldr r4, [r12, #2116]
	orr r5, r5, r4
	ldr r4, [r12, #2120]
	orr r5, r5, r4
	ldr r4, [r12, #2124]
	orr r5, r5, r4
	ldr r4, [r12, #2128]
	orr r5, r5, r4
	ldr r4, [r12, #2132]
	orr r5, r5, r4
	ldr r4, [r12, #2136]
	orr r5, r5, r4
	ldr r4, [r12, #2140]
	orr r5, r5, r4
	ldr r4, [r12, #2144]
	orr r5, r5, r4
	ldr r4, [r12, #2148]
	orr r5, r5, r4
	ldr r4, [r12, #2152]
	orr r5, r5, r4
	ldr r4, [r12, #2156]
	orr r5, r5, r4
	ldr r4, [r12, #2160]
	orr r5, r5, r4
	ldr r4, [r12, #2164]
	orr r5, r5, r4
	ldr r4, [r12, #2168]
	orr r5, r5, r4
	ldr r4, [r12, #2172]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #2880]
	and r4, r4, r5
	str r4, [r12, #2880]
	ldr r5, [r12, #1088]
	ldr r4, [r12, #1092]
	orr r5, r5, r4
	ldr r4, [r12, #1096]
	orr r5, r5, r4
	ldr r4, [r12, #1100]
	orr r5, r5, r4
	ldr r4, [r12, #1104]
	orr r5, r5, r4
	ldr r4, [r12, #1108]
	orr r5, r5, r4
	ldr r4, [r12, #1112]
	orr r5, r5, r4
	ldr r4, [r12, #1116]
	orr r5, r5, r4
	ldr r4, [r12, #1120]
	orr r5, r5, r4
	ldr r4, [r12, #1124]
	orr r5, r5, r4
	ldr r4, [r12, #1128]
	orr r5, r5, r4
	ldr r4, [r12, #1132]
	orr r5, r5, r4
	ldr r4, [r12, #1136]
	orr r5, r5, r4
	ldr r4, [r12, #1140]
	orr r5, r5, r4
	ldr r4, [r12, #1144]
	orr r5, r5, r4
	ldr r4, [r12, #1148]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #2880]
	and r4, r4, r5
	str r4, [r12, #2880]
	ldr r10, [r12, #2880]
	mov r4, #4
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #2304]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #61]
	ldr r4, [r12, #2308]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #57]
	ldr r4, [r12, #2312]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #53]
	ldr r4, [r12, #2316]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #49]
	ldr r4, [r12, #2320]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #45]
	ldr r4, [r12, #2324]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #41]
	ldr r4, [r12, #2328]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #37]
	ldr r4, [r12, #2332]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #33]
	ldr r4, [r12, #2336]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #2340]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	ldr r4, [r12, #2344]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #2348]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #2352]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #2356]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #2360]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #2364]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	ldr r4, [r12, #2816]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #125]
	ldr r4, [r12, #2820]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #121]
	ldr r4, [r12, #2824]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #117]
	ldr r4, [r12, #2828]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #113]
	ldr r4, [r12, #2832]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #109]
	ldr r4, [r12, #2836]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #105]
	ldr r4, [r12, #2840]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #101]
	ldr r4, [r12, #2844]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #97]
	ldr r4, [r12, #2848]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #93]
	ldr r4, [r12, #2852]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #89]
	ldr r4, [r12, #2856]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #85]
	ldr r4, [r12, #2860]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #81]
	ldr r4, [r12, #2864]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #77]
	ldr r4, [r12, #2868]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #73]
	ldr r4, [r12, #2872]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #69]
	ldr r4, [r12, #2876]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #65]
	and r0, r10, #1
	ldr r4, [r12, #0]
	ldr r5, [r12, #4]
	ldr r6, [r12, #8]
	ldr r7, [r12, #12]
	ldr r8, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr r11, [r12, #28]
	ldr lr, [r12, #32]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5
