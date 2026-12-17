// The functions of `src/internal/vg_brainpoolp512r1_inv_mod_n_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_inv_mod_n_umaal:
	mov r12, r0
	str lr, [r12, #1856]
	mov lr, r10
	ldr r4, [r12, #768]
	str r4, [r12, #1920]
	ldr r4, [r12, #772]
	str r4, [r12, #1924]
	ldr r4, [r12, #776]
	str r4, [r12, #1928]
	ldr r4, [r12, #780]
	str r4, [r12, #1932]
	ldr r4, [r12, #784]
	str r4, [r12, #1936]
	ldr r4, [r12, #788]
	str r4, [r12, #1940]
	ldr r4, [r12, #792]
	str r4, [r12, #1944]
	ldr r4, [r12, #796]
	str r4, [r12, #1948]
	ldr r4, [r12, #800]
	str r4, [r12, #1952]
	ldr r4, [r12, #804]
	str r4, [r12, #1956]
	ldr r4, [r12, #808]
	str r4, [r12, #1960]
	ldr r4, [r12, #812]
	str r4, [r12, #1964]
	ldr r4, [r12, #816]
	str r4, [r12, #1968]
	ldr r4, [r12, #820]
	str r4, [r12, #1972]
	ldr r4, [r12, #824]
	str r4, [r12, #1976]
	ldr r4, [r12, #828]
	str r4, [r12, #1980]
	mov r11, #512
20:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #1920
	movw r2, #1920
	movw r3, #1920
	bl {vg_brainpoolp512r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1984
	movw r2, #1920
	movw r3, #2432
	bl {vg_brainpoolp512r1_mul_mod_n_umaal}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #1024]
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
	bne 20b
	mov r10, lr
	ldr lr, [r12, #1856]
	bx lr
	.p2align 6
