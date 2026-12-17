// The functions of `src/internal/vg_slhdsa_shake_xmss_256s.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmss_256s:
	mflr %r0
	std %r0, 1184(%r3)
	std %r19, 1152(%r3)
	std %r20, 1160(%r3)
	std %r21, 1168(%r3)
	std %r22, 1176(%r3)
	addi %r19, %r3, 0
	addi %r20, %r4, 0
	addi %r21, %r5, 0
	li %r12, 0
	li %r11, 15
	lbz %r9, 1984(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1856(%r19)
	stb %r9, 1857(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1985(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1858(%r19)
	stb %r9, 1859(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1986(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1860(%r19)
	stb %r9, 1861(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1987(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1862(%r19)
	stb %r9, 1863(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1988(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1864(%r19)
	stb %r9, 1865(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1989(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1866(%r19)
	stb %r9, 1867(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1990(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1868(%r19)
	stb %r9, 1869(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1991(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1870(%r19)
	stb %r9, 1871(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1992(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1872(%r19)
	stb %r9, 1873(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1993(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1874(%r19)
	stb %r9, 1875(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1994(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1876(%r19)
	stb %r9, 1877(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1995(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1878(%r19)
	stb %r9, 1879(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1996(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1880(%r19)
	stb %r9, 1881(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1997(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1882(%r19)
	stb %r9, 1883(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1998(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1884(%r19)
	stb %r9, 1885(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1999(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1886(%r19)
	stb %r9, 1887(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2000(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1888(%r19)
	stb %r9, 1889(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2001(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1890(%r19)
	stb %r9, 1891(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2002(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1892(%r19)
	stb %r9, 1893(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2003(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1894(%r19)
	stb %r9, 1895(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2004(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1896(%r19)
	stb %r9, 1897(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2005(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1898(%r19)
	stb %r9, 1899(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2006(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1900(%r19)
	stb %r9, 1901(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2007(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1902(%r19)
	stb %r9, 1903(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2008(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1904(%r19)
	stb %r9, 1905(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2009(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1906(%r19)
	stb %r9, 1907(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2010(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1908(%r19)
	stb %r9, 1909(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2011(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1910(%r19)
	stb %r9, 1911(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2012(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1912(%r19)
	stb %r9, 1913(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2013(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1914(%r19)
	stb %r9, 1915(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2014(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1916(%r19)
	stb %r9, 1917(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 2015(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1918(%r19)
	stb %r9, 1919(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	li %r8, 960
	subf %r8, %r12, %r8
	rldicl %r10, %r8, 56, 8
	and %r10, %r10, %r11
	stb %r10, 1920(%r19)
	rldicl %r10, %r8, 60, 4
	and %r10, %r10, %r11
	stb %r10, 1921(%r19)
	and %r10, %r8, %r11
	stb %r10, 1922(%r19)
	li %r22, 0
20:
	addi %r3, %r19, 0
	addi %r4, %r22, 0
	addi %r5, %r20, 0
	addi %r6, %r21, 0
	bl {vg_slhdsa_shake_wots4_n32}
	addi %r22, %r22, 4
	addi %r9, %r22, -256
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	addi %r10, %r21, 2144
	li %r7, 0
	std %r7, 0(%r10)
	std %r7, 8(%r10)
	std %r7, 16(%r10)
	std %r7, 24(%r10)
	std %r7, 32(%r10)
	std %r7, 40(%r10)
	std %r7, 48(%r10)
	std %r7, 56(%r10)
	std %r7, 64(%r10)
	std %r7, 72(%r10)
	std %r7, 80(%r10)
	std %r7, 88(%r10)
	std %r7, 96(%r10)
	std %r7, 104(%r10)
	std %r7, 112(%r10)
	std %r7, 120(%r10)
	std %r7, 128(%r10)
	std %r7, 136(%r10)
	std %r7, 144(%r10)
	std %r7, 152(%r10)
	std %r7, 160(%r10)
	std %r7, 168(%r10)
	std %r7, 176(%r10)
	std %r7, 184(%r10)
	std %r7, 192(%r10)
	std %r7, 200(%r10)
	std %r7, 208(%r10)
	std %r7, 216(%r10)
	std %r7, 224(%r10)
	std %r7, 232(%r10)
	std %r7, 240(%r10)
	std %r7, 248(%r10)
	li %r9, 0
	std %r9, 1496(%r19)
	li %r9, 0
	std %r9, 1504(%r19)
	li %r9, 2
	std %r9, 1512(%r19)
	li %r9, 0
	std %r9, 1520(%r19)
	addi %r3, %r19, 0
	addi %r4, %r19, 12560
	li %r5, 256
	li %r6, 0
	addi %r7, %r10, 0
	addi %r8, %r20, 0
	bl {vg_slhdsa_shake_levels_n32}
	ld %r7, 12560(%r19)
	std %r7, 1984(%r19)
	ld %r7, 12568(%r19)
	std %r7, 1992(%r19)
	ld %r7, 12576(%r19)
	std %r7, 2000(%r19)
	ld %r7, 12584(%r19)
	std %r7, 2008(%r19)
	ld %r0, 1184(%r19)
	mtlr %r0
	ld %r20, 1160(%r19)
	ld %r21, 1168(%r19)
	ld %r22, 1176(%r19)
	ld %r19, 1152(%r19)
	blr
