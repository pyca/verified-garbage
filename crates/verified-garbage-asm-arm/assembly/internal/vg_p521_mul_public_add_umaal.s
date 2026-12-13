// The functions of `src/internal/vg_p521_mul_public_add_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_public_add_umaal:
	mov r12, r0
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #1432
	movw r3, #1432
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1648
	movw r3, #1648
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1864
	movw r2, #1288
	movw r3, #1792
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #1504
	movw r3, #1720
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #1360
	movw r3, #1648
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #2008
	movw r3, #1792
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2080
	movw r2, #1576
	movw r3, #1432
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2080
	movw r2, #2080
	movw r3, #1720
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #1936
	movw r3, #1864
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2080
	movw r2, #2080
	movw r3, #2008
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #1936]
	ldr r4, [r12, #1940]
	orr r5, r5, r4
	ldr r4, [r12, #1944]
	orr r5, r5, r4
	ldr r4, [r12, #1948]
	orr r5, r5, r4
	ldr r4, [r12, #1952]
	orr r5, r5, r4
	ldr r4, [r12, #1956]
	orr r5, r5, r4
	ldr r4, [r12, #1960]
	orr r5, r5, r4
	ldr r4, [r12, #1964]
	orr r5, r5, r4
	ldr r4, [r12, #1968]
	orr r5, r5, r4
	ldr r4, [r12, #1972]
	orr r5, r5, r4
	ldr r4, [r12, #1976]
	orr r5, r5, r4
	ldr r4, [r12, #1980]
	orr r5, r5, r4
	ldr r4, [r12, #1984]
	orr r5, r5, r4
	ldr r4, [r12, #1988]
	orr r5, r5, r4
	ldr r4, [r12, #1992]
	orr r5, r5, r4
	ldr r4, [r12, #1996]
	orr r5, r5, r4
	ldr r4, [r12, #2000]
	orr r5, r5, r4
	ldr r4, [r12, #2004]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r7, r5
	ldr r5, [r12, #1432]
	ldr r4, [r12, #1436]
	orr r5, r5, r4
	ldr r4, [r12, #1440]
	orr r5, r5, r4
	ldr r4, [r12, #1444]
	orr r5, r5, r4
	ldr r4, [r12, #1448]
	orr r5, r5, r4
	ldr r4, [r12, #1452]
	orr r5, r5, r4
	ldr r4, [r12, #1456]
	orr r5, r5, r4
	ldr r4, [r12, #1460]
	orr r5, r5, r4
	ldr r4, [r12, #1464]
	orr r5, r5, r4
	ldr r4, [r12, #1468]
	orr r5, r5, r4
	ldr r4, [r12, #1472]
	orr r5, r5, r4
	ldr r4, [r12, #1476]
	orr r5, r5, r4
	ldr r4, [r12, #1480]
	orr r5, r5, r4
	ldr r4, [r12, #1484]
	orr r5, r5, r4
	ldr r4, [r12, #1488]
	orr r5, r5, r4
	ldr r4, [r12, #1492]
	orr r5, r5, r4
	ldr r4, [r12, #1496]
	orr r5, r5, r4
	ldr r4, [r12, #1500]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r7, r7, r5
	ldr r5, [r12, #1648]
	ldr r4, [r12, #1652]
	orr r5, r5, r4
	ldr r4, [r12, #1656]
	orr r5, r5, r4
	ldr r4, [r12, #1660]
	orr r5, r5, r4
	ldr r4, [r12, #1664]
	orr r5, r5, r4
	ldr r4, [r12, #1668]
	orr r5, r5, r4
	ldr r4, [r12, #1672]
	orr r5, r5, r4
	ldr r4, [r12, #1676]
	orr r5, r5, r4
	ldr r4, [r12, #1680]
	orr r5, r5, r4
	ldr r4, [r12, #1684]
	orr r5, r5, r4
	ldr r4, [r12, #1688]
	orr r5, r5, r4
	ldr r4, [r12, #1692]
	orr r5, r5, r4
	ldr r4, [r12, #1696]
	orr r5, r5, r4
	ldr r4, [r12, #1700]
	orr r5, r5, r4
	ldr r4, [r12, #1704]
	orr r5, r5, r4
	ldr r4, [r12, #1708]
	orr r5, r5, r4
	ldr r4, [r12, #1712]
	orr r5, r5, r4
	ldr r4, [r12, #1716]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r7, r7, r5
	cmp r7, #0
	bne 20f
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1288
	movw r3, #1432
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #1432
	movw r3, #1432
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1720
	movw r3, #1432
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #1360
	movw r3, #280
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #1216]
	ldr r4, [r12, #1220]
	orr r5, r5, r4
	ldr r4, [r12, #1224]
	orr r5, r5, r4
	ldr r4, [r12, #1228]
	orr r5, r5, r4
	ldr r4, [r12, #1232]
	orr r5, r5, r4
	ldr r4, [r12, #1236]
	orr r5, r5, r4
	ldr r4, [r12, #1240]
	orr r5, r5, r4
	ldr r4, [r12, #1244]
	orr r5, r5, r4
	ldr r4, [r12, #1248]
	orr r5, r5, r4
	ldr r4, [r12, #1252]
	orr r5, r5, r4
	ldr r4, [r12, #1256]
	orr r5, r5, r4
	ldr r4, [r12, #1260]
	orr r5, r5, r4
	ldr r4, [r12, #1264]
	orr r5, r5, r4
	ldr r4, [r12, #1268]
	orr r5, r5, r4
	ldr r4, [r12, #1272]
	orr r5, r5, r4
	ldr r4, [r12, #1276]
	orr r5, r5, r4
	ldr r4, [r12, #1280]
	orr r5, r5, r4
	ldr r4, [r12, #1284]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r10, r5
	ldr r4, [r12, #424]
	ldr r5, [r12, #1144]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1144]
	ldr r4, [r12, #428]
	ldr r5, [r12, #1148]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1148]
	ldr r4, [r12, #432]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1152]
	ldr r4, [r12, #436]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1156]
	ldr r4, [r12, #440]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1160]
	ldr r4, [r12, #444]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1164]
	ldr r4, [r12, #448]
	ldr r5, [r12, #1168]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1168]
	ldr r4, [r12, #452]
	ldr r5, [r12, #1172]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1172]
	ldr r4, [r12, #456]
	ldr r5, [r12, #1176]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1176]
	ldr r4, [r12, #460]
	ldr r5, [r12, #1180]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1180]
	ldr r4, [r12, #464]
	ldr r5, [r12, #1184]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1184]
	ldr r4, [r12, #468]
	ldr r5, [r12, #1188]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1188]
	ldr r4, [r12, #472]
	ldr r5, [r12, #1192]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1192]
	ldr r4, [r12, #476]
	ldr r5, [r12, #1196]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1196]
	ldr r4, [r12, #480]
	ldr r5, [r12, #1200]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1200]
	ldr r4, [r12, #484]
	ldr r5, [r12, #1204]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1204]
	ldr r4, [r12, #488]
	ldr r5, [r12, #1208]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1208]
	ldr r4, [r12, #492]
	ldr r5, [r12, #1212]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1212]
	mov r10, lr
	mov r0, r12
	movw r1, #1288
	movw r2, #1504
	movw r3, #1648
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #1648
	movw r3, #1648
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1432
	movw r2, #1720
	movw r3, #1648
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #1576
	movw r3, #280
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #1432]
	ldr r4, [r12, #1436]
	orr r5, r5, r4
	ldr r4, [r12, #1440]
	orr r5, r5, r4
	ldr r4, [r12, #1444]
	orr r5, r5, r4
	ldr r4, [r12, #1448]
	orr r5, r5, r4
	ldr r4, [r12, #1452]
	orr r5, r5, r4
	ldr r4, [r12, #1456]
	orr r5, r5, r4
	ldr r4, [r12, #1460]
	orr r5, r5, r4
	ldr r4, [r12, #1464]
	orr r5, r5, r4
	ldr r4, [r12, #1468]
	orr r5, r5, r4
	ldr r4, [r12, #1472]
	orr r5, r5, r4
	ldr r4, [r12, #1476]
	orr r5, r5, r4
	ldr r4, [r12, #1480]
	orr r5, r5, r4
	ldr r4, [r12, #1484]
	orr r5, r5, r4
	ldr r4, [r12, #1488]
	orr r5, r5, r4
	ldr r4, [r12, #1492]
	orr r5, r5, r4
	ldr r4, [r12, #1496]
	orr r5, r5, r4
	ldr r4, [r12, #1500]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r10, r5
	ldr r4, [r12, #424]
	ldr r5, [r12, #1360]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1360]
	ldr r4, [r12, #428]
	ldr r5, [r12, #1364]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1364]
	ldr r4, [r12, #432]
	ldr r5, [r12, #1368]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1368]
	ldr r4, [r12, #436]
	ldr r5, [r12, #1372]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1372]
	ldr r4, [r12, #440]
	ldr r5, [r12, #1376]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1376]
	ldr r4, [r12, #444]
	ldr r5, [r12, #1380]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1380]
	ldr r4, [r12, #448]
	ldr r5, [r12, #1384]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1384]
	ldr r4, [r12, #452]
	ldr r5, [r12, #1388]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1388]
	ldr r4, [r12, #456]
	ldr r5, [r12, #1392]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1392]
	ldr r4, [r12, #460]
	ldr r5, [r12, #1396]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1396]
	ldr r4, [r12, #464]
	ldr r5, [r12, #1400]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1400]
	ldr r4, [r12, #468]
	ldr r5, [r12, #1404]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1404]
	ldr r4, [r12, #472]
	ldr r5, [r12, #1408]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1408]
	ldr r4, [r12, #476]
	ldr r5, [r12, #1412]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1412]
	ldr r4, [r12, #480]
	ldr r5, [r12, #1416]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1416]
	ldr r4, [r12, #484]
	ldr r5, [r12, #1420]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1420]
	ldr r4, [r12, #488]
	ldr r5, [r12, #1424]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1424]
	ldr r4, [r12, #492]
	ldr r5, [r12, #1428]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1428]
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #1072
	movw r3, #1288
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1144
	movw r3, #1360
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1864
	movw r2, #1216
	movw r3, #1432
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #1072
	movw r3, #1144
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #1288
	movw r3, #1360
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #1936
	movw r3, #2008
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #1720
	movw r3, #1792
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #1936
	movw r3, #2008
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #1072
	movw r3, #1216
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2080
	movw r2, #1288
	movw r3, #1432
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #2008
	movw r3, #2080
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2080
	movw r2, #1720
	movw r3, #1864
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #2008
	movw r3, #2080
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2080
	movw r2, #1144
	movw r3, #1216
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #1360
	movw r3, #1432
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2080
	movw r2, #2080
	movw r3, #1504
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #1792
	movw r3, #1864
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2080
	movw r2, #2080
	movw r3, #1504
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1648
	movw r2, #496
	movw r3, #2008
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #568
	movw r3, #1864
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1648
	movw r2, #1504
	movw r3, #1648
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #1792
	movw r3, #1648
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1648
	movw r2, #1792
	movw r3, #1648
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1576
	movw r2, #1504
	movw r3, #1648
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1720
	movw r3, #1720
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1792
	movw r3, #1720
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1864
	movw r2, #496
	movw r3, #1864
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #568
	movw r3, #2008
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1792
	movw r3, #1864
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1864
	movw r2, #1720
	movw r3, #1864
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1864
	movw r2, #496
	movw r3, #1864
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #2008
	movw r3, #1864
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #1792
	movw r3, #2008
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1576
	movw r2, #1576
	movw r3, #1720
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #2080
	movw r3, #2008
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #1936
	movw r3, #1504
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #1504
	movw r3, #1720
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #1936
	movw r3, #1792
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1648
	movw r2, #2080
	movw r3, #1648
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1648
	movw r2, #1648
	movw r3, #1720
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1504
	movw r3, #1648
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #1648
	movw r3, #1648
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #1576
	movw r3, #1720
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1648
	movw r3, #280
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	b 21f
20:
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #1936
	movw r3, #1936
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1720
	movw r3, #1936
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1864
	movw r2, #1864
	movw r3, #1720
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #2080
	movw r3, #2080
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1072
	movw r3, #1792
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1072
	movw r3, #1864
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1072
	movw r3, #1864
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #1864
	movw r3, #1072
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #2080
	movw r3, #1144
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #2008
	movw r3, #1792
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #1144
	movw r3, #2008
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1432
	movw r3, #1648
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1216
	movw r3, #1936
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
21:
	bx lr
	.p2align 6
