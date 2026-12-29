// The functions of `src/x448.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x448_exchange_umaal:
	push {r11, lr}
	add r11, sp, #0
	push {lr}
	push {r0}
	bl {vg_x448_umaal}
	ldr r1, [sp], #4
	movw r3, #0
	ldrb r2, [r1, #0]
	orr r3, r3, r2
	ldrb r2, [r1, #1]
	orr r3, r3, r2
	ldrb r2, [r1, #2]
	orr r3, r3, r2
	ldrb r2, [r1, #3]
	orr r3, r3, r2
	ldrb r2, [r1, #4]
	orr r3, r3, r2
	ldrb r2, [r1, #5]
	orr r3, r3, r2
	ldrb r2, [r1, #6]
	orr r3, r3, r2
	ldrb r2, [r1, #7]
	orr r3, r3, r2
	ldrb r2, [r1, #8]
	orr r3, r3, r2
	ldrb r2, [r1, #9]
	orr r3, r3, r2
	ldrb r2, [r1, #10]
	orr r3, r3, r2
	ldrb r2, [r1, #11]
	orr r3, r3, r2
	ldrb r2, [r1, #12]
	orr r3, r3, r2
	ldrb r2, [r1, #13]
	orr r3, r3, r2
	ldrb r2, [r1, #14]
	orr r3, r3, r2
	ldrb r2, [r1, #15]
	orr r3, r3, r2
	ldrb r2, [r1, #16]
	orr r3, r3, r2
	ldrb r2, [r1, #17]
	orr r3, r3, r2
	ldrb r2, [r1, #18]
	orr r3, r3, r2
	ldrb r2, [r1, #19]
	orr r3, r3, r2
	ldrb r2, [r1, #20]
	orr r3, r3, r2
	ldrb r2, [r1, #21]
	orr r3, r3, r2
	ldrb r2, [r1, #22]
	orr r3, r3, r2
	ldrb r2, [r1, #23]
	orr r3, r3, r2
	ldrb r2, [r1, #24]
	orr r3, r3, r2
	ldrb r2, [r1, #25]
	orr r3, r3, r2
	ldrb r2, [r1, #26]
	orr r3, r3, r2
	ldrb r2, [r1, #27]
	orr r3, r3, r2
	ldrb r2, [r1, #28]
	orr r3, r3, r2
	ldrb r2, [r1, #29]
	orr r3, r3, r2
	ldrb r2, [r1, #30]
	orr r3, r3, r2
	ldrb r2, [r1, #31]
	orr r3, r3, r2
	ldrb r2, [r1, #32]
	orr r3, r3, r2
	ldrb r2, [r1, #33]
	orr r3, r3, r2
	ldrb r2, [r1, #34]
	orr r3, r3, r2
	ldrb r2, [r1, #35]
	orr r3, r3, r2
	ldrb r2, [r1, #36]
	orr r3, r3, r2
	ldrb r2, [r1, #37]
	orr r3, r3, r2
	ldrb r2, [r1, #38]
	orr r3, r3, r2
	ldrb r2, [r1, #39]
	orr r3, r3, r2
	ldrb r2, [r1, #40]
	orr r3, r3, r2
	ldrb r2, [r1, #41]
	orr r3, r3, r2
	ldrb r2, [r1, #42]
	orr r3, r3, r2
	ldrb r2, [r1, #43]
	orr r3, r3, r2
	ldrb r2, [r1, #44]
	orr r3, r3, r2
	ldrb r2, [r1, #45]
	orr r3, r3, r2
	ldrb r2, [r1, #46]
	orr r3, r3, r2
	ldrb r2, [r1, #47]
	orr r3, r3, r2
	ldrb r2, [r1, #48]
	orr r3, r3, r2
	ldrb r2, [r1, #49]
	orr r3, r3, r2
	ldrb r2, [r1, #50]
	orr r3, r3, r2
	ldrb r2, [r1, #51]
	orr r3, r3, r2
	ldrb r2, [r1, #52]
	orr r3, r3, r2
	ldrb r2, [r1, #53]
	orr r3, r3, r2
	ldrb r2, [r1, #54]
	orr r3, r3, r2
	ldrb r2, [r1, #55]
	orr r3, r3, r2
	sub r3, r3, #1
	lsr r0, r3, #31
	eor r0, r0, #1
	ldr lr, [sp], #4
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #16
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_x448_base_umaal:
	push {r11, lr}
	add r11, sp, #0
	mov r3, r2
	str r4, [r3, #0]
	str r5, [r3, #4]
	str r6, [r3, #8]
	str r7, [r3, #12]
	str r8, [r3, #16]
	str r9, [r3, #20]
	str r10, [r3, #24]
	str lr, [r3, #28]
	mov r10, r0
	mov r0, r3
	movw r6, #65535
	mov r4, #0
	str r4, [r0, #64]
	str r4, [r0, #68]
	str r4, [r0, #72]
	str r4, [r0, #76]
	str r4, [r0, #80]
	str r4, [r0, #84]
	str r4, [r0, #88]
	str r4, [r0, #92]
	str r4, [r0, #96]
	str r4, [r0, #100]
	str r4, [r0, #104]
	str r4, [r0, #108]
	str r4, [r0, #112]
	str r4, [r0, #116]
	str r4, [r0, #120]
	str r4, [r0, #124]
	str r4, [r0, #128]
	str r4, [r0, #132]
	str r4, [r0, #136]
	str r4, [r0, #140]
	str r4, [r0, #144]
	str r4, [r0, #148]
	str r4, [r0, #152]
	str r4, [r0, #156]
	str r4, [r0, #160]
	str r4, [r0, #164]
	str r4, [r0, #168]
	str r4, [r0, #172]
	movw r3, #1
	str r3, [r0, #192]
	str r4, [r0, #196]
	str r4, [r0, #200]
	str r4, [r0, #204]
	str r4, [r0, #208]
	str r4, [r0, #212]
	str r4, [r0, #216]
	str r4, [r0, #220]
	str r4, [r0, #224]
	str r4, [r0, #228]
	str r4, [r0, #232]
	str r4, [r0, #236]
	str r4, [r0, #240]
	str r4, [r0, #244]
	str r4, [r0, #248]
	str r4, [r0, #252]
	str r4, [r0, #256]
	str r4, [r0, #260]
	str r4, [r0, #264]
	str r4, [r0, #268]
	str r4, [r0, #272]
	str r4, [r0, #276]
	str r4, [r0, #280]
	str r4, [r0, #284]
	str r4, [r0, #288]
	str r4, [r0, #292]
	str r4, [r0, #296]
	str r4, [r0, #300]
	movw r3, #1
	str r3, [r0, #320]
	str r4, [r0, #324]
	str r4, [r0, #328]
	str r4, [r0, #332]
	str r4, [r0, #336]
	str r4, [r0, #340]
	str r4, [r0, #344]
	str r4, [r0, #348]
	str r4, [r0, #352]
	str r4, [r0, #356]
	str r4, [r0, #360]
	str r4, [r0, #364]
	str r4, [r0, #368]
	str r4, [r0, #372]
	str r4, [r0, #376]
	str r4, [r0, #380]
	str r4, [r0, #384]
	str r4, [r0, #388]
	str r4, [r0, #392]
	str r4, [r0, #396]
	str r4, [r0, #400]
	str r4, [r0, #404]
	str r4, [r0, #408]
	str r4, [r0, #412]
	str r4, [r0, #416]
	str r4, [r0, #420]
	str r4, [r0, #424]
	str r4, [r0, #428]
	str r4, [r0, #448]
	str r4, [r0, #452]
	str r4, [r0, #456]
	str r4, [r0, #460]
	str r4, [r0, #464]
	str r4, [r0, #468]
	str r4, [r0, #472]
	str r4, [r0, #476]
	str r4, [r0, #480]
	str r4, [r0, #484]
	str r4, [r0, #488]
	str r4, [r0, #492]
	str r4, [r0, #496]
	str r4, [r0, #500]
	str r4, [r0, #504]
	str r4, [r0, #508]
	str r4, [r0, #512]
	str r4, [r0, #516]
	str r4, [r0, #520]
	str r4, [r0, #524]
	str r4, [r0, #528]
	str r4, [r0, #532]
	str r4, [r0, #536]
	str r4, [r0, #540]
	str r4, [r0, #544]
	str r4, [r0, #548]
	str r4, [r0, #552]
	str r4, [r0, #556]
	str r4, [r0, #576]
	str r4, [r0, #580]
	str r4, [r0, #584]
	str r4, [r0, #588]
	str r4, [r0, #592]
	str r4, [r0, #596]
	str r4, [r0, #600]
	str r4, [r0, #604]
	str r4, [r0, #608]
	str r4, [r0, #612]
	str r4, [r0, #616]
	str r4, [r0, #620]
	str r4, [r0, #624]
	str r4, [r0, #628]
	str r4, [r0, #632]
	str r4, [r0, #636]
	str r4, [r0, #640]
	str r4, [r0, #644]
	str r4, [r0, #648]
	str r4, [r0, #652]
	str r4, [r0, #656]
	str r4, [r0, #660]
	str r4, [r0, #664]
	str r4, [r0, #668]
	str r4, [r0, #672]
	str r4, [r0, #676]
	str r4, [r0, #680]
	str r4, [r0, #684]
	str r4, [r0, #704]
	str r4, [r0, #708]
	str r4, [r0, #712]
	str r4, [r0, #716]
	str r4, [r0, #720]
	str r4, [r0, #724]
	str r4, [r0, #728]
	str r4, [r0, #732]
	str r4, [r0, #736]
	str r4, [r0, #740]
	str r4, [r0, #744]
	str r4, [r0, #748]
	str r4, [r0, #752]
	str r4, [r0, #756]
	str r4, [r0, #760]
	str r4, [r0, #764]
	str r4, [r0, #768]
	str r4, [r0, #772]
	str r4, [r0, #776]
	str r4, [r0, #780]
	str r4, [r0, #784]
	str r4, [r0, #788]
	str r4, [r0, #792]
	str r4, [r0, #796]
	str r4, [r0, #800]
	str r4, [r0, #804]
	str r4, [r0, #808]
	str r4, [r0, #812]
	str r4, [r0, #832]
	str r4, [r0, #836]
	str r4, [r0, #840]
	str r4, [r0, #844]
	str r4, [r0, #848]
	str r4, [r0, #852]
	str r4, [r0, #856]
	str r4, [r0, #860]
	str r4, [r0, #864]
	str r4, [r0, #868]
	str r4, [r0, #872]
	str r4, [r0, #876]
	str r4, [r0, #880]
	str r4, [r0, #884]
	str r4, [r0, #888]
	str r4, [r0, #892]
	str r4, [r0, #896]
	str r4, [r0, #900]
	str r4, [r0, #904]
	str r4, [r0, #908]
	str r4, [r0, #912]
	str r4, [r0, #916]
	str r4, [r0, #920]
	str r4, [r0, #924]
	str r4, [r0, #928]
	str r4, [r0, #932]
	str r4, [r0, #936]
	str r4, [r0, #940]
	str r4, [r0, #960]
	str r4, [r0, #964]
	str r4, [r0, #968]
	str r4, [r0, #972]
	str r4, [r0, #976]
	str r4, [r0, #980]
	str r4, [r0, #984]
	str r4, [r0, #988]
	str r4, [r0, #992]
	str r4, [r0, #996]
	str r4, [r0, #1000]
	str r4, [r0, #1004]
	str r4, [r0, #1008]
	str r4, [r0, #1012]
	str r4, [r0, #1016]
	str r4, [r0, #1020]
	str r4, [r0, #1024]
	str r4, [r0, #1028]
	str r4, [r0, #1032]
	str r4, [r0, #1036]
	str r4, [r0, #1040]
	str r4, [r0, #1044]
	str r4, [r0, #1048]
	str r4, [r0, #1052]
	str r4, [r0, #1056]
	str r4, [r0, #1060]
	str r4, [r0, #1064]
	str r4, [r0, #1068]
	movw r3, #49246
	str r3, [r0, #1088]
	movw r3, #50956
	str r3, [r0, #1092]
	movw r3, #43051
	str r3, [r0, #1096]
	movw r3, #9766
	str r3, [r0, #1100]
	movw r3, #37774
	str r3, [r0, #1104]
	movw r3, #35584
	str r3, [r0, #1108]
	movw r3, #32993
	str r3, [r0, #1112]
	movw r3, #17211
	str r3, [r0, #1116]
	movw r3, #25873
	str r3, [r0, #1120]
	movw r3, #10934
	str r3, [r0, #1124]
	movw r3, #6903
	str r3, [r0, #1128]
	movw r3, #4782
	str r3, [r0, #1132]
	movw r3, #42084
	str r3, [r0, #1136]
	movw r3, #41939
	str r3, [r0, #1140]
	movw r3, #58148
	str r3, [r0, #1144]
	movw r3, #60013
	str r3, [r0, #1148]
	movw r3, #5991
	str r3, [r0, #1152]
	movw r3, #18191
	str r3, [r0, #1156]
	movw r3, #25968
	str r3, [r0, #1160]
	movw r3, #40468
	str r3, [r0, #1164]
	movw r3, #14042
	str r3, [r0, #1168]
	movw r3, #8895
	str r3, [r0, #1172]
	movw r3, #5542
	str r3, [r0, #1176]
	movw r3, #8733
	str r3, [r0, #1180]
	movw r3, #3565
	str r3, [r0, #1184]
	movw r3, #27629
	str r3, [r0, #1188]
	movw r3, #28870
	str r3, [r0, #1192]
	movw r3, #20249
	str r3, [r0, #1196]
	movw r3, #64020
	str r3, [r0, #1216]
	movw r3, #62000
	str r3, [r0, #1220]
	movw r3, #31067
	str r3, [r0, #1224]
	movw r3, #38920
	str r3, [r0, #1228]
	movw r3, #51373
	str r3, [r0, #1232]
	movw r3, #20183
	str r3, [r0, #1236]
	movw r3, #4908
	str r3, [r0, #1240]
	movw r3, #64957
	str r3, [r0, #1244]
	movw r3, #14788
	str r3, [r0, #1248]
	movw r3, #59004
	str r3, [r0, #1252]
	movw r3, #65308
	str r3, [r0, #1256]
	movw r3, #15059
	str r3, [r0, #1260]
	movw r3, #49879
	str r3, [r0, #1264]
	movw r3, #1440
	str r3, [r0, #1268]
	movw r3, #39966
	str r3, [r0, #1272]
	movw r3, #34680
	str r3, [r0, #1276]
	movw r3, #38976
	str r3, [r0, #1280]
	movw r3, #27811
	str r3, [r0, #1284]
	movw r3, #29555
	str r3, [r0, #1288]
	movw r3, #19434
	str r3, [r0, #1292]
	movw r3, #51042
	str r3, [r0, #1296]
	movw r3, #22217
	str r3, [r0, #1300]
	movw r3, #8247
	str r3, [r0, #1304]
	movw r3, #34934
	str r3, [r0, #1308]
	movw r3, #48164
	str r3, [r0, #1312]
	movw r3, #28342
	str r3, [r0, #1316]
	movw r3, #18033
	str r3, [r0, #1320]
	movw r3, #26943
	str r3, [r0, #1324]
	movw r3, #1
	str r3, [r0, #1344]
	str r4, [r0, #1348]
	str r4, [r0, #1352]
	str r4, [r0, #1356]
	str r4, [r0, #1360]
	str r4, [r0, #1364]
	str r4, [r0, #1368]
	str r4, [r0, #1372]
	str r4, [r0, #1376]
	str r4, [r0, #1380]
	str r4, [r0, #1384]
	str r4, [r0, #1388]
	str r4, [r0, #1392]
	str r4, [r0, #1396]
	str r4, [r0, #1400]
	str r4, [r0, #1404]
	str r4, [r0, #1408]
	str r4, [r0, #1412]
	str r4, [r0, #1416]
	str r4, [r0, #1420]
	str r4, [r0, #1424]
	str r4, [r0, #1428]
	str r4, [r0, #1432]
	str r4, [r0, #1436]
	str r4, [r0, #1440]
	str r4, [r0, #1444]
	str r4, [r0, #1448]
	str r4, [r0, #1452]
	movw r3, #26454
	str r3, [r0, #1472]
	movw r3, #65535
	str r3, [r0, #1476]
	movw r3, #65535
	str r3, [r0, #1480]
	movw r3, #65535
	str r3, [r0, #1484]
	movw r3, #65535
	str r3, [r0, #1488]
	movw r3, #65535
	str r3, [r0, #1492]
	movw r3, #65535
	str r3, [r0, #1496]
	movw r3, #65535
	str r3, [r0, #1500]
	movw r3, #65535
	str r3, [r0, #1504]
	movw r3, #65535
	str r3, [r0, #1508]
	movw r3, #65535
	str r3, [r0, #1512]
	movw r3, #65535
	str r3, [r0, #1516]
	movw r3, #65535
	str r3, [r0, #1520]
	movw r3, #65535
	str r3, [r0, #1524]
	movw r3, #65534
	str r3, [r0, #1528]
	movw r3, #65535
	str r3, [r0, #1532]
	movw r3, #65535
	str r3, [r0, #1536]
	movw r3, #65535
	str r3, [r0, #1540]
	movw r3, #65535
	str r3, [r0, #1544]
	movw r3, #65535
	str r3, [r0, #1548]
	movw r3, #65535
	str r3, [r0, #1552]
	movw r3, #65535
	str r3, [r0, #1556]
	movw r3, #65535
	str r3, [r0, #1560]
	movw r3, #65535
	str r3, [r0, #1564]
	movw r3, #65535
	str r3, [r0, #1568]
	movw r3, #65535
	str r3, [r0, #1572]
	movw r3, #65535
	str r3, [r0, #1576]
	movw r3, #65535
	str r3, [r0, #1580]
	str r4, [r0, #1600]
	str r4, [r0, #1604]
	str r4, [r0, #1608]
	str r4, [r0, #1612]
	str r4, [r0, #1616]
	str r4, [r0, #1620]
	str r4, [r0, #1624]
	str r4, [r0, #1628]
	str r4, [r0, #1632]
	str r4, [r0, #1636]
	str r4, [r0, #1640]
	str r4, [r0, #1644]
	str r4, [r0, #1648]
	str r4, [r0, #1652]
	str r4, [r0, #1656]
	str r4, [r0, #1660]
	str r4, [r0, #1664]
	str r4, [r0, #1668]
	str r4, [r0, #1672]
	str r4, [r0, #1676]
	str r4, [r0, #1680]
	str r4, [r0, #1684]
	str r4, [r0, #1688]
	str r4, [r0, #1692]
	str r4, [r0, #1696]
	str r4, [r0, #1700]
	str r4, [r0, #1704]
	str r4, [r0, #1708]
	str r4, [r0, #1728]
	str r4, [r0, #1732]
	str r4, [r0, #1736]
	str r4, [r0, #1740]
	str r4, [r0, #1744]
	str r4, [r0, #1748]
	str r4, [r0, #1752]
	str r4, [r0, #1756]
	str r4, [r0, #1760]
	str r4, [r0, #1764]
	str r4, [r0, #1768]
	str r4, [r0, #1772]
	str r4, [r0, #1776]
	str r4, [r0, #1780]
	str r4, [r0, #1784]
	str r4, [r0, #1788]
	str r4, [r0, #1792]
	str r4, [r0, #1796]
	str r4, [r0, #1800]
	str r4, [r0, #1804]
	str r4, [r0, #1808]
	str r4, [r0, #1812]
	str r4, [r0, #1816]
	str r4, [r0, #1820]
	str r4, [r0, #1824]
	str r4, [r0, #1828]
	str r4, [r0, #1832]
	str r4, [r0, #1836]
	str r4, [r0, #1856]
	str r4, [r0, #1860]
	str r4, [r0, #1864]
	str r4, [r0, #1868]
	str r4, [r0, #1872]
	str r4, [r0, #1876]
	str r4, [r0, #1880]
	str r4, [r0, #1884]
	str r4, [r0, #1888]
	str r4, [r0, #1892]
	str r4, [r0, #1896]
	str r4, [r0, #1900]
	str r4, [r0, #1904]
	str r4, [r0, #1908]
	str r4, [r0, #1912]
	str r4, [r0, #1916]
	str r4, [r0, #1920]
	str r4, [r0, #1924]
	str r4, [r0, #1928]
	str r4, [r0, #1932]
	str r4, [r0, #1936]
	str r4, [r0, #1940]
	str r4, [r0, #1944]
	str r4, [r0, #1948]
	str r4, [r0, #1952]
	str r4, [r0, #1956]
	str r4, [r0, #1960]
	str r4, [r0, #1964]
	str r4, [r0, #1984]
	str r4, [r0, #1988]
	str r4, [r0, #1992]
	str r4, [r0, #1996]
	str r4, [r0, #2000]
	str r4, [r0, #2004]
	str r4, [r0, #2008]
	str r4, [r0, #2012]
	str r4, [r0, #2016]
	str r4, [r0, #2020]
	str r4, [r0, #2024]
	str r4, [r0, #2028]
	str r4, [r0, #2032]
	str r4, [r0, #2036]
	str r4, [r0, #2040]
	str r4, [r0, #2044]
	str r4, [r0, #2048]
	str r4, [r0, #2052]
	str r4, [r0, #2056]
	str r4, [r0, #2060]
	str r4, [r0, #2064]
	str r4, [r0, #2068]
	str r4, [r0, #2072]
	str r4, [r0, #2076]
	str r4, [r0, #2080]
	str r4, [r0, #2084]
	str r4, [r0, #2088]
	str r4, [r0, #2092]
	str r4, [r0, #2112]
	str r4, [r0, #2116]
	str r4, [r0, #2120]
	str r4, [r0, #2124]
	str r4, [r0, #2128]
	str r4, [r0, #2132]
	str r4, [r0, #2136]
	str r4, [r0, #2140]
	str r4, [r0, #2144]
	str r4, [r0, #2148]
	str r4, [r0, #2152]
	str r4, [r0, #2156]
	str r4, [r0, #2160]
	str r4, [r0, #2164]
	str r4, [r0, #2168]
	str r4, [r0, #2172]
	str r4, [r0, #2176]
	str r4, [r0, #2180]
	str r4, [r0, #2184]
	str r4, [r0, #2188]
	str r4, [r0, #2192]
	str r4, [r0, #2196]
	str r4, [r0, #2200]
	str r4, [r0, #2204]
	str r4, [r0, #2208]
	str r4, [r0, #2212]
	str r4, [r0, #2216]
	str r4, [r0, #2220]
	str r4, [r0, #2240]
	str r4, [r0, #2244]
	str r4, [r0, #2248]
	str r4, [r0, #2252]
	str r4, [r0, #2256]
	str r4, [r0, #2260]
	str r4, [r0, #2264]
	str r4, [r0, #2268]
	str r4, [r0, #2272]
	str r4, [r0, #2276]
	str r4, [r0, #2280]
	str r4, [r0, #2284]
	str r4, [r0, #2288]
	str r4, [r0, #2292]
	str r4, [r0, #2296]
	str r4, [r0, #2300]
	str r4, [r0, #2304]
	str r4, [r0, #2308]
	str r4, [r0, #2312]
	str r4, [r0, #2316]
	str r4, [r0, #2320]
	str r4, [r0, #2324]
	str r4, [r0, #2328]
	str r4, [r0, #2332]
	str r4, [r0, #2336]
	str r4, [r0, #2340]
	str r4, [r0, #2344]
	str r4, [r0, #2348]
	str r4, [r0, #2368]
	str r4, [r0, #2372]
	str r4, [r0, #2376]
	str r4, [r0, #2380]
	str r4, [r0, #2384]
	str r4, [r0, #2388]
	str r4, [r0, #2392]
	str r4, [r0, #2396]
	str r4, [r0, #2400]
	str r4, [r0, #2404]
	str r4, [r0, #2408]
	str r4, [r0, #2412]
	str r4, [r0, #2416]
	str r4, [r0, #2420]
	str r4, [r0, #2424]
	str r4, [r0, #2428]
	str r4, [r0, #2432]
	str r4, [r0, #2436]
	str r4, [r0, #2440]
	str r4, [r0, #2444]
	str r4, [r0, #2448]
	str r4, [r0, #2452]
	str r4, [r0, #2456]
	str r4, [r0, #2460]
	str r4, [r0, #2464]
	str r4, [r0, #2468]
	str r4, [r0, #2472]
	str r4, [r0, #2476]
	str r4, [r0, #2496]
	str r4, [r0, #2500]
	str r4, [r0, #2504]
	str r4, [r0, #2508]
	str r4, [r0, #2512]
	str r4, [r0, #2516]
	str r4, [r0, #2520]
	str r4, [r0, #2524]
	str r4, [r0, #2528]
	str r4, [r0, #2532]
	str r4, [r0, #2536]
	str r4, [r0, #2540]
	str r4, [r0, #2544]
	str r4, [r0, #2548]
	str r4, [r0, #2552]
	str r4, [r0, #2556]
	str r4, [r0, #2560]
	str r4, [r0, #2564]
	str r4, [r0, #2568]
	str r4, [r0, #2572]
	str r4, [r0, #2576]
	str r4, [r0, #2580]
	str r4, [r0, #2584]
	str r4, [r0, #2588]
	str r4, [r0, #2592]
	str r4, [r0, #2596]
	str r4, [r0, #2600]
	str r4, [r0, #2604]
	str r4, [r0, #2624]
	str r4, [r0, #2628]
	str r4, [r0, #2632]
	str r4, [r0, #2636]
	str r4, [r0, #2640]
	str r4, [r0, #2644]
	str r4, [r0, #2648]
	str r4, [r0, #2652]
	str r4, [r0, #2656]
	str r4, [r0, #2660]
	str r4, [r0, #2664]
	str r4, [r0, #2668]
	str r4, [r0, #2672]
	str r4, [r0, #2676]
	str r4, [r0, #2680]
	str r4, [r0, #2684]
	str r4, [r0, #2688]
	str r4, [r0, #2692]
	str r4, [r0, #2696]
	str r4, [r0, #2700]
	str r4, [r0, #2704]
	str r4, [r0, #2708]
	str r4, [r0, #2712]
	str r4, [r0, #2716]
	str r4, [r0, #2720]
	str r4, [r0, #2724]
	str r4, [r0, #2728]
	str r4, [r0, #2732]
	str r4, [r0, #2752]
	str r4, [r0, #2756]
	str r4, [r0, #2760]
	str r4, [r0, #2764]
	str r4, [r0, #2768]
	str r4, [r0, #2772]
	str r4, [r0, #2776]
	str r4, [r0, #2780]
	str r4, [r0, #2784]
	str r4, [r0, #2788]
	str r4, [r0, #2792]
	str r4, [r0, #2796]
	str r4, [r0, #2800]
	str r4, [r0, #2804]
	str r4, [r0, #2808]
	str r4, [r0, #2812]
	str r4, [r0, #2816]
	str r4, [r0, #2820]
	str r4, [r0, #2824]
	str r4, [r0, #2828]
	str r4, [r0, #2832]
	str r4, [r0, #2836]
	str r4, [r0, #2840]
	str r4, [r0, #2844]
	str r4, [r0, #2848]
	str r4, [r0, #2852]
	str r4, [r0, #2856]
	str r4, [r0, #2860]
	mov r3, #0
	strb r3, [r0, #3520]
	strb r3, [r0, #3521]
	strb r3, [r0, #3522]
	strb r3, [r0, #3523]
	strb r3, [r0, #3524]
	strb r3, [r0, #3525]
	strb r3, [r0, #3526]
	strb r3, [r0, #3527]
	mov r8, #0
20:
	add r7, r1, r8
	ldrb r3, [r7, #0]
	add r7, r0, r8, lsl #3
	mov r2, r3
	and r2, r2, #1
	strb r2, [r7, #3072]
	lsr r2, r3, #1
	and r2, r2, #1
	strb r2, [r7, #3073]
	lsr r2, r3, #2
	and r2, r2, #1
	strb r2, [r7, #3074]
	lsr r2, r3, #3
	and r2, r2, #1
	strb r2, [r7, #3075]
	lsr r2, r3, #4
	and r2, r2, #1
	strb r2, [r7, #3076]
	lsr r2, r3, #5
	and r2, r2, #1
	strb r2, [r7, #3077]
	lsr r2, r3, #6
	and r2, r2, #1
	strb r2, [r7, #3078]
	lsr r2, r3, #7
	and r2, r2, #1
	strb r2, [r7, #3079]
	add r8, r8, #1
	cmp r8, #56
	bne 20b
	mov r3, #0
	strb r3, [r0, #3072]
	strb r3, [r0, #3073]
	mov r3, #1
	strb r3, [r0, #3519]
	movw r8, #114
21:
	sub r8, r8, #1
	movw r1, #1600
	movw r2, #64
	movw r3, #192
	bl {vg_gf448_r16_add}
	movw r1, #1600
	movw r2, #1600
	movw r3, #1600
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #1728
	movw r2, #64
	movw r3, #64
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #1856
	movw r2, #192
	movw r3, #192
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #1984
	movw r2, #1728
	movw r3, #1856
	bl {vg_gf448_r16_add}
	movw r1, #2112
	movw r2, #320
	movw r3, #320
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #2240
	movw r2, #2112
	movw r3, #2112
	bl {vg_gf448_r16_add}
	movw r1, #2240
	movw r2, #1984
	movw r3, #2240
	bl {vg_gf448_r16_sub}
	movw r1, #2368
	movw r2, #1600
	movw r3, #1984
	bl {vg_gf448_r16_sub}
	movw r1, #64
	movw r2, #2368
	movw r3, #2240
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #2496
	movw r2, #1728
	movw r3, #1856
	bl {vg_gf448_r16_sub}
	movw r1, #192
	movw r2, #1984
	movw r3, #2496
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #320
	movw r2, #1984
	movw r3, #2240
	bl {vg_gf448_r16_mul_umaal}
	add r7, r0, r8
	ldrb r5, [r7, #3414]
	ldrb r3, [r7, #3300]
	add r5, r3, r5, lsl #1
	ldrb r3, [r7, #3186]
	add r5, r3, r5, lsl #1
	ldrb r3, [r7, #3072]
	add r5, r3, r5, lsl #1
	bl {vg_ed448_comb_select}
	movw r1, #1600
	movw r2, #320
	movw r3, #1344
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #1728
	movw r2, #1600
	movw r3, #1600
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #1856
	movw r2, #64
	movw r3, #1088
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #1984
	movw r2, #192
	movw r3, #1216
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #2112
	movw r2, #1472
	movw r3, #1856
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #2112
	movw r2, #2112
	movw r3, #1984
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #2240
	movw r2, #1728
	movw r3, #2112
	bl {vg_gf448_r16_sub}
	movw r1, #2368
	movw r2, #1728
	movw r3, #2112
	bl {vg_gf448_r16_add}
	movw r1, #2496
	movw r2, #64
	movw r3, #192
	bl {vg_gf448_r16_add}
	movw r1, #2624
	movw r2, #1088
	movw r3, #1216
	bl {vg_gf448_r16_add}
	movw r1, #2496
	movw r2, #2496
	movw r3, #2624
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #2624
	movw r2, #1600
	movw r3, #2240
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #2496
	movw r2, #2496
	movw r3, #1856
	bl {vg_gf448_r16_sub}
	movw r1, #2496
	movw r2, #2496
	movw r3, #1984
	bl {vg_gf448_r16_sub}
	movw r1, #448
	movw r2, #2624
	movw r3, #2496
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #2624
	movw r2, #1600
	movw r3, #2368
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #2496
	movw r2, #1984
	movw r3, #1856
	bl {vg_gf448_r16_sub}
	movw r1, #576
	movw r2, #2624
	movw r3, #2496
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #704
	movw r2, #2240
	movw r3, #2368
	bl {vg_gf448_r16_mul_umaal}
	ldr r3, [r0, #448]
	str r3, [r0, #64]
	ldr r3, [r0, #452]
	str r3, [r0, #68]
	ldr r3, [r0, #456]
	str r3, [r0, #72]
	ldr r3, [r0, #460]
	str r3, [r0, #76]
	ldr r3, [r0, #464]
	str r3, [r0, #80]
	ldr r3, [r0, #468]
	str r3, [r0, #84]
	ldr r3, [r0, #472]
	str r3, [r0, #88]
	ldr r3, [r0, #476]
	str r3, [r0, #92]
	ldr r3, [r0, #480]
	str r3, [r0, #96]
	ldr r3, [r0, #484]
	str r3, [r0, #100]
	ldr r3, [r0, #488]
	str r3, [r0, #104]
	ldr r3, [r0, #492]
	str r3, [r0, #108]
	ldr r3, [r0, #496]
	str r3, [r0, #112]
	ldr r3, [r0, #500]
	str r3, [r0, #116]
	ldr r3, [r0, #504]
	str r3, [r0, #120]
	ldr r3, [r0, #508]
	str r3, [r0, #124]
	ldr r3, [r0, #512]
	str r3, [r0, #128]
	ldr r3, [r0, #516]
	str r3, [r0, #132]
	ldr r3, [r0, #520]
	str r3, [r0, #136]
	ldr r3, [r0, #524]
	str r3, [r0, #140]
	ldr r3, [r0, #528]
	str r3, [r0, #144]
	ldr r3, [r0, #532]
	str r3, [r0, #148]
	ldr r3, [r0, #536]
	str r3, [r0, #152]
	ldr r3, [r0, #540]
	str r3, [r0, #156]
	ldr r3, [r0, #544]
	str r3, [r0, #160]
	ldr r3, [r0, #548]
	str r3, [r0, #164]
	ldr r3, [r0, #552]
	str r3, [r0, #168]
	ldr r3, [r0, #556]
	str r3, [r0, #172]
	ldr r3, [r0, #576]
	str r3, [r0, #192]
	ldr r3, [r0, #580]
	str r3, [r0, #196]
	ldr r3, [r0, #584]
	str r3, [r0, #200]
	ldr r3, [r0, #588]
	str r3, [r0, #204]
	ldr r3, [r0, #592]
	str r3, [r0, #208]
	ldr r3, [r0, #596]
	str r3, [r0, #212]
	ldr r3, [r0, #600]
	str r3, [r0, #216]
	ldr r3, [r0, #604]
	str r3, [r0, #220]
	ldr r3, [r0, #608]
	str r3, [r0, #224]
	ldr r3, [r0, #612]
	str r3, [r0, #228]
	ldr r3, [r0, #616]
	str r3, [r0, #232]
	ldr r3, [r0, #620]
	str r3, [r0, #236]
	ldr r3, [r0, #624]
	str r3, [r0, #240]
	ldr r3, [r0, #628]
	str r3, [r0, #244]
	ldr r3, [r0, #632]
	str r3, [r0, #248]
	ldr r3, [r0, #636]
	str r3, [r0, #252]
	ldr r3, [r0, #640]
	str r3, [r0, #256]
	ldr r3, [r0, #644]
	str r3, [r0, #260]
	ldr r3, [r0, #648]
	str r3, [r0, #264]
	ldr r3, [r0, #652]
	str r3, [r0, #268]
	ldr r3, [r0, #656]
	str r3, [r0, #272]
	ldr r3, [r0, #660]
	str r3, [r0, #276]
	ldr r3, [r0, #664]
	str r3, [r0, #280]
	ldr r3, [r0, #668]
	str r3, [r0, #284]
	ldr r3, [r0, #672]
	str r3, [r0, #288]
	ldr r3, [r0, #676]
	str r3, [r0, #292]
	ldr r3, [r0, #680]
	str r3, [r0, #296]
	ldr r3, [r0, #684]
	str r3, [r0, #300]
	ldr r3, [r0, #704]
	str r3, [r0, #320]
	ldr r3, [r0, #708]
	str r3, [r0, #324]
	ldr r3, [r0, #712]
	str r3, [r0, #328]
	ldr r3, [r0, #716]
	str r3, [r0, #332]
	ldr r3, [r0, #720]
	str r3, [r0, #336]
	ldr r3, [r0, #724]
	str r3, [r0, #340]
	ldr r3, [r0, #728]
	str r3, [r0, #344]
	ldr r3, [r0, #732]
	str r3, [r0, #348]
	ldr r3, [r0, #736]
	str r3, [r0, #352]
	ldr r3, [r0, #740]
	str r3, [r0, #356]
	ldr r3, [r0, #744]
	str r3, [r0, #360]
	ldr r3, [r0, #748]
	str r3, [r0, #364]
	ldr r3, [r0, #752]
	str r3, [r0, #368]
	ldr r3, [r0, #756]
	str r3, [r0, #372]
	ldr r3, [r0, #760]
	str r3, [r0, #376]
	ldr r3, [r0, #764]
	str r3, [r0, #380]
	ldr r3, [r0, #768]
	str r3, [r0, #384]
	ldr r3, [r0, #772]
	str r3, [r0, #388]
	ldr r3, [r0, #776]
	str r3, [r0, #392]
	ldr r3, [r0, #780]
	str r3, [r0, #396]
	ldr r3, [r0, #784]
	str r3, [r0, #400]
	ldr r3, [r0, #788]
	str r3, [r0, #404]
	ldr r3, [r0, #792]
	str r3, [r0, #408]
	ldr r3, [r0, #796]
	str r3, [r0, #412]
	ldr r3, [r0, #800]
	str r3, [r0, #416]
	ldr r3, [r0, #804]
	str r3, [r0, #420]
	ldr r3, [r0, #808]
	str r3, [r0, #424]
	ldr r3, [r0, #812]
	str r3, [r0, #428]
	cmp r8, #0
	bne 21b
	movw r1, #320
	movw r2, #64
	movw r3, #64
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #192
	movw r2, #192
	movw r3, #192
	bl {vg_gf448_r16_mul_umaal}
	ldr r3, [r0, #320]
	str r3, [r0, #1856]
	ldr r3, [r0, #324]
	str r3, [r0, #1860]
	ldr r3, [r0, #328]
	str r3, [r0, #1864]
	ldr r3, [r0, #332]
	str r3, [r0, #1868]
	ldr r3, [r0, #336]
	str r3, [r0, #1872]
	ldr r3, [r0, #340]
	str r3, [r0, #1876]
	ldr r3, [r0, #344]
	str r3, [r0, #1880]
	ldr r3, [r0, #348]
	str r3, [r0, #1884]
	ldr r3, [r0, #352]
	str r3, [r0, #1888]
	ldr r3, [r0, #356]
	str r3, [r0, #1892]
	ldr r3, [r0, #360]
	str r3, [r0, #1896]
	ldr r3, [r0, #364]
	str r3, [r0, #1900]
	ldr r3, [r0, #368]
	str r3, [r0, #1904]
	ldr r3, [r0, #372]
	str r3, [r0, #1908]
	ldr r3, [r0, #376]
	str r3, [r0, #1912]
	ldr r3, [r0, #380]
	str r3, [r0, #1916]
	ldr r3, [r0, #384]
	str r3, [r0, #1920]
	ldr r3, [r0, #388]
	str r3, [r0, #1924]
	ldr r3, [r0, #392]
	str r3, [r0, #1928]
	ldr r3, [r0, #396]
	str r3, [r0, #1932]
	ldr r3, [r0, #400]
	str r3, [r0, #1936]
	ldr r3, [r0, #404]
	str r3, [r0, #1940]
	ldr r3, [r0, #408]
	str r3, [r0, #1944]
	ldr r3, [r0, #412]
	str r3, [r0, #1948]
	ldr r3, [r0, #416]
	str r3, [r0, #1952]
	ldr r3, [r0, #420]
	str r3, [r0, #1956]
	ldr r3, [r0, #424]
	str r3, [r0, #1960]
	ldr r3, [r0, #428]
	str r3, [r0, #1964]
	movw r8, #1
22:
	movw r1, #1856
	movw r2, #1856
	movw r3, #1856
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 22b
	movw r1, #1856
	movw r2, #1856
	movw r3, #320
	bl {vg_gf448_r16_mul_umaal}
	ldr r3, [r0, #1856]
	str r3, [r0, #1984]
	ldr r3, [r0, #1860]
	str r3, [r0, #1988]
	ldr r3, [r0, #1864]
	str r3, [r0, #1992]
	ldr r3, [r0, #1868]
	str r3, [r0, #1996]
	ldr r3, [r0, #1872]
	str r3, [r0, #2000]
	ldr r3, [r0, #1876]
	str r3, [r0, #2004]
	ldr r3, [r0, #1880]
	str r3, [r0, #2008]
	ldr r3, [r0, #1884]
	str r3, [r0, #2012]
	ldr r3, [r0, #1888]
	str r3, [r0, #2016]
	ldr r3, [r0, #1892]
	str r3, [r0, #2020]
	ldr r3, [r0, #1896]
	str r3, [r0, #2024]
	ldr r3, [r0, #1900]
	str r3, [r0, #2028]
	ldr r3, [r0, #1904]
	str r3, [r0, #2032]
	ldr r3, [r0, #1908]
	str r3, [r0, #2036]
	ldr r3, [r0, #1912]
	str r3, [r0, #2040]
	ldr r3, [r0, #1916]
	str r3, [r0, #2044]
	ldr r3, [r0, #1920]
	str r3, [r0, #2048]
	ldr r3, [r0, #1924]
	str r3, [r0, #2052]
	ldr r3, [r0, #1928]
	str r3, [r0, #2056]
	ldr r3, [r0, #1932]
	str r3, [r0, #2060]
	ldr r3, [r0, #1936]
	str r3, [r0, #2064]
	ldr r3, [r0, #1940]
	str r3, [r0, #2068]
	ldr r3, [r0, #1944]
	str r3, [r0, #2072]
	ldr r3, [r0, #1948]
	str r3, [r0, #2076]
	ldr r3, [r0, #1952]
	str r3, [r0, #2080]
	ldr r3, [r0, #1956]
	str r3, [r0, #2084]
	ldr r3, [r0, #1960]
	str r3, [r0, #2088]
	ldr r3, [r0, #1964]
	str r3, [r0, #2092]
	movw r8, #2
23:
	movw r1, #1984
	movw r2, #1984
	movw r3, #1984
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 23b
	movw r1, #1984
	movw r2, #1984
	movw r3, #1856
	bl {vg_gf448_r16_mul_umaal}
	ldr r3, [r0, #1984]
	str r3, [r0, #2112]
	ldr r3, [r0, #1988]
	str r3, [r0, #2116]
	ldr r3, [r0, #1992]
	str r3, [r0, #2120]
	ldr r3, [r0, #1996]
	str r3, [r0, #2124]
	ldr r3, [r0, #2000]
	str r3, [r0, #2128]
	ldr r3, [r0, #2004]
	str r3, [r0, #2132]
	ldr r3, [r0, #2008]
	str r3, [r0, #2136]
	ldr r3, [r0, #2012]
	str r3, [r0, #2140]
	ldr r3, [r0, #2016]
	str r3, [r0, #2144]
	ldr r3, [r0, #2020]
	str r3, [r0, #2148]
	ldr r3, [r0, #2024]
	str r3, [r0, #2152]
	ldr r3, [r0, #2028]
	str r3, [r0, #2156]
	ldr r3, [r0, #2032]
	str r3, [r0, #2160]
	ldr r3, [r0, #2036]
	str r3, [r0, #2164]
	ldr r3, [r0, #2040]
	str r3, [r0, #2168]
	ldr r3, [r0, #2044]
	str r3, [r0, #2172]
	ldr r3, [r0, #2048]
	str r3, [r0, #2176]
	ldr r3, [r0, #2052]
	str r3, [r0, #2180]
	ldr r3, [r0, #2056]
	str r3, [r0, #2184]
	ldr r3, [r0, #2060]
	str r3, [r0, #2188]
	ldr r3, [r0, #2064]
	str r3, [r0, #2192]
	ldr r3, [r0, #2068]
	str r3, [r0, #2196]
	ldr r3, [r0, #2072]
	str r3, [r0, #2200]
	ldr r3, [r0, #2076]
	str r3, [r0, #2204]
	ldr r3, [r0, #2080]
	str r3, [r0, #2208]
	ldr r3, [r0, #2084]
	str r3, [r0, #2212]
	ldr r3, [r0, #2088]
	str r3, [r0, #2216]
	ldr r3, [r0, #2092]
	str r3, [r0, #2220]
	movw r8, #4
24:
	movw r1, #2112
	movw r2, #2112
	movw r3, #2112
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 24b
	movw r1, #2112
	movw r2, #2112
	movw r3, #1984
	bl {vg_gf448_r16_mul_umaal}
	ldr r3, [r0, #2112]
	str r3, [r0, #2240]
	ldr r3, [r0, #2116]
	str r3, [r0, #2244]
	ldr r3, [r0, #2120]
	str r3, [r0, #2248]
	ldr r3, [r0, #2124]
	str r3, [r0, #2252]
	ldr r3, [r0, #2128]
	str r3, [r0, #2256]
	ldr r3, [r0, #2132]
	str r3, [r0, #2260]
	ldr r3, [r0, #2136]
	str r3, [r0, #2264]
	ldr r3, [r0, #2140]
	str r3, [r0, #2268]
	ldr r3, [r0, #2144]
	str r3, [r0, #2272]
	ldr r3, [r0, #2148]
	str r3, [r0, #2276]
	ldr r3, [r0, #2152]
	str r3, [r0, #2280]
	ldr r3, [r0, #2156]
	str r3, [r0, #2284]
	ldr r3, [r0, #2160]
	str r3, [r0, #2288]
	ldr r3, [r0, #2164]
	str r3, [r0, #2292]
	ldr r3, [r0, #2168]
	str r3, [r0, #2296]
	ldr r3, [r0, #2172]
	str r3, [r0, #2300]
	ldr r3, [r0, #2176]
	str r3, [r0, #2304]
	ldr r3, [r0, #2180]
	str r3, [r0, #2308]
	ldr r3, [r0, #2184]
	str r3, [r0, #2312]
	ldr r3, [r0, #2188]
	str r3, [r0, #2316]
	ldr r3, [r0, #2192]
	str r3, [r0, #2320]
	ldr r3, [r0, #2196]
	str r3, [r0, #2324]
	ldr r3, [r0, #2200]
	str r3, [r0, #2328]
	ldr r3, [r0, #2204]
	str r3, [r0, #2332]
	ldr r3, [r0, #2208]
	str r3, [r0, #2336]
	ldr r3, [r0, #2212]
	str r3, [r0, #2340]
	ldr r3, [r0, #2216]
	str r3, [r0, #2344]
	ldr r3, [r0, #2220]
	str r3, [r0, #2348]
	movw r8, #8
25:
	movw r1, #2240
	movw r2, #2240
	movw r3, #2240
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 25b
	movw r1, #2240
	movw r2, #2240
	movw r3, #2112
	bl {vg_gf448_r16_mul_umaal}
	ldr r3, [r0, #2240]
	str r3, [r0, #2368]
	ldr r3, [r0, #2244]
	str r3, [r0, #2372]
	ldr r3, [r0, #2248]
	str r3, [r0, #2376]
	ldr r3, [r0, #2252]
	str r3, [r0, #2380]
	ldr r3, [r0, #2256]
	str r3, [r0, #2384]
	ldr r3, [r0, #2260]
	str r3, [r0, #2388]
	ldr r3, [r0, #2264]
	str r3, [r0, #2392]
	ldr r3, [r0, #2268]
	str r3, [r0, #2396]
	ldr r3, [r0, #2272]
	str r3, [r0, #2400]
	ldr r3, [r0, #2276]
	str r3, [r0, #2404]
	ldr r3, [r0, #2280]
	str r3, [r0, #2408]
	ldr r3, [r0, #2284]
	str r3, [r0, #2412]
	ldr r3, [r0, #2288]
	str r3, [r0, #2416]
	ldr r3, [r0, #2292]
	str r3, [r0, #2420]
	ldr r3, [r0, #2296]
	str r3, [r0, #2424]
	ldr r3, [r0, #2300]
	str r3, [r0, #2428]
	ldr r3, [r0, #2304]
	str r3, [r0, #2432]
	ldr r3, [r0, #2308]
	str r3, [r0, #2436]
	ldr r3, [r0, #2312]
	str r3, [r0, #2440]
	ldr r3, [r0, #2316]
	str r3, [r0, #2444]
	ldr r3, [r0, #2320]
	str r3, [r0, #2448]
	ldr r3, [r0, #2324]
	str r3, [r0, #2452]
	ldr r3, [r0, #2328]
	str r3, [r0, #2456]
	ldr r3, [r0, #2332]
	str r3, [r0, #2460]
	ldr r3, [r0, #2336]
	str r3, [r0, #2464]
	ldr r3, [r0, #2340]
	str r3, [r0, #2468]
	ldr r3, [r0, #2344]
	str r3, [r0, #2472]
	ldr r3, [r0, #2348]
	str r3, [r0, #2476]
	movw r8, #16
26:
	movw r1, #2368
	movw r2, #2368
	movw r3, #2368
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 26b
	movw r1, #2368
	movw r2, #2368
	movw r3, #2240
	bl {vg_gf448_r16_mul_umaal}
	ldr r3, [r0, #2368]
	str r3, [r0, #2496]
	ldr r3, [r0, #2372]
	str r3, [r0, #2500]
	ldr r3, [r0, #2376]
	str r3, [r0, #2504]
	ldr r3, [r0, #2380]
	str r3, [r0, #2508]
	ldr r3, [r0, #2384]
	str r3, [r0, #2512]
	ldr r3, [r0, #2388]
	str r3, [r0, #2516]
	ldr r3, [r0, #2392]
	str r3, [r0, #2520]
	ldr r3, [r0, #2396]
	str r3, [r0, #2524]
	ldr r3, [r0, #2400]
	str r3, [r0, #2528]
	ldr r3, [r0, #2404]
	str r3, [r0, #2532]
	ldr r3, [r0, #2408]
	str r3, [r0, #2536]
	ldr r3, [r0, #2412]
	str r3, [r0, #2540]
	ldr r3, [r0, #2416]
	str r3, [r0, #2544]
	ldr r3, [r0, #2420]
	str r3, [r0, #2548]
	ldr r3, [r0, #2424]
	str r3, [r0, #2552]
	ldr r3, [r0, #2428]
	str r3, [r0, #2556]
	ldr r3, [r0, #2432]
	str r3, [r0, #2560]
	ldr r3, [r0, #2436]
	str r3, [r0, #2564]
	ldr r3, [r0, #2440]
	str r3, [r0, #2568]
	ldr r3, [r0, #2444]
	str r3, [r0, #2572]
	ldr r3, [r0, #2448]
	str r3, [r0, #2576]
	ldr r3, [r0, #2452]
	str r3, [r0, #2580]
	ldr r3, [r0, #2456]
	str r3, [r0, #2584]
	ldr r3, [r0, #2460]
	str r3, [r0, #2588]
	ldr r3, [r0, #2464]
	str r3, [r0, #2592]
	ldr r3, [r0, #2468]
	str r3, [r0, #2596]
	ldr r3, [r0, #2472]
	str r3, [r0, #2600]
	ldr r3, [r0, #2476]
	str r3, [r0, #2604]
	movw r8, #32
27:
	movw r1, #2496
	movw r2, #2496
	movw r3, #2496
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 27b
	movw r1, #2496
	movw r2, #2496
	movw r3, #2368
	bl {vg_gf448_r16_mul_umaal}
	ldr r3, [r0, #2496]
	str r3, [r0, #2624]
	ldr r3, [r0, #2500]
	str r3, [r0, #2628]
	ldr r3, [r0, #2504]
	str r3, [r0, #2632]
	ldr r3, [r0, #2508]
	str r3, [r0, #2636]
	ldr r3, [r0, #2512]
	str r3, [r0, #2640]
	ldr r3, [r0, #2516]
	str r3, [r0, #2644]
	ldr r3, [r0, #2520]
	str r3, [r0, #2648]
	ldr r3, [r0, #2524]
	str r3, [r0, #2652]
	ldr r3, [r0, #2528]
	str r3, [r0, #2656]
	ldr r3, [r0, #2532]
	str r3, [r0, #2660]
	ldr r3, [r0, #2536]
	str r3, [r0, #2664]
	ldr r3, [r0, #2540]
	str r3, [r0, #2668]
	ldr r3, [r0, #2544]
	str r3, [r0, #2672]
	ldr r3, [r0, #2548]
	str r3, [r0, #2676]
	ldr r3, [r0, #2552]
	str r3, [r0, #2680]
	ldr r3, [r0, #2556]
	str r3, [r0, #2684]
	ldr r3, [r0, #2560]
	str r3, [r0, #2688]
	ldr r3, [r0, #2564]
	str r3, [r0, #2692]
	ldr r3, [r0, #2568]
	str r3, [r0, #2696]
	ldr r3, [r0, #2572]
	str r3, [r0, #2700]
	ldr r3, [r0, #2576]
	str r3, [r0, #2704]
	ldr r3, [r0, #2580]
	str r3, [r0, #2708]
	ldr r3, [r0, #2584]
	str r3, [r0, #2712]
	ldr r3, [r0, #2588]
	str r3, [r0, #2716]
	ldr r3, [r0, #2592]
	str r3, [r0, #2720]
	ldr r3, [r0, #2596]
	str r3, [r0, #2724]
	ldr r3, [r0, #2600]
	str r3, [r0, #2728]
	ldr r3, [r0, #2604]
	str r3, [r0, #2732]
	movw r8, #64
28:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 28b
	movw r1, #2624
	movw r2, #2624
	movw r3, #2496
	bl {vg_gf448_r16_mul_umaal}
	movw r8, #64
29:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 29b
	movw r1, #2624
	movw r2, #2624
	movw r3, #2496
	bl {vg_gf448_r16_mul_umaal}
	movw r8, #16
210:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 210b
	movw r1, #2624
	movw r2, #2624
	movw r3, #2240
	bl {vg_gf448_r16_mul_umaal}
	movw r8, #8
211:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 211b
	movw r1, #2624
	movw r2, #2624
	movw r3, #2112
	bl {vg_gf448_r16_mul_umaal}
	movw r8, #4
212:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 212b
	movw r1, #2624
	movw r2, #2624
	movw r3, #1984
	bl {vg_gf448_r16_mul_umaal}
	movw r8, #2
213:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 213b
	movw r1, #2624
	movw r2, #2624
	movw r3, #1856
	bl {vg_gf448_r16_mul_umaal}
	ldr r3, [r0, #2624]
	str r3, [r0, #2752]
	ldr r3, [r0, #2628]
	str r3, [r0, #2756]
	ldr r3, [r0, #2632]
	str r3, [r0, #2760]
	ldr r3, [r0, #2636]
	str r3, [r0, #2764]
	ldr r3, [r0, #2640]
	str r3, [r0, #2768]
	ldr r3, [r0, #2644]
	str r3, [r0, #2772]
	ldr r3, [r0, #2648]
	str r3, [r0, #2776]
	ldr r3, [r0, #2652]
	str r3, [r0, #2780]
	ldr r3, [r0, #2656]
	str r3, [r0, #2784]
	ldr r3, [r0, #2660]
	str r3, [r0, #2788]
	ldr r3, [r0, #2664]
	str r3, [r0, #2792]
	ldr r3, [r0, #2668]
	str r3, [r0, #2796]
	ldr r3, [r0, #2672]
	str r3, [r0, #2800]
	ldr r3, [r0, #2676]
	str r3, [r0, #2804]
	ldr r3, [r0, #2680]
	str r3, [r0, #2808]
	ldr r3, [r0, #2684]
	str r3, [r0, #2812]
	ldr r3, [r0, #2688]
	str r3, [r0, #2816]
	ldr r3, [r0, #2692]
	str r3, [r0, #2820]
	ldr r3, [r0, #2696]
	str r3, [r0, #2824]
	ldr r3, [r0, #2700]
	str r3, [r0, #2828]
	ldr r3, [r0, #2704]
	str r3, [r0, #2832]
	ldr r3, [r0, #2708]
	str r3, [r0, #2836]
	ldr r3, [r0, #2712]
	str r3, [r0, #2840]
	ldr r3, [r0, #2716]
	str r3, [r0, #2844]
	ldr r3, [r0, #2720]
	str r3, [r0, #2848]
	ldr r3, [r0, #2724]
	str r3, [r0, #2852]
	ldr r3, [r0, #2728]
	str r3, [r0, #2856]
	ldr r3, [r0, #2732]
	str r3, [r0, #2860]
	movw r8, #1
214:
	movw r1, #2752
	movw r2, #2752
	movw r3, #2752
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 214b
	movw r1, #2752
	movw r2, #2752
	movw r3, #320
	bl {vg_gf448_r16_mul_umaal}
	movw r8, #225
215:
	movw r1, #2752
	movw r2, #2752
	movw r3, #2752
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 215b
	movw r8, #2
216:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul_umaal}
	subs r8, r8, #1
	bne 216b
	movw r1, #2624
	movw r2, #2624
	movw r3, #320
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #2752
	movw r2, #2752
	movw r3, #2624
	bl {vg_gf448_r16_mul_umaal}
	movw r1, #192
	movw r2, #192
	movw r3, #2752
	bl {vg_gf448_r16_mul_umaal}
	ldr r3, [r0, #192]
	str r3, [r0, #3840]
	ldr r3, [r0, #196]
	str r3, [r0, #3844]
	ldr r3, [r0, #200]
	str r3, [r0, #3848]
	ldr r3, [r0, #204]
	str r3, [r0, #3852]
	ldr r3, [r0, #208]
	str r3, [r0, #3856]
	ldr r3, [r0, #212]
	str r3, [r0, #3860]
	ldr r3, [r0, #216]
	str r3, [r0, #3864]
	ldr r3, [r0, #220]
	str r3, [r0, #3868]
	ldr r3, [r0, #224]
	str r3, [r0, #3872]
	ldr r3, [r0, #228]
	str r3, [r0, #3876]
	ldr r3, [r0, #232]
	str r3, [r0, #3880]
	ldr r3, [r0, #236]
	str r3, [r0, #3884]
	ldr r3, [r0, #240]
	str r3, [r0, #3888]
	ldr r3, [r0, #244]
	str r3, [r0, #3892]
	ldr r3, [r0, #248]
	str r3, [r0, #3896]
	ldr r3, [r0, #252]
	str r3, [r0, #3900]
	ldr r3, [r0, #256]
	str r3, [r0, #3904]
	ldr r3, [r0, #260]
	str r3, [r0, #3908]
	ldr r3, [r0, #264]
	str r3, [r0, #3912]
	ldr r3, [r0, #268]
	str r3, [r0, #3916]
	ldr r3, [r0, #272]
	str r3, [r0, #3920]
	ldr r3, [r0, #276]
	str r3, [r0, #3924]
	ldr r3, [r0, #280]
	str r3, [r0, #3928]
	ldr r3, [r0, #284]
	str r3, [r0, #3932]
	ldr r3, [r0, #288]
	str r3, [r0, #3936]
	ldr r3, [r0, #292]
	str r3, [r0, #3940]
	ldr r3, [r0, #296]
	str r3, [r0, #3944]
	ldr r3, [r0, #300]
	str r3, [r0, #3948]
	ldr r3, [r0, #3840]
	add r3, r3, #1
	str r3, [r0, #3840]
	ldr r3, [r0, #3896]
	add r3, r3, #1
	str r3, [r0, #3896]
	mov r5, #0
	ldr r3, [r0, #3840]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3840]
	lsr r5, r3, #16
	ldr r3, [r0, #3844]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3844]
	lsr r5, r3, #16
	ldr r3, [r0, #3848]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3848]
	lsr r5, r3, #16
	ldr r3, [r0, #3852]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3852]
	lsr r5, r3, #16
	ldr r3, [r0, #3856]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3856]
	lsr r5, r3, #16
	ldr r3, [r0, #3860]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3860]
	lsr r5, r3, #16
	ldr r3, [r0, #3864]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3864]
	lsr r5, r3, #16
	ldr r3, [r0, #3868]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3868]
	lsr r5, r3, #16
	ldr r3, [r0, #3872]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3872]
	lsr r5, r3, #16
	ldr r3, [r0, #3876]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3876]
	lsr r5, r3, #16
	ldr r3, [r0, #3880]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3880]
	lsr r5, r3, #16
	ldr r3, [r0, #3884]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3884]
	lsr r5, r3, #16
	ldr r3, [r0, #3888]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3888]
	lsr r5, r3, #16
	ldr r3, [r0, #3892]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3892]
	lsr r5, r3, #16
	ldr r3, [r0, #3896]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3896]
	lsr r5, r3, #16
	ldr r3, [r0, #3900]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3900]
	lsr r5, r3, #16
	ldr r3, [r0, #3904]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3904]
	lsr r5, r3, #16
	ldr r3, [r0, #3908]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3908]
	lsr r5, r3, #16
	ldr r3, [r0, #3912]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3912]
	lsr r5, r3, #16
	ldr r3, [r0, #3916]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3916]
	lsr r5, r3, #16
	ldr r3, [r0, #3920]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3920]
	lsr r5, r3, #16
	ldr r3, [r0, #3924]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3924]
	lsr r5, r3, #16
	ldr r3, [r0, #3928]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3928]
	lsr r5, r3, #16
	ldr r3, [r0, #3932]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3932]
	lsr r5, r3, #16
	ldr r3, [r0, #3936]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3936]
	lsr r5, r3, #16
	ldr r3, [r0, #3940]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3940]
	lsr r5, r3, #16
	ldr r3, [r0, #3944]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3944]
	lsr r5, r3, #16
	ldr r3, [r0, #3948]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3948]
	lsr r5, r3, #16
	mov r4, #0
	sub r4, r4, r5
	ldr r3, [r0, #192]
	ldr r2, [r0, #3840]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #192]
	ldr r3, [r0, #196]
	ldr r2, [r0, #3844]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #196]
	ldr r3, [r0, #200]
	ldr r2, [r0, #3848]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #200]
	ldr r3, [r0, #204]
	ldr r2, [r0, #3852]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #204]
	ldr r3, [r0, #208]
	ldr r2, [r0, #3856]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #208]
	ldr r3, [r0, #212]
	ldr r2, [r0, #3860]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #212]
	ldr r3, [r0, #216]
	ldr r2, [r0, #3864]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #216]
	ldr r3, [r0, #220]
	ldr r2, [r0, #3868]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #220]
	ldr r3, [r0, #224]
	ldr r2, [r0, #3872]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #224]
	ldr r3, [r0, #228]
	ldr r2, [r0, #3876]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #228]
	ldr r3, [r0, #232]
	ldr r2, [r0, #3880]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #232]
	ldr r3, [r0, #236]
	ldr r2, [r0, #3884]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #236]
	ldr r3, [r0, #240]
	ldr r2, [r0, #3888]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #240]
	ldr r3, [r0, #244]
	ldr r2, [r0, #3892]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #244]
	ldr r3, [r0, #248]
	ldr r2, [r0, #3896]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #248]
	ldr r3, [r0, #252]
	ldr r2, [r0, #3900]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #252]
	ldr r3, [r0, #256]
	ldr r2, [r0, #3904]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #256]
	ldr r3, [r0, #260]
	ldr r2, [r0, #3908]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #260]
	ldr r3, [r0, #264]
	ldr r2, [r0, #3912]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #264]
	ldr r3, [r0, #268]
	ldr r2, [r0, #3916]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #268]
	ldr r3, [r0, #272]
	ldr r2, [r0, #3920]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #272]
	ldr r3, [r0, #276]
	ldr r2, [r0, #3924]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #276]
	ldr r3, [r0, #280]
	ldr r2, [r0, #3928]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #280]
	ldr r3, [r0, #284]
	ldr r2, [r0, #3932]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #284]
	ldr r3, [r0, #288]
	ldr r2, [r0, #3936]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #288]
	ldr r3, [r0, #292]
	ldr r2, [r0, #3940]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #292]
	ldr r3, [r0, #296]
	ldr r2, [r0, #3944]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #296]
	ldr r3, [r0, #300]
	ldr r2, [r0, #3948]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #300]
	mov r12, r10
	ldr r3, [r0, #192]
	strb r3, [r12, #0]
	lsr r3, r3, #8
	strb r3, [r12, #1]
	ldr r3, [r0, #196]
	strb r3, [r12, #2]
	lsr r3, r3, #8
	strb r3, [r12, #3]
	ldr r3, [r0, #200]
	strb r3, [r12, #4]
	lsr r3, r3, #8
	strb r3, [r12, #5]
	ldr r3, [r0, #204]
	strb r3, [r12, #6]
	lsr r3, r3, #8
	strb r3, [r12, #7]
	ldr r3, [r0, #208]
	strb r3, [r12, #8]
	lsr r3, r3, #8
	strb r3, [r12, #9]
	ldr r3, [r0, #212]
	strb r3, [r12, #10]
	lsr r3, r3, #8
	strb r3, [r12, #11]
	ldr r3, [r0, #216]
	strb r3, [r12, #12]
	lsr r3, r3, #8
	strb r3, [r12, #13]
	ldr r3, [r0, #220]
	strb r3, [r12, #14]
	lsr r3, r3, #8
	strb r3, [r12, #15]
	ldr r3, [r0, #224]
	strb r3, [r12, #16]
	lsr r3, r3, #8
	strb r3, [r12, #17]
	ldr r3, [r0, #228]
	strb r3, [r12, #18]
	lsr r3, r3, #8
	strb r3, [r12, #19]
	ldr r3, [r0, #232]
	strb r3, [r12, #20]
	lsr r3, r3, #8
	strb r3, [r12, #21]
	ldr r3, [r0, #236]
	strb r3, [r12, #22]
	lsr r3, r3, #8
	strb r3, [r12, #23]
	ldr r3, [r0, #240]
	strb r3, [r12, #24]
	lsr r3, r3, #8
	strb r3, [r12, #25]
	ldr r3, [r0, #244]
	strb r3, [r12, #26]
	lsr r3, r3, #8
	strb r3, [r12, #27]
	ldr r3, [r0, #248]
	strb r3, [r12, #28]
	lsr r3, r3, #8
	strb r3, [r12, #29]
	ldr r3, [r0, #252]
	strb r3, [r12, #30]
	lsr r3, r3, #8
	strb r3, [r12, #31]
	ldr r3, [r0, #256]
	strb r3, [r12, #32]
	lsr r3, r3, #8
	strb r3, [r12, #33]
	ldr r3, [r0, #260]
	strb r3, [r12, #34]
	lsr r3, r3, #8
	strb r3, [r12, #35]
	ldr r3, [r0, #264]
	strb r3, [r12, #36]
	lsr r3, r3, #8
	strb r3, [r12, #37]
	ldr r3, [r0, #268]
	strb r3, [r12, #38]
	lsr r3, r3, #8
	strb r3, [r12, #39]
	ldr r3, [r0, #272]
	strb r3, [r12, #40]
	lsr r3, r3, #8
	strb r3, [r12, #41]
	ldr r3, [r0, #276]
	strb r3, [r12, #42]
	lsr r3, r3, #8
	strb r3, [r12, #43]
	ldr r3, [r0, #280]
	strb r3, [r12, #44]
	lsr r3, r3, #8
	strb r3, [r12, #45]
	ldr r3, [r0, #284]
	strb r3, [r12, #46]
	lsr r3, r3, #8
	strb r3, [r12, #47]
	ldr r3, [r0, #288]
	strb r3, [r12, #48]
	lsr r3, r3, #8
	strb r3, [r12, #49]
	ldr r3, [r0, #292]
	strb r3, [r12, #50]
	lsr r3, r3, #8
	strb r3, [r12, #51]
	ldr r3, [r0, #296]
	strb r3, [r12, #52]
	lsr r3, r3, #8
	strb r3, [r12, #53]
	ldr r3, [r0, #300]
	strb r3, [r12, #54]
	lsr r3, r3, #8
	strb r3, [r12, #55]
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr lr, [r0, #28]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_x448_exchange:
	push {r11, lr}
	add r11, sp, #0
	push {lr}
	push {r0}
	bl {vg_x448}
	ldr r1, [sp], #4
	movw r3, #0
	ldrb r2, [r1, #0]
	orr r3, r3, r2
	ldrb r2, [r1, #1]
	orr r3, r3, r2
	ldrb r2, [r1, #2]
	orr r3, r3, r2
	ldrb r2, [r1, #3]
	orr r3, r3, r2
	ldrb r2, [r1, #4]
	orr r3, r3, r2
	ldrb r2, [r1, #5]
	orr r3, r3, r2
	ldrb r2, [r1, #6]
	orr r3, r3, r2
	ldrb r2, [r1, #7]
	orr r3, r3, r2
	ldrb r2, [r1, #8]
	orr r3, r3, r2
	ldrb r2, [r1, #9]
	orr r3, r3, r2
	ldrb r2, [r1, #10]
	orr r3, r3, r2
	ldrb r2, [r1, #11]
	orr r3, r3, r2
	ldrb r2, [r1, #12]
	orr r3, r3, r2
	ldrb r2, [r1, #13]
	orr r3, r3, r2
	ldrb r2, [r1, #14]
	orr r3, r3, r2
	ldrb r2, [r1, #15]
	orr r3, r3, r2
	ldrb r2, [r1, #16]
	orr r3, r3, r2
	ldrb r2, [r1, #17]
	orr r3, r3, r2
	ldrb r2, [r1, #18]
	orr r3, r3, r2
	ldrb r2, [r1, #19]
	orr r3, r3, r2
	ldrb r2, [r1, #20]
	orr r3, r3, r2
	ldrb r2, [r1, #21]
	orr r3, r3, r2
	ldrb r2, [r1, #22]
	orr r3, r3, r2
	ldrb r2, [r1, #23]
	orr r3, r3, r2
	ldrb r2, [r1, #24]
	orr r3, r3, r2
	ldrb r2, [r1, #25]
	orr r3, r3, r2
	ldrb r2, [r1, #26]
	orr r3, r3, r2
	ldrb r2, [r1, #27]
	orr r3, r3, r2
	ldrb r2, [r1, #28]
	orr r3, r3, r2
	ldrb r2, [r1, #29]
	orr r3, r3, r2
	ldrb r2, [r1, #30]
	orr r3, r3, r2
	ldrb r2, [r1, #31]
	orr r3, r3, r2
	ldrb r2, [r1, #32]
	orr r3, r3, r2
	ldrb r2, [r1, #33]
	orr r3, r3, r2
	ldrb r2, [r1, #34]
	orr r3, r3, r2
	ldrb r2, [r1, #35]
	orr r3, r3, r2
	ldrb r2, [r1, #36]
	orr r3, r3, r2
	ldrb r2, [r1, #37]
	orr r3, r3, r2
	ldrb r2, [r1, #38]
	orr r3, r3, r2
	ldrb r2, [r1, #39]
	orr r3, r3, r2
	ldrb r2, [r1, #40]
	orr r3, r3, r2
	ldrb r2, [r1, #41]
	orr r3, r3, r2
	ldrb r2, [r1, #42]
	orr r3, r3, r2
	ldrb r2, [r1, #43]
	orr r3, r3, r2
	ldrb r2, [r1, #44]
	orr r3, r3, r2
	ldrb r2, [r1, #45]
	orr r3, r3, r2
	ldrb r2, [r1, #46]
	orr r3, r3, r2
	ldrb r2, [r1, #47]
	orr r3, r3, r2
	ldrb r2, [r1, #48]
	orr r3, r3, r2
	ldrb r2, [r1, #49]
	orr r3, r3, r2
	ldrb r2, [r1, #50]
	orr r3, r3, r2
	ldrb r2, [r1, #51]
	orr r3, r3, r2
	ldrb r2, [r1, #52]
	orr r3, r3, r2
	ldrb r2, [r1, #53]
	orr r3, r3, r2
	ldrb r2, [r1, #54]
	orr r3, r3, r2
	ldrb r2, [r1, #55]
	orr r3, r3, r2
	sub r3, r3, #1
	lsr r0, r3, #31
	eor r0, r0, #1
	ldr lr, [sp], #4
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #16
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_x448_base:
	push {r11, lr}
	add r11, sp, #0
	mov r3, r2
	str r4, [r3, #0]
	str r5, [r3, #4]
	str r6, [r3, #8]
	str r7, [r3, #12]
	str r8, [r3, #16]
	str r9, [r3, #20]
	str r10, [r3, #24]
	str lr, [r3, #28]
	mov r10, r0
	mov r0, r3
	movw r6, #65535
	mov r4, #0
	str r4, [r0, #64]
	str r4, [r0, #68]
	str r4, [r0, #72]
	str r4, [r0, #76]
	str r4, [r0, #80]
	str r4, [r0, #84]
	str r4, [r0, #88]
	str r4, [r0, #92]
	str r4, [r0, #96]
	str r4, [r0, #100]
	str r4, [r0, #104]
	str r4, [r0, #108]
	str r4, [r0, #112]
	str r4, [r0, #116]
	str r4, [r0, #120]
	str r4, [r0, #124]
	str r4, [r0, #128]
	str r4, [r0, #132]
	str r4, [r0, #136]
	str r4, [r0, #140]
	str r4, [r0, #144]
	str r4, [r0, #148]
	str r4, [r0, #152]
	str r4, [r0, #156]
	str r4, [r0, #160]
	str r4, [r0, #164]
	str r4, [r0, #168]
	str r4, [r0, #172]
	movw r3, #1
	str r3, [r0, #192]
	str r4, [r0, #196]
	str r4, [r0, #200]
	str r4, [r0, #204]
	str r4, [r0, #208]
	str r4, [r0, #212]
	str r4, [r0, #216]
	str r4, [r0, #220]
	str r4, [r0, #224]
	str r4, [r0, #228]
	str r4, [r0, #232]
	str r4, [r0, #236]
	str r4, [r0, #240]
	str r4, [r0, #244]
	str r4, [r0, #248]
	str r4, [r0, #252]
	str r4, [r0, #256]
	str r4, [r0, #260]
	str r4, [r0, #264]
	str r4, [r0, #268]
	str r4, [r0, #272]
	str r4, [r0, #276]
	str r4, [r0, #280]
	str r4, [r0, #284]
	str r4, [r0, #288]
	str r4, [r0, #292]
	str r4, [r0, #296]
	str r4, [r0, #300]
	movw r3, #1
	str r3, [r0, #320]
	str r4, [r0, #324]
	str r4, [r0, #328]
	str r4, [r0, #332]
	str r4, [r0, #336]
	str r4, [r0, #340]
	str r4, [r0, #344]
	str r4, [r0, #348]
	str r4, [r0, #352]
	str r4, [r0, #356]
	str r4, [r0, #360]
	str r4, [r0, #364]
	str r4, [r0, #368]
	str r4, [r0, #372]
	str r4, [r0, #376]
	str r4, [r0, #380]
	str r4, [r0, #384]
	str r4, [r0, #388]
	str r4, [r0, #392]
	str r4, [r0, #396]
	str r4, [r0, #400]
	str r4, [r0, #404]
	str r4, [r0, #408]
	str r4, [r0, #412]
	str r4, [r0, #416]
	str r4, [r0, #420]
	str r4, [r0, #424]
	str r4, [r0, #428]
	str r4, [r0, #448]
	str r4, [r0, #452]
	str r4, [r0, #456]
	str r4, [r0, #460]
	str r4, [r0, #464]
	str r4, [r0, #468]
	str r4, [r0, #472]
	str r4, [r0, #476]
	str r4, [r0, #480]
	str r4, [r0, #484]
	str r4, [r0, #488]
	str r4, [r0, #492]
	str r4, [r0, #496]
	str r4, [r0, #500]
	str r4, [r0, #504]
	str r4, [r0, #508]
	str r4, [r0, #512]
	str r4, [r0, #516]
	str r4, [r0, #520]
	str r4, [r0, #524]
	str r4, [r0, #528]
	str r4, [r0, #532]
	str r4, [r0, #536]
	str r4, [r0, #540]
	str r4, [r0, #544]
	str r4, [r0, #548]
	str r4, [r0, #552]
	str r4, [r0, #556]
	str r4, [r0, #576]
	str r4, [r0, #580]
	str r4, [r0, #584]
	str r4, [r0, #588]
	str r4, [r0, #592]
	str r4, [r0, #596]
	str r4, [r0, #600]
	str r4, [r0, #604]
	str r4, [r0, #608]
	str r4, [r0, #612]
	str r4, [r0, #616]
	str r4, [r0, #620]
	str r4, [r0, #624]
	str r4, [r0, #628]
	str r4, [r0, #632]
	str r4, [r0, #636]
	str r4, [r0, #640]
	str r4, [r0, #644]
	str r4, [r0, #648]
	str r4, [r0, #652]
	str r4, [r0, #656]
	str r4, [r0, #660]
	str r4, [r0, #664]
	str r4, [r0, #668]
	str r4, [r0, #672]
	str r4, [r0, #676]
	str r4, [r0, #680]
	str r4, [r0, #684]
	str r4, [r0, #704]
	str r4, [r0, #708]
	str r4, [r0, #712]
	str r4, [r0, #716]
	str r4, [r0, #720]
	str r4, [r0, #724]
	str r4, [r0, #728]
	str r4, [r0, #732]
	str r4, [r0, #736]
	str r4, [r0, #740]
	str r4, [r0, #744]
	str r4, [r0, #748]
	str r4, [r0, #752]
	str r4, [r0, #756]
	str r4, [r0, #760]
	str r4, [r0, #764]
	str r4, [r0, #768]
	str r4, [r0, #772]
	str r4, [r0, #776]
	str r4, [r0, #780]
	str r4, [r0, #784]
	str r4, [r0, #788]
	str r4, [r0, #792]
	str r4, [r0, #796]
	str r4, [r0, #800]
	str r4, [r0, #804]
	str r4, [r0, #808]
	str r4, [r0, #812]
	str r4, [r0, #832]
	str r4, [r0, #836]
	str r4, [r0, #840]
	str r4, [r0, #844]
	str r4, [r0, #848]
	str r4, [r0, #852]
	str r4, [r0, #856]
	str r4, [r0, #860]
	str r4, [r0, #864]
	str r4, [r0, #868]
	str r4, [r0, #872]
	str r4, [r0, #876]
	str r4, [r0, #880]
	str r4, [r0, #884]
	str r4, [r0, #888]
	str r4, [r0, #892]
	str r4, [r0, #896]
	str r4, [r0, #900]
	str r4, [r0, #904]
	str r4, [r0, #908]
	str r4, [r0, #912]
	str r4, [r0, #916]
	str r4, [r0, #920]
	str r4, [r0, #924]
	str r4, [r0, #928]
	str r4, [r0, #932]
	str r4, [r0, #936]
	str r4, [r0, #940]
	str r4, [r0, #960]
	str r4, [r0, #964]
	str r4, [r0, #968]
	str r4, [r0, #972]
	str r4, [r0, #976]
	str r4, [r0, #980]
	str r4, [r0, #984]
	str r4, [r0, #988]
	str r4, [r0, #992]
	str r4, [r0, #996]
	str r4, [r0, #1000]
	str r4, [r0, #1004]
	str r4, [r0, #1008]
	str r4, [r0, #1012]
	str r4, [r0, #1016]
	str r4, [r0, #1020]
	str r4, [r0, #1024]
	str r4, [r0, #1028]
	str r4, [r0, #1032]
	str r4, [r0, #1036]
	str r4, [r0, #1040]
	str r4, [r0, #1044]
	str r4, [r0, #1048]
	str r4, [r0, #1052]
	str r4, [r0, #1056]
	str r4, [r0, #1060]
	str r4, [r0, #1064]
	str r4, [r0, #1068]
	movw r3, #49246
	str r3, [r0, #1088]
	movw r3, #50956
	str r3, [r0, #1092]
	movw r3, #43051
	str r3, [r0, #1096]
	movw r3, #9766
	str r3, [r0, #1100]
	movw r3, #37774
	str r3, [r0, #1104]
	movw r3, #35584
	str r3, [r0, #1108]
	movw r3, #32993
	str r3, [r0, #1112]
	movw r3, #17211
	str r3, [r0, #1116]
	movw r3, #25873
	str r3, [r0, #1120]
	movw r3, #10934
	str r3, [r0, #1124]
	movw r3, #6903
	str r3, [r0, #1128]
	movw r3, #4782
	str r3, [r0, #1132]
	movw r3, #42084
	str r3, [r0, #1136]
	movw r3, #41939
	str r3, [r0, #1140]
	movw r3, #58148
	str r3, [r0, #1144]
	movw r3, #60013
	str r3, [r0, #1148]
	movw r3, #5991
	str r3, [r0, #1152]
	movw r3, #18191
	str r3, [r0, #1156]
	movw r3, #25968
	str r3, [r0, #1160]
	movw r3, #40468
	str r3, [r0, #1164]
	movw r3, #14042
	str r3, [r0, #1168]
	movw r3, #8895
	str r3, [r0, #1172]
	movw r3, #5542
	str r3, [r0, #1176]
	movw r3, #8733
	str r3, [r0, #1180]
	movw r3, #3565
	str r3, [r0, #1184]
	movw r3, #27629
	str r3, [r0, #1188]
	movw r3, #28870
	str r3, [r0, #1192]
	movw r3, #20249
	str r3, [r0, #1196]
	movw r3, #64020
	str r3, [r0, #1216]
	movw r3, #62000
	str r3, [r0, #1220]
	movw r3, #31067
	str r3, [r0, #1224]
	movw r3, #38920
	str r3, [r0, #1228]
	movw r3, #51373
	str r3, [r0, #1232]
	movw r3, #20183
	str r3, [r0, #1236]
	movw r3, #4908
	str r3, [r0, #1240]
	movw r3, #64957
	str r3, [r0, #1244]
	movw r3, #14788
	str r3, [r0, #1248]
	movw r3, #59004
	str r3, [r0, #1252]
	movw r3, #65308
	str r3, [r0, #1256]
	movw r3, #15059
	str r3, [r0, #1260]
	movw r3, #49879
	str r3, [r0, #1264]
	movw r3, #1440
	str r3, [r0, #1268]
	movw r3, #39966
	str r3, [r0, #1272]
	movw r3, #34680
	str r3, [r0, #1276]
	movw r3, #38976
	str r3, [r0, #1280]
	movw r3, #27811
	str r3, [r0, #1284]
	movw r3, #29555
	str r3, [r0, #1288]
	movw r3, #19434
	str r3, [r0, #1292]
	movw r3, #51042
	str r3, [r0, #1296]
	movw r3, #22217
	str r3, [r0, #1300]
	movw r3, #8247
	str r3, [r0, #1304]
	movw r3, #34934
	str r3, [r0, #1308]
	movw r3, #48164
	str r3, [r0, #1312]
	movw r3, #28342
	str r3, [r0, #1316]
	movw r3, #18033
	str r3, [r0, #1320]
	movw r3, #26943
	str r3, [r0, #1324]
	movw r3, #1
	str r3, [r0, #1344]
	str r4, [r0, #1348]
	str r4, [r0, #1352]
	str r4, [r0, #1356]
	str r4, [r0, #1360]
	str r4, [r0, #1364]
	str r4, [r0, #1368]
	str r4, [r0, #1372]
	str r4, [r0, #1376]
	str r4, [r0, #1380]
	str r4, [r0, #1384]
	str r4, [r0, #1388]
	str r4, [r0, #1392]
	str r4, [r0, #1396]
	str r4, [r0, #1400]
	str r4, [r0, #1404]
	str r4, [r0, #1408]
	str r4, [r0, #1412]
	str r4, [r0, #1416]
	str r4, [r0, #1420]
	str r4, [r0, #1424]
	str r4, [r0, #1428]
	str r4, [r0, #1432]
	str r4, [r0, #1436]
	str r4, [r0, #1440]
	str r4, [r0, #1444]
	str r4, [r0, #1448]
	str r4, [r0, #1452]
	movw r3, #26454
	str r3, [r0, #1472]
	movw r3, #65535
	str r3, [r0, #1476]
	movw r3, #65535
	str r3, [r0, #1480]
	movw r3, #65535
	str r3, [r0, #1484]
	movw r3, #65535
	str r3, [r0, #1488]
	movw r3, #65535
	str r3, [r0, #1492]
	movw r3, #65535
	str r3, [r0, #1496]
	movw r3, #65535
	str r3, [r0, #1500]
	movw r3, #65535
	str r3, [r0, #1504]
	movw r3, #65535
	str r3, [r0, #1508]
	movw r3, #65535
	str r3, [r0, #1512]
	movw r3, #65535
	str r3, [r0, #1516]
	movw r3, #65535
	str r3, [r0, #1520]
	movw r3, #65535
	str r3, [r0, #1524]
	movw r3, #65534
	str r3, [r0, #1528]
	movw r3, #65535
	str r3, [r0, #1532]
	movw r3, #65535
	str r3, [r0, #1536]
	movw r3, #65535
	str r3, [r0, #1540]
	movw r3, #65535
	str r3, [r0, #1544]
	movw r3, #65535
	str r3, [r0, #1548]
	movw r3, #65535
	str r3, [r0, #1552]
	movw r3, #65535
	str r3, [r0, #1556]
	movw r3, #65535
	str r3, [r0, #1560]
	movw r3, #65535
	str r3, [r0, #1564]
	movw r3, #65535
	str r3, [r0, #1568]
	movw r3, #65535
	str r3, [r0, #1572]
	movw r3, #65535
	str r3, [r0, #1576]
	movw r3, #65535
	str r3, [r0, #1580]
	str r4, [r0, #1600]
	str r4, [r0, #1604]
	str r4, [r0, #1608]
	str r4, [r0, #1612]
	str r4, [r0, #1616]
	str r4, [r0, #1620]
	str r4, [r0, #1624]
	str r4, [r0, #1628]
	str r4, [r0, #1632]
	str r4, [r0, #1636]
	str r4, [r0, #1640]
	str r4, [r0, #1644]
	str r4, [r0, #1648]
	str r4, [r0, #1652]
	str r4, [r0, #1656]
	str r4, [r0, #1660]
	str r4, [r0, #1664]
	str r4, [r0, #1668]
	str r4, [r0, #1672]
	str r4, [r0, #1676]
	str r4, [r0, #1680]
	str r4, [r0, #1684]
	str r4, [r0, #1688]
	str r4, [r0, #1692]
	str r4, [r0, #1696]
	str r4, [r0, #1700]
	str r4, [r0, #1704]
	str r4, [r0, #1708]
	str r4, [r0, #1728]
	str r4, [r0, #1732]
	str r4, [r0, #1736]
	str r4, [r0, #1740]
	str r4, [r0, #1744]
	str r4, [r0, #1748]
	str r4, [r0, #1752]
	str r4, [r0, #1756]
	str r4, [r0, #1760]
	str r4, [r0, #1764]
	str r4, [r0, #1768]
	str r4, [r0, #1772]
	str r4, [r0, #1776]
	str r4, [r0, #1780]
	str r4, [r0, #1784]
	str r4, [r0, #1788]
	str r4, [r0, #1792]
	str r4, [r0, #1796]
	str r4, [r0, #1800]
	str r4, [r0, #1804]
	str r4, [r0, #1808]
	str r4, [r0, #1812]
	str r4, [r0, #1816]
	str r4, [r0, #1820]
	str r4, [r0, #1824]
	str r4, [r0, #1828]
	str r4, [r0, #1832]
	str r4, [r0, #1836]
	str r4, [r0, #1856]
	str r4, [r0, #1860]
	str r4, [r0, #1864]
	str r4, [r0, #1868]
	str r4, [r0, #1872]
	str r4, [r0, #1876]
	str r4, [r0, #1880]
	str r4, [r0, #1884]
	str r4, [r0, #1888]
	str r4, [r0, #1892]
	str r4, [r0, #1896]
	str r4, [r0, #1900]
	str r4, [r0, #1904]
	str r4, [r0, #1908]
	str r4, [r0, #1912]
	str r4, [r0, #1916]
	str r4, [r0, #1920]
	str r4, [r0, #1924]
	str r4, [r0, #1928]
	str r4, [r0, #1932]
	str r4, [r0, #1936]
	str r4, [r0, #1940]
	str r4, [r0, #1944]
	str r4, [r0, #1948]
	str r4, [r0, #1952]
	str r4, [r0, #1956]
	str r4, [r0, #1960]
	str r4, [r0, #1964]
	str r4, [r0, #1984]
	str r4, [r0, #1988]
	str r4, [r0, #1992]
	str r4, [r0, #1996]
	str r4, [r0, #2000]
	str r4, [r0, #2004]
	str r4, [r0, #2008]
	str r4, [r0, #2012]
	str r4, [r0, #2016]
	str r4, [r0, #2020]
	str r4, [r0, #2024]
	str r4, [r0, #2028]
	str r4, [r0, #2032]
	str r4, [r0, #2036]
	str r4, [r0, #2040]
	str r4, [r0, #2044]
	str r4, [r0, #2048]
	str r4, [r0, #2052]
	str r4, [r0, #2056]
	str r4, [r0, #2060]
	str r4, [r0, #2064]
	str r4, [r0, #2068]
	str r4, [r0, #2072]
	str r4, [r0, #2076]
	str r4, [r0, #2080]
	str r4, [r0, #2084]
	str r4, [r0, #2088]
	str r4, [r0, #2092]
	str r4, [r0, #2112]
	str r4, [r0, #2116]
	str r4, [r0, #2120]
	str r4, [r0, #2124]
	str r4, [r0, #2128]
	str r4, [r0, #2132]
	str r4, [r0, #2136]
	str r4, [r0, #2140]
	str r4, [r0, #2144]
	str r4, [r0, #2148]
	str r4, [r0, #2152]
	str r4, [r0, #2156]
	str r4, [r0, #2160]
	str r4, [r0, #2164]
	str r4, [r0, #2168]
	str r4, [r0, #2172]
	str r4, [r0, #2176]
	str r4, [r0, #2180]
	str r4, [r0, #2184]
	str r4, [r0, #2188]
	str r4, [r0, #2192]
	str r4, [r0, #2196]
	str r4, [r0, #2200]
	str r4, [r0, #2204]
	str r4, [r0, #2208]
	str r4, [r0, #2212]
	str r4, [r0, #2216]
	str r4, [r0, #2220]
	str r4, [r0, #2240]
	str r4, [r0, #2244]
	str r4, [r0, #2248]
	str r4, [r0, #2252]
	str r4, [r0, #2256]
	str r4, [r0, #2260]
	str r4, [r0, #2264]
	str r4, [r0, #2268]
	str r4, [r0, #2272]
	str r4, [r0, #2276]
	str r4, [r0, #2280]
	str r4, [r0, #2284]
	str r4, [r0, #2288]
	str r4, [r0, #2292]
	str r4, [r0, #2296]
	str r4, [r0, #2300]
	str r4, [r0, #2304]
	str r4, [r0, #2308]
	str r4, [r0, #2312]
	str r4, [r0, #2316]
	str r4, [r0, #2320]
	str r4, [r0, #2324]
	str r4, [r0, #2328]
	str r4, [r0, #2332]
	str r4, [r0, #2336]
	str r4, [r0, #2340]
	str r4, [r0, #2344]
	str r4, [r0, #2348]
	str r4, [r0, #2368]
	str r4, [r0, #2372]
	str r4, [r0, #2376]
	str r4, [r0, #2380]
	str r4, [r0, #2384]
	str r4, [r0, #2388]
	str r4, [r0, #2392]
	str r4, [r0, #2396]
	str r4, [r0, #2400]
	str r4, [r0, #2404]
	str r4, [r0, #2408]
	str r4, [r0, #2412]
	str r4, [r0, #2416]
	str r4, [r0, #2420]
	str r4, [r0, #2424]
	str r4, [r0, #2428]
	str r4, [r0, #2432]
	str r4, [r0, #2436]
	str r4, [r0, #2440]
	str r4, [r0, #2444]
	str r4, [r0, #2448]
	str r4, [r0, #2452]
	str r4, [r0, #2456]
	str r4, [r0, #2460]
	str r4, [r0, #2464]
	str r4, [r0, #2468]
	str r4, [r0, #2472]
	str r4, [r0, #2476]
	str r4, [r0, #2496]
	str r4, [r0, #2500]
	str r4, [r0, #2504]
	str r4, [r0, #2508]
	str r4, [r0, #2512]
	str r4, [r0, #2516]
	str r4, [r0, #2520]
	str r4, [r0, #2524]
	str r4, [r0, #2528]
	str r4, [r0, #2532]
	str r4, [r0, #2536]
	str r4, [r0, #2540]
	str r4, [r0, #2544]
	str r4, [r0, #2548]
	str r4, [r0, #2552]
	str r4, [r0, #2556]
	str r4, [r0, #2560]
	str r4, [r0, #2564]
	str r4, [r0, #2568]
	str r4, [r0, #2572]
	str r4, [r0, #2576]
	str r4, [r0, #2580]
	str r4, [r0, #2584]
	str r4, [r0, #2588]
	str r4, [r0, #2592]
	str r4, [r0, #2596]
	str r4, [r0, #2600]
	str r4, [r0, #2604]
	str r4, [r0, #2624]
	str r4, [r0, #2628]
	str r4, [r0, #2632]
	str r4, [r0, #2636]
	str r4, [r0, #2640]
	str r4, [r0, #2644]
	str r4, [r0, #2648]
	str r4, [r0, #2652]
	str r4, [r0, #2656]
	str r4, [r0, #2660]
	str r4, [r0, #2664]
	str r4, [r0, #2668]
	str r4, [r0, #2672]
	str r4, [r0, #2676]
	str r4, [r0, #2680]
	str r4, [r0, #2684]
	str r4, [r0, #2688]
	str r4, [r0, #2692]
	str r4, [r0, #2696]
	str r4, [r0, #2700]
	str r4, [r0, #2704]
	str r4, [r0, #2708]
	str r4, [r0, #2712]
	str r4, [r0, #2716]
	str r4, [r0, #2720]
	str r4, [r0, #2724]
	str r4, [r0, #2728]
	str r4, [r0, #2732]
	str r4, [r0, #2752]
	str r4, [r0, #2756]
	str r4, [r0, #2760]
	str r4, [r0, #2764]
	str r4, [r0, #2768]
	str r4, [r0, #2772]
	str r4, [r0, #2776]
	str r4, [r0, #2780]
	str r4, [r0, #2784]
	str r4, [r0, #2788]
	str r4, [r0, #2792]
	str r4, [r0, #2796]
	str r4, [r0, #2800]
	str r4, [r0, #2804]
	str r4, [r0, #2808]
	str r4, [r0, #2812]
	str r4, [r0, #2816]
	str r4, [r0, #2820]
	str r4, [r0, #2824]
	str r4, [r0, #2828]
	str r4, [r0, #2832]
	str r4, [r0, #2836]
	str r4, [r0, #2840]
	str r4, [r0, #2844]
	str r4, [r0, #2848]
	str r4, [r0, #2852]
	str r4, [r0, #2856]
	str r4, [r0, #2860]
	mov r3, #0
	strb r3, [r0, #3520]
	strb r3, [r0, #3521]
	strb r3, [r0, #3522]
	strb r3, [r0, #3523]
	strb r3, [r0, #3524]
	strb r3, [r0, #3525]
	strb r3, [r0, #3526]
	strb r3, [r0, #3527]
	mov r8, #0
20:
	add r7, r1, r8
	ldrb r3, [r7, #0]
	add r7, r0, r8, lsl #3
	mov r2, r3
	and r2, r2, #1
	strb r2, [r7, #3072]
	lsr r2, r3, #1
	and r2, r2, #1
	strb r2, [r7, #3073]
	lsr r2, r3, #2
	and r2, r2, #1
	strb r2, [r7, #3074]
	lsr r2, r3, #3
	and r2, r2, #1
	strb r2, [r7, #3075]
	lsr r2, r3, #4
	and r2, r2, #1
	strb r2, [r7, #3076]
	lsr r2, r3, #5
	and r2, r2, #1
	strb r2, [r7, #3077]
	lsr r2, r3, #6
	and r2, r2, #1
	strb r2, [r7, #3078]
	lsr r2, r3, #7
	and r2, r2, #1
	strb r2, [r7, #3079]
	add r8, r8, #1
	cmp r8, #56
	bne 20b
	mov r3, #0
	strb r3, [r0, #3072]
	strb r3, [r0, #3073]
	mov r3, #1
	strb r3, [r0, #3519]
	movw r8, #114
21:
	sub r8, r8, #1
	movw r1, #1600
	movw r2, #64
	movw r3, #192
	bl {vg_gf448_r16_add}
	movw r1, #1600
	movw r2, #1600
	movw r3, #1600
	bl {vg_gf448_r16_mul}
	movw r1, #1728
	movw r2, #64
	movw r3, #64
	bl {vg_gf448_r16_mul}
	movw r1, #1856
	movw r2, #192
	movw r3, #192
	bl {vg_gf448_r16_mul}
	movw r1, #1984
	movw r2, #1728
	movw r3, #1856
	bl {vg_gf448_r16_add}
	movw r1, #2112
	movw r2, #320
	movw r3, #320
	bl {vg_gf448_r16_mul}
	movw r1, #2240
	movw r2, #2112
	movw r3, #2112
	bl {vg_gf448_r16_add}
	movw r1, #2240
	movw r2, #1984
	movw r3, #2240
	bl {vg_gf448_r16_sub}
	movw r1, #2368
	movw r2, #1600
	movw r3, #1984
	bl {vg_gf448_r16_sub}
	movw r1, #64
	movw r2, #2368
	movw r3, #2240
	bl {vg_gf448_r16_mul}
	movw r1, #2496
	movw r2, #1728
	movw r3, #1856
	bl {vg_gf448_r16_sub}
	movw r1, #192
	movw r2, #1984
	movw r3, #2496
	bl {vg_gf448_r16_mul}
	movw r1, #320
	movw r2, #1984
	movw r3, #2240
	bl {vg_gf448_r16_mul}
	add r7, r0, r8
	ldrb r5, [r7, #3414]
	ldrb r3, [r7, #3300]
	add r5, r3, r5, lsl #1
	ldrb r3, [r7, #3186]
	add r5, r3, r5, lsl #1
	ldrb r3, [r7, #3072]
	add r5, r3, r5, lsl #1
	bl {vg_ed448_comb_select}
	movw r1, #1600
	movw r2, #320
	movw r3, #1344
	bl {vg_gf448_r16_mul}
	movw r1, #1728
	movw r2, #1600
	movw r3, #1600
	bl {vg_gf448_r16_mul}
	movw r1, #1856
	movw r2, #64
	movw r3, #1088
	bl {vg_gf448_r16_mul}
	movw r1, #1984
	movw r2, #192
	movw r3, #1216
	bl {vg_gf448_r16_mul}
	movw r1, #2112
	movw r2, #1472
	movw r3, #1856
	bl {vg_gf448_r16_mul}
	movw r1, #2112
	movw r2, #2112
	movw r3, #1984
	bl {vg_gf448_r16_mul}
	movw r1, #2240
	movw r2, #1728
	movw r3, #2112
	bl {vg_gf448_r16_sub}
	movw r1, #2368
	movw r2, #1728
	movw r3, #2112
	bl {vg_gf448_r16_add}
	movw r1, #2496
	movw r2, #64
	movw r3, #192
	bl {vg_gf448_r16_add}
	movw r1, #2624
	movw r2, #1088
	movw r3, #1216
	bl {vg_gf448_r16_add}
	movw r1, #2496
	movw r2, #2496
	movw r3, #2624
	bl {vg_gf448_r16_mul}
	movw r1, #2624
	movw r2, #1600
	movw r3, #2240
	bl {vg_gf448_r16_mul}
	movw r1, #2496
	movw r2, #2496
	movw r3, #1856
	bl {vg_gf448_r16_sub}
	movw r1, #2496
	movw r2, #2496
	movw r3, #1984
	bl {vg_gf448_r16_sub}
	movw r1, #448
	movw r2, #2624
	movw r3, #2496
	bl {vg_gf448_r16_mul}
	movw r1, #2624
	movw r2, #1600
	movw r3, #2368
	bl {vg_gf448_r16_mul}
	movw r1, #2496
	movw r2, #1984
	movw r3, #1856
	bl {vg_gf448_r16_sub}
	movw r1, #576
	movw r2, #2624
	movw r3, #2496
	bl {vg_gf448_r16_mul}
	movw r1, #704
	movw r2, #2240
	movw r3, #2368
	bl {vg_gf448_r16_mul}
	ldr r3, [r0, #448]
	str r3, [r0, #64]
	ldr r3, [r0, #452]
	str r3, [r0, #68]
	ldr r3, [r0, #456]
	str r3, [r0, #72]
	ldr r3, [r0, #460]
	str r3, [r0, #76]
	ldr r3, [r0, #464]
	str r3, [r0, #80]
	ldr r3, [r0, #468]
	str r3, [r0, #84]
	ldr r3, [r0, #472]
	str r3, [r0, #88]
	ldr r3, [r0, #476]
	str r3, [r0, #92]
	ldr r3, [r0, #480]
	str r3, [r0, #96]
	ldr r3, [r0, #484]
	str r3, [r0, #100]
	ldr r3, [r0, #488]
	str r3, [r0, #104]
	ldr r3, [r0, #492]
	str r3, [r0, #108]
	ldr r3, [r0, #496]
	str r3, [r0, #112]
	ldr r3, [r0, #500]
	str r3, [r0, #116]
	ldr r3, [r0, #504]
	str r3, [r0, #120]
	ldr r3, [r0, #508]
	str r3, [r0, #124]
	ldr r3, [r0, #512]
	str r3, [r0, #128]
	ldr r3, [r0, #516]
	str r3, [r0, #132]
	ldr r3, [r0, #520]
	str r3, [r0, #136]
	ldr r3, [r0, #524]
	str r3, [r0, #140]
	ldr r3, [r0, #528]
	str r3, [r0, #144]
	ldr r3, [r0, #532]
	str r3, [r0, #148]
	ldr r3, [r0, #536]
	str r3, [r0, #152]
	ldr r3, [r0, #540]
	str r3, [r0, #156]
	ldr r3, [r0, #544]
	str r3, [r0, #160]
	ldr r3, [r0, #548]
	str r3, [r0, #164]
	ldr r3, [r0, #552]
	str r3, [r0, #168]
	ldr r3, [r0, #556]
	str r3, [r0, #172]
	ldr r3, [r0, #576]
	str r3, [r0, #192]
	ldr r3, [r0, #580]
	str r3, [r0, #196]
	ldr r3, [r0, #584]
	str r3, [r0, #200]
	ldr r3, [r0, #588]
	str r3, [r0, #204]
	ldr r3, [r0, #592]
	str r3, [r0, #208]
	ldr r3, [r0, #596]
	str r3, [r0, #212]
	ldr r3, [r0, #600]
	str r3, [r0, #216]
	ldr r3, [r0, #604]
	str r3, [r0, #220]
	ldr r3, [r0, #608]
	str r3, [r0, #224]
	ldr r3, [r0, #612]
	str r3, [r0, #228]
	ldr r3, [r0, #616]
	str r3, [r0, #232]
	ldr r3, [r0, #620]
	str r3, [r0, #236]
	ldr r3, [r0, #624]
	str r3, [r0, #240]
	ldr r3, [r0, #628]
	str r3, [r0, #244]
	ldr r3, [r0, #632]
	str r3, [r0, #248]
	ldr r3, [r0, #636]
	str r3, [r0, #252]
	ldr r3, [r0, #640]
	str r3, [r0, #256]
	ldr r3, [r0, #644]
	str r3, [r0, #260]
	ldr r3, [r0, #648]
	str r3, [r0, #264]
	ldr r3, [r0, #652]
	str r3, [r0, #268]
	ldr r3, [r0, #656]
	str r3, [r0, #272]
	ldr r3, [r0, #660]
	str r3, [r0, #276]
	ldr r3, [r0, #664]
	str r3, [r0, #280]
	ldr r3, [r0, #668]
	str r3, [r0, #284]
	ldr r3, [r0, #672]
	str r3, [r0, #288]
	ldr r3, [r0, #676]
	str r3, [r0, #292]
	ldr r3, [r0, #680]
	str r3, [r0, #296]
	ldr r3, [r0, #684]
	str r3, [r0, #300]
	ldr r3, [r0, #704]
	str r3, [r0, #320]
	ldr r3, [r0, #708]
	str r3, [r0, #324]
	ldr r3, [r0, #712]
	str r3, [r0, #328]
	ldr r3, [r0, #716]
	str r3, [r0, #332]
	ldr r3, [r0, #720]
	str r3, [r0, #336]
	ldr r3, [r0, #724]
	str r3, [r0, #340]
	ldr r3, [r0, #728]
	str r3, [r0, #344]
	ldr r3, [r0, #732]
	str r3, [r0, #348]
	ldr r3, [r0, #736]
	str r3, [r0, #352]
	ldr r3, [r0, #740]
	str r3, [r0, #356]
	ldr r3, [r0, #744]
	str r3, [r0, #360]
	ldr r3, [r0, #748]
	str r3, [r0, #364]
	ldr r3, [r0, #752]
	str r3, [r0, #368]
	ldr r3, [r0, #756]
	str r3, [r0, #372]
	ldr r3, [r0, #760]
	str r3, [r0, #376]
	ldr r3, [r0, #764]
	str r3, [r0, #380]
	ldr r3, [r0, #768]
	str r3, [r0, #384]
	ldr r3, [r0, #772]
	str r3, [r0, #388]
	ldr r3, [r0, #776]
	str r3, [r0, #392]
	ldr r3, [r0, #780]
	str r3, [r0, #396]
	ldr r3, [r0, #784]
	str r3, [r0, #400]
	ldr r3, [r0, #788]
	str r3, [r0, #404]
	ldr r3, [r0, #792]
	str r3, [r0, #408]
	ldr r3, [r0, #796]
	str r3, [r0, #412]
	ldr r3, [r0, #800]
	str r3, [r0, #416]
	ldr r3, [r0, #804]
	str r3, [r0, #420]
	ldr r3, [r0, #808]
	str r3, [r0, #424]
	ldr r3, [r0, #812]
	str r3, [r0, #428]
	cmp r8, #0
	bne 21b
	movw r1, #320
	movw r2, #64
	movw r3, #64
	bl {vg_gf448_r16_mul}
	movw r1, #192
	movw r2, #192
	movw r3, #192
	bl {vg_gf448_r16_mul}
	ldr r3, [r0, #320]
	str r3, [r0, #1856]
	ldr r3, [r0, #324]
	str r3, [r0, #1860]
	ldr r3, [r0, #328]
	str r3, [r0, #1864]
	ldr r3, [r0, #332]
	str r3, [r0, #1868]
	ldr r3, [r0, #336]
	str r3, [r0, #1872]
	ldr r3, [r0, #340]
	str r3, [r0, #1876]
	ldr r3, [r0, #344]
	str r3, [r0, #1880]
	ldr r3, [r0, #348]
	str r3, [r0, #1884]
	ldr r3, [r0, #352]
	str r3, [r0, #1888]
	ldr r3, [r0, #356]
	str r3, [r0, #1892]
	ldr r3, [r0, #360]
	str r3, [r0, #1896]
	ldr r3, [r0, #364]
	str r3, [r0, #1900]
	ldr r3, [r0, #368]
	str r3, [r0, #1904]
	ldr r3, [r0, #372]
	str r3, [r0, #1908]
	ldr r3, [r0, #376]
	str r3, [r0, #1912]
	ldr r3, [r0, #380]
	str r3, [r0, #1916]
	ldr r3, [r0, #384]
	str r3, [r0, #1920]
	ldr r3, [r0, #388]
	str r3, [r0, #1924]
	ldr r3, [r0, #392]
	str r3, [r0, #1928]
	ldr r3, [r0, #396]
	str r3, [r0, #1932]
	ldr r3, [r0, #400]
	str r3, [r0, #1936]
	ldr r3, [r0, #404]
	str r3, [r0, #1940]
	ldr r3, [r0, #408]
	str r3, [r0, #1944]
	ldr r3, [r0, #412]
	str r3, [r0, #1948]
	ldr r3, [r0, #416]
	str r3, [r0, #1952]
	ldr r3, [r0, #420]
	str r3, [r0, #1956]
	ldr r3, [r0, #424]
	str r3, [r0, #1960]
	ldr r3, [r0, #428]
	str r3, [r0, #1964]
	movw r8, #1
22:
	movw r1, #1856
	movw r2, #1856
	movw r3, #1856
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 22b
	movw r1, #1856
	movw r2, #1856
	movw r3, #320
	bl {vg_gf448_r16_mul}
	ldr r3, [r0, #1856]
	str r3, [r0, #1984]
	ldr r3, [r0, #1860]
	str r3, [r0, #1988]
	ldr r3, [r0, #1864]
	str r3, [r0, #1992]
	ldr r3, [r0, #1868]
	str r3, [r0, #1996]
	ldr r3, [r0, #1872]
	str r3, [r0, #2000]
	ldr r3, [r0, #1876]
	str r3, [r0, #2004]
	ldr r3, [r0, #1880]
	str r3, [r0, #2008]
	ldr r3, [r0, #1884]
	str r3, [r0, #2012]
	ldr r3, [r0, #1888]
	str r3, [r0, #2016]
	ldr r3, [r0, #1892]
	str r3, [r0, #2020]
	ldr r3, [r0, #1896]
	str r3, [r0, #2024]
	ldr r3, [r0, #1900]
	str r3, [r0, #2028]
	ldr r3, [r0, #1904]
	str r3, [r0, #2032]
	ldr r3, [r0, #1908]
	str r3, [r0, #2036]
	ldr r3, [r0, #1912]
	str r3, [r0, #2040]
	ldr r3, [r0, #1916]
	str r3, [r0, #2044]
	ldr r3, [r0, #1920]
	str r3, [r0, #2048]
	ldr r3, [r0, #1924]
	str r3, [r0, #2052]
	ldr r3, [r0, #1928]
	str r3, [r0, #2056]
	ldr r3, [r0, #1932]
	str r3, [r0, #2060]
	ldr r3, [r0, #1936]
	str r3, [r0, #2064]
	ldr r3, [r0, #1940]
	str r3, [r0, #2068]
	ldr r3, [r0, #1944]
	str r3, [r0, #2072]
	ldr r3, [r0, #1948]
	str r3, [r0, #2076]
	ldr r3, [r0, #1952]
	str r3, [r0, #2080]
	ldr r3, [r0, #1956]
	str r3, [r0, #2084]
	ldr r3, [r0, #1960]
	str r3, [r0, #2088]
	ldr r3, [r0, #1964]
	str r3, [r0, #2092]
	movw r8, #2
23:
	movw r1, #1984
	movw r2, #1984
	movw r3, #1984
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 23b
	movw r1, #1984
	movw r2, #1984
	movw r3, #1856
	bl {vg_gf448_r16_mul}
	ldr r3, [r0, #1984]
	str r3, [r0, #2112]
	ldr r3, [r0, #1988]
	str r3, [r0, #2116]
	ldr r3, [r0, #1992]
	str r3, [r0, #2120]
	ldr r3, [r0, #1996]
	str r3, [r0, #2124]
	ldr r3, [r0, #2000]
	str r3, [r0, #2128]
	ldr r3, [r0, #2004]
	str r3, [r0, #2132]
	ldr r3, [r0, #2008]
	str r3, [r0, #2136]
	ldr r3, [r0, #2012]
	str r3, [r0, #2140]
	ldr r3, [r0, #2016]
	str r3, [r0, #2144]
	ldr r3, [r0, #2020]
	str r3, [r0, #2148]
	ldr r3, [r0, #2024]
	str r3, [r0, #2152]
	ldr r3, [r0, #2028]
	str r3, [r0, #2156]
	ldr r3, [r0, #2032]
	str r3, [r0, #2160]
	ldr r3, [r0, #2036]
	str r3, [r0, #2164]
	ldr r3, [r0, #2040]
	str r3, [r0, #2168]
	ldr r3, [r0, #2044]
	str r3, [r0, #2172]
	ldr r3, [r0, #2048]
	str r3, [r0, #2176]
	ldr r3, [r0, #2052]
	str r3, [r0, #2180]
	ldr r3, [r0, #2056]
	str r3, [r0, #2184]
	ldr r3, [r0, #2060]
	str r3, [r0, #2188]
	ldr r3, [r0, #2064]
	str r3, [r0, #2192]
	ldr r3, [r0, #2068]
	str r3, [r0, #2196]
	ldr r3, [r0, #2072]
	str r3, [r0, #2200]
	ldr r3, [r0, #2076]
	str r3, [r0, #2204]
	ldr r3, [r0, #2080]
	str r3, [r0, #2208]
	ldr r3, [r0, #2084]
	str r3, [r0, #2212]
	ldr r3, [r0, #2088]
	str r3, [r0, #2216]
	ldr r3, [r0, #2092]
	str r3, [r0, #2220]
	movw r8, #4
24:
	movw r1, #2112
	movw r2, #2112
	movw r3, #2112
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 24b
	movw r1, #2112
	movw r2, #2112
	movw r3, #1984
	bl {vg_gf448_r16_mul}
	ldr r3, [r0, #2112]
	str r3, [r0, #2240]
	ldr r3, [r0, #2116]
	str r3, [r0, #2244]
	ldr r3, [r0, #2120]
	str r3, [r0, #2248]
	ldr r3, [r0, #2124]
	str r3, [r0, #2252]
	ldr r3, [r0, #2128]
	str r3, [r0, #2256]
	ldr r3, [r0, #2132]
	str r3, [r0, #2260]
	ldr r3, [r0, #2136]
	str r3, [r0, #2264]
	ldr r3, [r0, #2140]
	str r3, [r0, #2268]
	ldr r3, [r0, #2144]
	str r3, [r0, #2272]
	ldr r3, [r0, #2148]
	str r3, [r0, #2276]
	ldr r3, [r0, #2152]
	str r3, [r0, #2280]
	ldr r3, [r0, #2156]
	str r3, [r0, #2284]
	ldr r3, [r0, #2160]
	str r3, [r0, #2288]
	ldr r3, [r0, #2164]
	str r3, [r0, #2292]
	ldr r3, [r0, #2168]
	str r3, [r0, #2296]
	ldr r3, [r0, #2172]
	str r3, [r0, #2300]
	ldr r3, [r0, #2176]
	str r3, [r0, #2304]
	ldr r3, [r0, #2180]
	str r3, [r0, #2308]
	ldr r3, [r0, #2184]
	str r3, [r0, #2312]
	ldr r3, [r0, #2188]
	str r3, [r0, #2316]
	ldr r3, [r0, #2192]
	str r3, [r0, #2320]
	ldr r3, [r0, #2196]
	str r3, [r0, #2324]
	ldr r3, [r0, #2200]
	str r3, [r0, #2328]
	ldr r3, [r0, #2204]
	str r3, [r0, #2332]
	ldr r3, [r0, #2208]
	str r3, [r0, #2336]
	ldr r3, [r0, #2212]
	str r3, [r0, #2340]
	ldr r3, [r0, #2216]
	str r3, [r0, #2344]
	ldr r3, [r0, #2220]
	str r3, [r0, #2348]
	movw r8, #8
25:
	movw r1, #2240
	movw r2, #2240
	movw r3, #2240
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 25b
	movw r1, #2240
	movw r2, #2240
	movw r3, #2112
	bl {vg_gf448_r16_mul}
	ldr r3, [r0, #2240]
	str r3, [r0, #2368]
	ldr r3, [r0, #2244]
	str r3, [r0, #2372]
	ldr r3, [r0, #2248]
	str r3, [r0, #2376]
	ldr r3, [r0, #2252]
	str r3, [r0, #2380]
	ldr r3, [r0, #2256]
	str r3, [r0, #2384]
	ldr r3, [r0, #2260]
	str r3, [r0, #2388]
	ldr r3, [r0, #2264]
	str r3, [r0, #2392]
	ldr r3, [r0, #2268]
	str r3, [r0, #2396]
	ldr r3, [r0, #2272]
	str r3, [r0, #2400]
	ldr r3, [r0, #2276]
	str r3, [r0, #2404]
	ldr r3, [r0, #2280]
	str r3, [r0, #2408]
	ldr r3, [r0, #2284]
	str r3, [r0, #2412]
	ldr r3, [r0, #2288]
	str r3, [r0, #2416]
	ldr r3, [r0, #2292]
	str r3, [r0, #2420]
	ldr r3, [r0, #2296]
	str r3, [r0, #2424]
	ldr r3, [r0, #2300]
	str r3, [r0, #2428]
	ldr r3, [r0, #2304]
	str r3, [r0, #2432]
	ldr r3, [r0, #2308]
	str r3, [r0, #2436]
	ldr r3, [r0, #2312]
	str r3, [r0, #2440]
	ldr r3, [r0, #2316]
	str r3, [r0, #2444]
	ldr r3, [r0, #2320]
	str r3, [r0, #2448]
	ldr r3, [r0, #2324]
	str r3, [r0, #2452]
	ldr r3, [r0, #2328]
	str r3, [r0, #2456]
	ldr r3, [r0, #2332]
	str r3, [r0, #2460]
	ldr r3, [r0, #2336]
	str r3, [r0, #2464]
	ldr r3, [r0, #2340]
	str r3, [r0, #2468]
	ldr r3, [r0, #2344]
	str r3, [r0, #2472]
	ldr r3, [r0, #2348]
	str r3, [r0, #2476]
	movw r8, #16
26:
	movw r1, #2368
	movw r2, #2368
	movw r3, #2368
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 26b
	movw r1, #2368
	movw r2, #2368
	movw r3, #2240
	bl {vg_gf448_r16_mul}
	ldr r3, [r0, #2368]
	str r3, [r0, #2496]
	ldr r3, [r0, #2372]
	str r3, [r0, #2500]
	ldr r3, [r0, #2376]
	str r3, [r0, #2504]
	ldr r3, [r0, #2380]
	str r3, [r0, #2508]
	ldr r3, [r0, #2384]
	str r3, [r0, #2512]
	ldr r3, [r0, #2388]
	str r3, [r0, #2516]
	ldr r3, [r0, #2392]
	str r3, [r0, #2520]
	ldr r3, [r0, #2396]
	str r3, [r0, #2524]
	ldr r3, [r0, #2400]
	str r3, [r0, #2528]
	ldr r3, [r0, #2404]
	str r3, [r0, #2532]
	ldr r3, [r0, #2408]
	str r3, [r0, #2536]
	ldr r3, [r0, #2412]
	str r3, [r0, #2540]
	ldr r3, [r0, #2416]
	str r3, [r0, #2544]
	ldr r3, [r0, #2420]
	str r3, [r0, #2548]
	ldr r3, [r0, #2424]
	str r3, [r0, #2552]
	ldr r3, [r0, #2428]
	str r3, [r0, #2556]
	ldr r3, [r0, #2432]
	str r3, [r0, #2560]
	ldr r3, [r0, #2436]
	str r3, [r0, #2564]
	ldr r3, [r0, #2440]
	str r3, [r0, #2568]
	ldr r3, [r0, #2444]
	str r3, [r0, #2572]
	ldr r3, [r0, #2448]
	str r3, [r0, #2576]
	ldr r3, [r0, #2452]
	str r3, [r0, #2580]
	ldr r3, [r0, #2456]
	str r3, [r0, #2584]
	ldr r3, [r0, #2460]
	str r3, [r0, #2588]
	ldr r3, [r0, #2464]
	str r3, [r0, #2592]
	ldr r3, [r0, #2468]
	str r3, [r0, #2596]
	ldr r3, [r0, #2472]
	str r3, [r0, #2600]
	ldr r3, [r0, #2476]
	str r3, [r0, #2604]
	movw r8, #32
27:
	movw r1, #2496
	movw r2, #2496
	movw r3, #2496
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 27b
	movw r1, #2496
	movw r2, #2496
	movw r3, #2368
	bl {vg_gf448_r16_mul}
	ldr r3, [r0, #2496]
	str r3, [r0, #2624]
	ldr r3, [r0, #2500]
	str r3, [r0, #2628]
	ldr r3, [r0, #2504]
	str r3, [r0, #2632]
	ldr r3, [r0, #2508]
	str r3, [r0, #2636]
	ldr r3, [r0, #2512]
	str r3, [r0, #2640]
	ldr r3, [r0, #2516]
	str r3, [r0, #2644]
	ldr r3, [r0, #2520]
	str r3, [r0, #2648]
	ldr r3, [r0, #2524]
	str r3, [r0, #2652]
	ldr r3, [r0, #2528]
	str r3, [r0, #2656]
	ldr r3, [r0, #2532]
	str r3, [r0, #2660]
	ldr r3, [r0, #2536]
	str r3, [r0, #2664]
	ldr r3, [r0, #2540]
	str r3, [r0, #2668]
	ldr r3, [r0, #2544]
	str r3, [r0, #2672]
	ldr r3, [r0, #2548]
	str r3, [r0, #2676]
	ldr r3, [r0, #2552]
	str r3, [r0, #2680]
	ldr r3, [r0, #2556]
	str r3, [r0, #2684]
	ldr r3, [r0, #2560]
	str r3, [r0, #2688]
	ldr r3, [r0, #2564]
	str r3, [r0, #2692]
	ldr r3, [r0, #2568]
	str r3, [r0, #2696]
	ldr r3, [r0, #2572]
	str r3, [r0, #2700]
	ldr r3, [r0, #2576]
	str r3, [r0, #2704]
	ldr r3, [r0, #2580]
	str r3, [r0, #2708]
	ldr r3, [r0, #2584]
	str r3, [r0, #2712]
	ldr r3, [r0, #2588]
	str r3, [r0, #2716]
	ldr r3, [r0, #2592]
	str r3, [r0, #2720]
	ldr r3, [r0, #2596]
	str r3, [r0, #2724]
	ldr r3, [r0, #2600]
	str r3, [r0, #2728]
	ldr r3, [r0, #2604]
	str r3, [r0, #2732]
	movw r8, #64
28:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 28b
	movw r1, #2624
	movw r2, #2624
	movw r3, #2496
	bl {vg_gf448_r16_mul}
	movw r8, #64
29:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 29b
	movw r1, #2624
	movw r2, #2624
	movw r3, #2496
	bl {vg_gf448_r16_mul}
	movw r8, #16
210:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 210b
	movw r1, #2624
	movw r2, #2624
	movw r3, #2240
	bl {vg_gf448_r16_mul}
	movw r8, #8
211:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 211b
	movw r1, #2624
	movw r2, #2624
	movw r3, #2112
	bl {vg_gf448_r16_mul}
	movw r8, #4
212:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 212b
	movw r1, #2624
	movw r2, #2624
	movw r3, #1984
	bl {vg_gf448_r16_mul}
	movw r8, #2
213:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 213b
	movw r1, #2624
	movw r2, #2624
	movw r3, #1856
	bl {vg_gf448_r16_mul}
	ldr r3, [r0, #2624]
	str r3, [r0, #2752]
	ldr r3, [r0, #2628]
	str r3, [r0, #2756]
	ldr r3, [r0, #2632]
	str r3, [r0, #2760]
	ldr r3, [r0, #2636]
	str r3, [r0, #2764]
	ldr r3, [r0, #2640]
	str r3, [r0, #2768]
	ldr r3, [r0, #2644]
	str r3, [r0, #2772]
	ldr r3, [r0, #2648]
	str r3, [r0, #2776]
	ldr r3, [r0, #2652]
	str r3, [r0, #2780]
	ldr r3, [r0, #2656]
	str r3, [r0, #2784]
	ldr r3, [r0, #2660]
	str r3, [r0, #2788]
	ldr r3, [r0, #2664]
	str r3, [r0, #2792]
	ldr r3, [r0, #2668]
	str r3, [r0, #2796]
	ldr r3, [r0, #2672]
	str r3, [r0, #2800]
	ldr r3, [r0, #2676]
	str r3, [r0, #2804]
	ldr r3, [r0, #2680]
	str r3, [r0, #2808]
	ldr r3, [r0, #2684]
	str r3, [r0, #2812]
	ldr r3, [r0, #2688]
	str r3, [r0, #2816]
	ldr r3, [r0, #2692]
	str r3, [r0, #2820]
	ldr r3, [r0, #2696]
	str r3, [r0, #2824]
	ldr r3, [r0, #2700]
	str r3, [r0, #2828]
	ldr r3, [r0, #2704]
	str r3, [r0, #2832]
	ldr r3, [r0, #2708]
	str r3, [r0, #2836]
	ldr r3, [r0, #2712]
	str r3, [r0, #2840]
	ldr r3, [r0, #2716]
	str r3, [r0, #2844]
	ldr r3, [r0, #2720]
	str r3, [r0, #2848]
	ldr r3, [r0, #2724]
	str r3, [r0, #2852]
	ldr r3, [r0, #2728]
	str r3, [r0, #2856]
	ldr r3, [r0, #2732]
	str r3, [r0, #2860]
	movw r8, #1
214:
	movw r1, #2752
	movw r2, #2752
	movw r3, #2752
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 214b
	movw r1, #2752
	movw r2, #2752
	movw r3, #320
	bl {vg_gf448_r16_mul}
	movw r8, #225
215:
	movw r1, #2752
	movw r2, #2752
	movw r3, #2752
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 215b
	movw r8, #2
216:
	movw r1, #2624
	movw r2, #2624
	movw r3, #2624
	bl {vg_gf448_r16_mul}
	subs r8, r8, #1
	bne 216b
	movw r1, #2624
	movw r2, #2624
	movw r3, #320
	bl {vg_gf448_r16_mul}
	movw r1, #2752
	movw r2, #2752
	movw r3, #2624
	bl {vg_gf448_r16_mul}
	movw r1, #192
	movw r2, #192
	movw r3, #2752
	bl {vg_gf448_r16_mul}
	ldr r3, [r0, #192]
	str r3, [r0, #3840]
	ldr r3, [r0, #196]
	str r3, [r0, #3844]
	ldr r3, [r0, #200]
	str r3, [r0, #3848]
	ldr r3, [r0, #204]
	str r3, [r0, #3852]
	ldr r3, [r0, #208]
	str r3, [r0, #3856]
	ldr r3, [r0, #212]
	str r3, [r0, #3860]
	ldr r3, [r0, #216]
	str r3, [r0, #3864]
	ldr r3, [r0, #220]
	str r3, [r0, #3868]
	ldr r3, [r0, #224]
	str r3, [r0, #3872]
	ldr r3, [r0, #228]
	str r3, [r0, #3876]
	ldr r3, [r0, #232]
	str r3, [r0, #3880]
	ldr r3, [r0, #236]
	str r3, [r0, #3884]
	ldr r3, [r0, #240]
	str r3, [r0, #3888]
	ldr r3, [r0, #244]
	str r3, [r0, #3892]
	ldr r3, [r0, #248]
	str r3, [r0, #3896]
	ldr r3, [r0, #252]
	str r3, [r0, #3900]
	ldr r3, [r0, #256]
	str r3, [r0, #3904]
	ldr r3, [r0, #260]
	str r3, [r0, #3908]
	ldr r3, [r0, #264]
	str r3, [r0, #3912]
	ldr r3, [r0, #268]
	str r3, [r0, #3916]
	ldr r3, [r0, #272]
	str r3, [r0, #3920]
	ldr r3, [r0, #276]
	str r3, [r0, #3924]
	ldr r3, [r0, #280]
	str r3, [r0, #3928]
	ldr r3, [r0, #284]
	str r3, [r0, #3932]
	ldr r3, [r0, #288]
	str r3, [r0, #3936]
	ldr r3, [r0, #292]
	str r3, [r0, #3940]
	ldr r3, [r0, #296]
	str r3, [r0, #3944]
	ldr r3, [r0, #300]
	str r3, [r0, #3948]
	ldr r3, [r0, #3840]
	add r3, r3, #1
	str r3, [r0, #3840]
	ldr r3, [r0, #3896]
	add r3, r3, #1
	str r3, [r0, #3896]
	mov r5, #0
	ldr r3, [r0, #3840]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3840]
	lsr r5, r3, #16
	ldr r3, [r0, #3844]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3844]
	lsr r5, r3, #16
	ldr r3, [r0, #3848]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3848]
	lsr r5, r3, #16
	ldr r3, [r0, #3852]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3852]
	lsr r5, r3, #16
	ldr r3, [r0, #3856]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3856]
	lsr r5, r3, #16
	ldr r3, [r0, #3860]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3860]
	lsr r5, r3, #16
	ldr r3, [r0, #3864]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3864]
	lsr r5, r3, #16
	ldr r3, [r0, #3868]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3868]
	lsr r5, r3, #16
	ldr r3, [r0, #3872]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3872]
	lsr r5, r3, #16
	ldr r3, [r0, #3876]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3876]
	lsr r5, r3, #16
	ldr r3, [r0, #3880]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3880]
	lsr r5, r3, #16
	ldr r3, [r0, #3884]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3884]
	lsr r5, r3, #16
	ldr r3, [r0, #3888]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3888]
	lsr r5, r3, #16
	ldr r3, [r0, #3892]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3892]
	lsr r5, r3, #16
	ldr r3, [r0, #3896]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3896]
	lsr r5, r3, #16
	ldr r3, [r0, #3900]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3900]
	lsr r5, r3, #16
	ldr r3, [r0, #3904]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3904]
	lsr r5, r3, #16
	ldr r3, [r0, #3908]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3908]
	lsr r5, r3, #16
	ldr r3, [r0, #3912]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3912]
	lsr r5, r3, #16
	ldr r3, [r0, #3916]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3916]
	lsr r5, r3, #16
	ldr r3, [r0, #3920]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3920]
	lsr r5, r3, #16
	ldr r3, [r0, #3924]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3924]
	lsr r5, r3, #16
	ldr r3, [r0, #3928]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3928]
	lsr r5, r3, #16
	ldr r3, [r0, #3932]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3932]
	lsr r5, r3, #16
	ldr r3, [r0, #3936]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3936]
	lsr r5, r3, #16
	ldr r3, [r0, #3940]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3940]
	lsr r5, r3, #16
	ldr r3, [r0, #3944]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3944]
	lsr r5, r3, #16
	ldr r3, [r0, #3948]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #3948]
	lsr r5, r3, #16
	mov r4, #0
	sub r4, r4, r5
	ldr r3, [r0, #192]
	ldr r2, [r0, #3840]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #192]
	ldr r3, [r0, #196]
	ldr r2, [r0, #3844]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #196]
	ldr r3, [r0, #200]
	ldr r2, [r0, #3848]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #200]
	ldr r3, [r0, #204]
	ldr r2, [r0, #3852]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #204]
	ldr r3, [r0, #208]
	ldr r2, [r0, #3856]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #208]
	ldr r3, [r0, #212]
	ldr r2, [r0, #3860]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #212]
	ldr r3, [r0, #216]
	ldr r2, [r0, #3864]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #216]
	ldr r3, [r0, #220]
	ldr r2, [r0, #3868]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #220]
	ldr r3, [r0, #224]
	ldr r2, [r0, #3872]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #224]
	ldr r3, [r0, #228]
	ldr r2, [r0, #3876]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #228]
	ldr r3, [r0, #232]
	ldr r2, [r0, #3880]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #232]
	ldr r3, [r0, #236]
	ldr r2, [r0, #3884]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #236]
	ldr r3, [r0, #240]
	ldr r2, [r0, #3888]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #240]
	ldr r3, [r0, #244]
	ldr r2, [r0, #3892]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #244]
	ldr r3, [r0, #248]
	ldr r2, [r0, #3896]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #248]
	ldr r3, [r0, #252]
	ldr r2, [r0, #3900]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #252]
	ldr r3, [r0, #256]
	ldr r2, [r0, #3904]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #256]
	ldr r3, [r0, #260]
	ldr r2, [r0, #3908]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #260]
	ldr r3, [r0, #264]
	ldr r2, [r0, #3912]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #264]
	ldr r3, [r0, #268]
	ldr r2, [r0, #3916]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #268]
	ldr r3, [r0, #272]
	ldr r2, [r0, #3920]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #272]
	ldr r3, [r0, #276]
	ldr r2, [r0, #3924]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #276]
	ldr r3, [r0, #280]
	ldr r2, [r0, #3928]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #280]
	ldr r3, [r0, #284]
	ldr r2, [r0, #3932]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #284]
	ldr r3, [r0, #288]
	ldr r2, [r0, #3936]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #288]
	ldr r3, [r0, #292]
	ldr r2, [r0, #3940]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #292]
	ldr r3, [r0, #296]
	ldr r2, [r0, #3944]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #296]
	ldr r3, [r0, #300]
	ldr r2, [r0, #3948]
	eor r2, r2, r3
	and r2, r2, r4
	eor r3, r3, r2
	str r3, [r0, #300]
	mov r12, r10
	ldr r3, [r0, #192]
	strb r3, [r12, #0]
	lsr r3, r3, #8
	strb r3, [r12, #1]
	ldr r3, [r0, #196]
	strb r3, [r12, #2]
	lsr r3, r3, #8
	strb r3, [r12, #3]
	ldr r3, [r0, #200]
	strb r3, [r12, #4]
	lsr r3, r3, #8
	strb r3, [r12, #5]
	ldr r3, [r0, #204]
	strb r3, [r12, #6]
	lsr r3, r3, #8
	strb r3, [r12, #7]
	ldr r3, [r0, #208]
	strb r3, [r12, #8]
	lsr r3, r3, #8
	strb r3, [r12, #9]
	ldr r3, [r0, #212]
	strb r3, [r12, #10]
	lsr r3, r3, #8
	strb r3, [r12, #11]
	ldr r3, [r0, #216]
	strb r3, [r12, #12]
	lsr r3, r3, #8
	strb r3, [r12, #13]
	ldr r3, [r0, #220]
	strb r3, [r12, #14]
	lsr r3, r3, #8
	strb r3, [r12, #15]
	ldr r3, [r0, #224]
	strb r3, [r12, #16]
	lsr r3, r3, #8
	strb r3, [r12, #17]
	ldr r3, [r0, #228]
	strb r3, [r12, #18]
	lsr r3, r3, #8
	strb r3, [r12, #19]
	ldr r3, [r0, #232]
	strb r3, [r12, #20]
	lsr r3, r3, #8
	strb r3, [r12, #21]
	ldr r3, [r0, #236]
	strb r3, [r12, #22]
	lsr r3, r3, #8
	strb r3, [r12, #23]
	ldr r3, [r0, #240]
	strb r3, [r12, #24]
	lsr r3, r3, #8
	strb r3, [r12, #25]
	ldr r3, [r0, #244]
	strb r3, [r12, #26]
	lsr r3, r3, #8
	strb r3, [r12, #27]
	ldr r3, [r0, #248]
	strb r3, [r12, #28]
	lsr r3, r3, #8
	strb r3, [r12, #29]
	ldr r3, [r0, #252]
	strb r3, [r12, #30]
	lsr r3, r3, #8
	strb r3, [r12, #31]
	ldr r3, [r0, #256]
	strb r3, [r12, #32]
	lsr r3, r3, #8
	strb r3, [r12, #33]
	ldr r3, [r0, #260]
	strb r3, [r12, #34]
	lsr r3, r3, #8
	strb r3, [r12, #35]
	ldr r3, [r0, #264]
	strb r3, [r12, #36]
	lsr r3, r3, #8
	strb r3, [r12, #37]
	ldr r3, [r0, #268]
	strb r3, [r12, #38]
	lsr r3, r3, #8
	strb r3, [r12, #39]
	ldr r3, [r0, #272]
	strb r3, [r12, #40]
	lsr r3, r3, #8
	strb r3, [r12, #41]
	ldr r3, [r0, #276]
	strb r3, [r12, #42]
	lsr r3, r3, #8
	strb r3, [r12, #43]
	ldr r3, [r0, #280]
	strb r3, [r12, #44]
	lsr r3, r3, #8
	strb r3, [r12, #45]
	ldr r3, [r0, #284]
	strb r3, [r12, #46]
	lsr r3, r3, #8
	strb r3, [r12, #47]
	ldr r3, [r0, #288]
	strb r3, [r12, #48]
	lsr r3, r3, #8
	strb r3, [r12, #49]
	ldr r3, [r0, #292]
	strb r3, [r12, #50]
	lsr r3, r3, #8
	strb r3, [r12, #51]
	ldr r3, [r0, #296]
	strb r3, [r12, #52]
	lsr r3, r3, #8
	strb r3, [r12, #53]
	ldr r3, [r0, #300]
	strb r3, [r12, #54]
	lsr r3, r3, #8
	strb r3, [r12, #55]
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr lr, [r0, #28]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6
