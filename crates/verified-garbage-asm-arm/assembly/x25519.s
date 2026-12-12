// The functions of `src/x25519.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x25519_exchange:
	push {lr}
	push {r0}
	bl {vg_x25519}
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
	sub r3, r3, #1
	lsr r0, r3, #31
	eor r0, r0, #1
	ldr lr, [sp], #4
	sub sp, sp, #8
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	add sp, sp, #8
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_x25519_exchange_umaal:
	push {lr}
	push {r0}
	bl {vg_x25519_umaal}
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
	sub r3, r3, #1
	lsr r0, r3, #31
	eor r0, r0, #1
	ldr lr, [sp], #4
	sub sp, sp, #8
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	add sp, sp, #8
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_x25519_base_umaal:
	str r4, [r2, #0]
	str r5, [r2, #4]
	str r6, [r2, #8]
	str r7, [r2, #12]
	str r8, [r2, #16]
	str r9, [r2, #20]
	str r10, [r2, #24]
	str r11, [r2, #28]
	str r0, [r2, #48]
	mov r0, r2
	movw r12, #8172
	add r12, r0, r12
	str lr, [r12, #0]
	mov r12, r1
	mov r3, #0
	str r3, [r0, #64]
	str r3, [r0, #68]
	str r3, [r0, #72]
	str r3, [r0, #76]
	str r3, [r0, #80]
	str r3, [r0, #84]
	str r3, [r0, #88]
	str r3, [r0, #92]
	str r3, [r0, #96]
	str r3, [r0, #100]
	str r3, [r0, #104]
	str r3, [r0, #108]
	str r3, [r0, #112]
	str r3, [r0, #116]
	str r3, [r0, #120]
	str r3, [r0, #124]
	str r3, [r0, #128]
	str r3, [r0, #132]
	str r3, [r0, #136]
	str r3, [r0, #140]
	str r3, [r0, #144]
	str r3, [r0, #148]
	str r3, [r0, #152]
	str r3, [r0, #156]
	str r3, [r0, #160]
	str r3, [r0, #164]
	str r3, [r0, #168]
	str r3, [r0, #172]
	str r3, [r0, #176]
	str r3, [r0, #180]
	str r3, [r0, #184]
	str r3, [r0, #188]
	str r3, [r0, #192]
	str r3, [r0, #196]
	str r3, [r0, #200]
	str r3, [r0, #204]
	str r3, [r0, #208]
	str r3, [r0, #212]
	str r3, [r0, #216]
	str r3, [r0, #220]
	str r3, [r0, #224]
	str r3, [r0, #228]
	str r3, [r0, #232]
	str r3, [r0, #236]
	str r3, [r0, #240]
	str r3, [r0, #244]
	str r3, [r0, #248]
	str r3, [r0, #252]
	str r3, [r0, #256]
	str r3, [r0, #260]
	str r3, [r0, #264]
	str r3, [r0, #268]
	str r3, [r0, #272]
	str r3, [r0, #276]
	str r3, [r0, #280]
	str r3, [r0, #284]
	str r3, [r0, #288]
	str r3, [r0, #292]
	str r3, [r0, #296]
	str r3, [r0, #300]
	str r3, [r0, #304]
	str r3, [r0, #308]
	str r3, [r0, #312]
	str r3, [r0, #316]
	str r3, [r0, #320]
	str r3, [r0, #324]
	str r3, [r0, #328]
	str r3, [r0, #332]
	str r3, [r0, #336]
	str r3, [r0, #340]
	str r3, [r0, #344]
	str r3, [r0, #348]
	str r3, [r0, #352]
	str r3, [r0, #356]
	str r3, [r0, #360]
	str r3, [r0, #364]
	str r3, [r0, #368]
	str r3, [r0, #372]
	str r3, [r0, #376]
	str r3, [r0, #380]
	str r3, [r0, #384]
	str r3, [r0, #388]
	str r3, [r0, #392]
	str r3, [r0, #396]
	str r3, [r0, #400]
	str r3, [r0, #404]
	str r3, [r0, #408]
	str r3, [r0, #412]
	str r3, [r0, #416]
	str r3, [r0, #420]
	str r3, [r0, #424]
	str r3, [r0, #428]
	str r3, [r0, #432]
	str r3, [r0, #436]
	str r3, [r0, #440]
	str r3, [r0, #444]
	str r3, [r0, #448]
	str r3, [r0, #452]
	str r3, [r0, #456]
	str r3, [r0, #460]
	str r3, [r0, #464]
	str r3, [r0, #468]
	str r3, [r0, #472]
	str r3, [r0, #476]
	str r3, [r0, #480]
	str r3, [r0, #484]
	str r3, [r0, #488]
	str r3, [r0, #492]
	str r3, [r0, #496]
	str r3, [r0, #500]
	str r3, [r0, #504]
	str r3, [r0, #508]
	str r3, [r0, #512]
	str r3, [r0, #516]
	str r3, [r0, #520]
	str r3, [r0, #524]
	str r3, [r0, #528]
	str r3, [r0, #532]
	str r3, [r0, #536]
	str r3, [r0, #540]
	str r3, [r0, #544]
	str r3, [r0, #548]
	str r3, [r0, #552]
	str r3, [r0, #556]
	str r3, [r0, #560]
	str r3, [r0, #564]
	str r3, [r0, #568]
	str r3, [r0, #572]
	str r3, [r0, #576]
	str r3, [r0, #580]
	str r3, [r0, #584]
	str r3, [r0, #588]
	str r3, [r0, #592]
	str r3, [r0, #596]
	str r3, [r0, #600]
	str r3, [r0, #604]
	str r3, [r0, #608]
	str r3, [r0, #612]
	str r3, [r0, #616]
	str r3, [r0, #620]
	str r3, [r0, #624]
	str r3, [r0, #628]
	str r3, [r0, #632]
	str r3, [r0, #636]
	str r3, [r0, #640]
	str r3, [r0, #644]
	str r3, [r0, #648]
	str r3, [r0, #652]
	str r3, [r0, #656]
	str r3, [r0, #660]
	str r3, [r0, #664]
	str r3, [r0, #668]
	str r3, [r0, #672]
	str r3, [r0, #676]
	str r3, [r0, #680]
	str r3, [r0, #684]
	str r3, [r0, #688]
	str r3, [r0, #692]
	str r3, [r0, #696]
	str r3, [r0, #700]
	str r3, [r0, #704]
	str r3, [r0, #708]
	str r3, [r0, #712]
	str r3, [r0, #716]
	str r3, [r0, #720]
	str r3, [r0, #724]
	str r3, [r0, #728]
	str r3, [r0, #732]
	str r3, [r0, #736]
	str r3, [r0, #740]
	str r3, [r0, #744]
	str r3, [r0, #748]
	str r3, [r0, #752]
	str r3, [r0, #756]
	str r3, [r0, #760]
	str r3, [r0, #764]
	str r3, [r0, #768]
	str r3, [r0, #772]
	str r3, [r0, #776]
	str r3, [r0, #780]
	str r3, [r0, #784]
	str r3, [r0, #788]
	str r3, [r0, #792]
	str r3, [r0, #796]
	str r3, [r0, #800]
	str r3, [r0, #804]
	str r3, [r0, #808]
	str r3, [r0, #812]
	str r3, [r0, #816]
	str r3, [r0, #820]
	str r3, [r0, #824]
	str r3, [r0, #828]
	str r3, [r0, #832]
	str r3, [r0, #836]
	str r3, [r0, #840]
	str r3, [r0, #844]
	str r3, [r0, #848]
	str r3, [r0, #852]
	str r3, [r0, #856]
	str r3, [r0, #860]
	str r3, [r0, #864]
	str r3, [r0, #868]
	str r3, [r0, #872]
	str r3, [r0, #876]
	str r3, [r0, #880]
	str r3, [r0, #884]
	str r3, [r0, #888]
	str r3, [r0, #892]
	str r3, [r0, #896]
	str r3, [r0, #900]
	str r3, [r0, #904]
	str r3, [r0, #908]
	str r3, [r0, #912]
	str r3, [r0, #916]
	str r3, [r0, #920]
	str r3, [r0, #924]
	str r3, [r0, #928]
	str r3, [r0, #932]
	str r3, [r0, #936]
	str r3, [r0, #940]
	str r3, [r0, #944]
	str r3, [r0, #948]
	str r3, [r0, #952]
	str r3, [r0, #956]
	str r3, [r0, #960]
	str r3, [r0, #964]
	str r3, [r0, #968]
	str r3, [r0, #972]
	str r3, [r0, #976]
	str r3, [r0, #980]
	str r3, [r0, #984]
	str r3, [r0, #988]
	str r3, [r0, #992]
	str r3, [r0, #996]
	str r3, [r0, #1000]
	str r3, [r0, #1004]
	str r3, [r0, #1008]
	str r3, [r0, #1012]
	str r3, [r0, #1016]
	str r3, [r0, #1020]
	str r3, [r0, #1024]
	str r3, [r0, #1028]
	str r3, [r0, #1032]
	str r3, [r0, #1036]
	str r3, [r0, #1040]
	str r3, [r0, #1044]
	str r3, [r0, #1048]
	str r3, [r0, #1052]
	str r3, [r0, #1056]
	str r3, [r0, #1060]
	str r3, [r0, #1064]
	str r3, [r0, #1068]
	str r3, [r0, #1072]
	str r3, [r0, #1076]
	str r3, [r0, #1080]
	str r3, [r0, #1084]
	str r3, [r0, #1088]
	str r3, [r0, #1092]
	str r3, [r0, #1096]
	str r3, [r0, #1100]
	str r3, [r0, #1104]
	str r3, [r0, #1108]
	str r3, [r0, #1112]
	str r3, [r0, #1116]
	str r3, [r0, #1120]
	str r3, [r0, #1124]
	str r3, [r0, #1128]
	str r3, [r0, #1132]
	str r3, [r0, #1136]
	str r3, [r0, #1140]
	str r3, [r0, #1144]
	str r3, [r0, #1148]
	str r3, [r0, #1152]
	str r3, [r0, #1156]
	str r3, [r0, #1160]
	str r3, [r0, #1164]
	str r3, [r0, #1168]
	str r3, [r0, #1172]
	str r3, [r0, #1176]
	str r3, [r0, #1180]
	str r3, [r0, #1184]
	str r3, [r0, #1188]
	str r3, [r0, #1192]
	str r3, [r0, #1196]
	str r3, [r0, #1200]
	str r3, [r0, #1204]
	str r3, [r0, #1208]
	str r3, [r0, #1212]
	str r3, [r0, #1216]
	str r3, [r0, #1220]
	str r3, [r0, #1224]
	str r3, [r0, #1228]
	str r3, [r0, #1232]
	str r3, [r0, #1236]
	str r3, [r0, #1240]
	str r3, [r0, #1244]
	str r3, [r0, #1248]
	str r3, [r0, #1252]
	str r3, [r0, #1256]
	str r3, [r0, #1260]
	str r3, [r0, #1264]
	str r3, [r0, #1268]
	str r3, [r0, #1272]
	str r3, [r0, #1276]
	str r3, [r0, #1280]
	str r3, [r0, #1284]
	str r3, [r0, #1288]
	str r3, [r0, #1292]
	str r3, [r0, #1296]
	str r3, [r0, #1300]
	str r3, [r0, #1304]
	str r3, [r0, #1308]
	str r3, [r0, #1312]
	str r3, [r0, #1316]
	str r3, [r0, #1320]
	str r3, [r0, #1324]
	str r3, [r0, #1328]
	str r3, [r0, #1332]
	str r3, [r0, #1336]
	str r3, [r0, #1340]
	str r3, [r0, #1344]
	str r3, [r0, #1348]
	str r3, [r0, #1352]
	str r3, [r0, #1356]
	str r3, [r0, #1360]
	str r3, [r0, #1364]
	str r3, [r0, #1368]
	str r3, [r0, #1372]
	str r3, [r0, #1376]
	str r3, [r0, #1380]
	str r3, [r0, #1384]
	str r3, [r0, #1388]
	str r3, [r0, #1392]
	str r3, [r0, #1396]
	str r3, [r0, #1400]
	str r3, [r0, #1404]
	str r3, [r0, #1408]
	str r3, [r0, #1412]
	str r3, [r0, #1416]
	str r3, [r0, #1420]
	str r3, [r0, #1424]
	str r3, [r0, #1428]
	str r3, [r0, #1432]
	str r3, [r0, #1436]
	str r3, [r0, #1440]
	str r3, [r0, #1444]
	str r3, [r0, #1448]
	str r3, [r0, #1452]
	str r3, [r0, #1456]
	str r3, [r0, #1460]
	str r3, [r0, #1464]
	str r3, [r0, #1468]
	ldrb r1, [r12, #0]
	strb r1, [r0, #2048]
	ldrb r1, [r12, #1]
	strb r1, [r0, #2049]
	ldrb r1, [r12, #2]
	strb r1, [r0, #2050]
	ldrb r1, [r12, #3]
	strb r1, [r0, #2051]
	ldrb r1, [r12, #4]
	strb r1, [r0, #2052]
	ldrb r1, [r12, #5]
	strb r1, [r0, #2053]
	ldrb r1, [r12, #6]
	strb r1, [r0, #2054]
	ldrb r1, [r12, #7]
	strb r1, [r0, #2055]
	ldrb r1, [r12, #8]
	strb r1, [r0, #2056]
	ldrb r1, [r12, #9]
	strb r1, [r0, #2057]
	ldrb r1, [r12, #10]
	strb r1, [r0, #2058]
	ldrb r1, [r12, #11]
	strb r1, [r0, #2059]
	ldrb r1, [r12, #12]
	strb r1, [r0, #2060]
	ldrb r1, [r12, #13]
	strb r1, [r0, #2061]
	ldrb r1, [r12, #14]
	strb r1, [r0, #2062]
	ldrb r1, [r12, #15]
	strb r1, [r0, #2063]
	ldrb r1, [r12, #16]
	strb r1, [r0, #2064]
	ldrb r1, [r12, #17]
	strb r1, [r0, #2065]
	ldrb r1, [r12, #18]
	strb r1, [r0, #2066]
	ldrb r1, [r12, #19]
	strb r1, [r0, #2067]
	ldrb r1, [r12, #20]
	strb r1, [r0, #2068]
	ldrb r1, [r12, #21]
	strb r1, [r0, #2069]
	ldrb r1, [r12, #22]
	strb r1, [r0, #2070]
	ldrb r1, [r12, #23]
	strb r1, [r0, #2071]
	ldrb r1, [r12, #24]
	strb r1, [r0, #2072]
	ldrb r1, [r12, #25]
	strb r1, [r0, #2073]
	ldrb r1, [r12, #26]
	strb r1, [r0, #2074]
	ldrb r1, [r12, #27]
	strb r1, [r0, #2075]
	ldrb r1, [r12, #28]
	strb r1, [r0, #2076]
	ldrb r1, [r12, #29]
	strb r1, [r0, #2077]
	ldrb r1, [r12, #30]
	strb r1, [r0, #2078]
	ldrb r1, [r12, #31]
	strb r1, [r0, #2079]
	ldrb r1, [r0, #2048]
	and r1, r1, #248
	strb r1, [r0, #2048]
	ldrb r1, [r0, #2079]
	and r1, r1, #127
	orr r1, r1, #64
	strb r1, [r0, #2079]
	movw r12, #2048
	add r12, r0, r12
	str r12, [r0, #60]
	bl {vg_ed25519_comb_multiply_umaal}
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #192]
	ldr r2, [r0, #128]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #64]
	lsr r5, r3, #16
	ldr r3, [r0, #196]
	ldr r2, [r0, #132]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #68]
	lsr r5, r3, #16
	ldr r3, [r0, #200]
	ldr r2, [r0, #136]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #72]
	lsr r5, r3, #16
	ldr r3, [r0, #204]
	ldr r2, [r0, #140]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #76]
	lsr r5, r3, #16
	ldr r3, [r0, #208]
	ldr r2, [r0, #144]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #80]
	lsr r5, r3, #16
	ldr r3, [r0, #212]
	ldr r2, [r0, #148]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #84]
	lsr r5, r3, #16
	ldr r3, [r0, #216]
	ldr r2, [r0, #152]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #88]
	lsr r5, r3, #16
	ldr r3, [r0, #220]
	ldr r2, [r0, #156]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #92]
	lsr r5, r3, #16
	ldr r3, [r0, #224]
	ldr r2, [r0, #160]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #96]
	lsr r5, r3, #16
	ldr r3, [r0, #228]
	ldr r2, [r0, #164]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #100]
	lsr r5, r3, #16
	ldr r3, [r0, #232]
	ldr r2, [r0, #168]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #104]
	lsr r5, r3, #16
	ldr r3, [r0, #236]
	ldr r2, [r0, #172]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #108]
	lsr r5, r3, #16
	ldr r3, [r0, #240]
	ldr r2, [r0, #176]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #112]
	lsr r5, r3, #16
	ldr r3, [r0, #244]
	ldr r2, [r0, #180]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #116]
	lsr r5, r3, #16
	ldr r3, [r0, #248]
	ldr r2, [r0, #184]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #120]
	lsr r5, r3, #16
	ldr r3, [r0, #252]
	ldr r2, [r0, #188]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #124]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #64]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #64]
	lsr r5, r3, #16
	ldr r3, [r0, #68]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #68]
	lsr r5, r3, #16
	ldr r3, [r0, #72]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #72]
	lsr r5, r3, #16
	ldr r3, [r0, #76]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #76]
	lsr r5, r3, #16
	ldr r3, [r0, #80]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #80]
	lsr r5, r3, #16
	ldr r3, [r0, #84]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #84]
	lsr r5, r3, #16
	ldr r3, [r0, #88]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #88]
	lsr r5, r3, #16
	ldr r3, [r0, #92]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #92]
	lsr r5, r3, #16
	ldr r3, [r0, #96]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #96]
	lsr r5, r3, #16
	ldr r3, [r0, #100]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #100]
	lsr r5, r3, #16
	ldr r3, [r0, #104]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #104]
	lsr r5, r3, #16
	ldr r3, [r0, #108]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #108]
	lsr r5, r3, #16
	ldr r3, [r0, #112]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #112]
	lsr r5, r3, #16
	ldr r3, [r0, #116]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #116]
	lsr r5, r3, #16
	ldr r3, [r0, #120]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #120]
	lsr r5, r3, #16
	ldr r3, [r0, #124]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #124]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #64]
	add r3, r3, r5
	str r3, [r0, #64]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #192]
	add r3, r3, #262144
	sub r3, r3, #76
	ldr r2, [r0, #128]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #192]
	lsr r5, r3, #16
	ldr r3, [r0, #196]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #132]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #196]
	lsr r5, r3, #16
	ldr r3, [r0, #200]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #136]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #200]
	lsr r5, r3, #16
	ldr r3, [r0, #204]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #140]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #204]
	lsr r5, r3, #16
	ldr r3, [r0, #208]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #144]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #208]
	lsr r5, r3, #16
	ldr r3, [r0, #212]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #148]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #212]
	lsr r5, r3, #16
	ldr r3, [r0, #216]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #152]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #216]
	lsr r5, r3, #16
	ldr r3, [r0, #220]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #156]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #220]
	lsr r5, r3, #16
	ldr r3, [r0, #224]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #160]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #224]
	lsr r5, r3, #16
	ldr r3, [r0, #228]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #164]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #228]
	lsr r5, r3, #16
	ldr r3, [r0, #232]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #168]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #232]
	lsr r5, r3, #16
	ldr r3, [r0, #236]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #172]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #236]
	lsr r5, r3, #16
	ldr r3, [r0, #240]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #176]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #240]
	lsr r5, r3, #16
	ldr r3, [r0, #244]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #180]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #244]
	lsr r5, r3, #16
	ldr r3, [r0, #248]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #184]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #248]
	lsr r5, r3, #16
	ldr r3, [r0, #252]
	add r3, r3, #131072
	sub r3, r3, #4
	ldr r2, [r0, #188]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #252]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #192]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #192]
	lsr r5, r3, #16
	ldr r3, [r0, #196]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #196]
	lsr r5, r3, #16
	ldr r3, [r0, #200]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #200]
	lsr r5, r3, #16
	ldr r3, [r0, #204]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #204]
	lsr r5, r3, #16
	ldr r3, [r0, #208]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #208]
	lsr r5, r3, #16
	ldr r3, [r0, #212]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #212]
	lsr r5, r3, #16
	ldr r3, [r0, #216]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #216]
	lsr r5, r3, #16
	ldr r3, [r0, #220]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #220]
	lsr r5, r3, #16
	ldr r3, [r0, #224]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #224]
	lsr r5, r3, #16
	ldr r3, [r0, #228]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #228]
	lsr r5, r3, #16
	ldr r3, [r0, #232]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #232]
	lsr r5, r3, #16
	ldr r3, [r0, #236]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #236]
	lsr r5, r3, #16
	ldr r3, [r0, #240]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #240]
	lsr r5, r3, #16
	ldr r3, [r0, #244]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #244]
	lsr r5, r3, #16
	ldr r3, [r0, #248]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #248]
	lsr r5, r3, #16
	ldr r3, [r0, #252]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #252]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #192]
	add r3, r3, r5
	str r3, [r0, #192]
	movw r1, #960
	movw r2, #192
	movw r3, #192
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1024
	movw r2, #960
	movw r3, #960
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1024
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1024
	movw r2, #192
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #960
	movw r2, #960
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #960
	movw r3, #960
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1024
	movw r2, #1024
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #4
	bl {vg_gf25519_r16_sqr16_umaal}
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #9
	bl {vg_gf25519_r16_sqr16_umaal}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1152
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #19
	bl {vg_gf25519_r16_sqr17_umaal}
	movw r1, #1088
	movw r2, #1152
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #9
	bl {vg_gf25519_r16_sqr16_umaal}
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #49
	bl {vg_gf25519_r16_sqr16_umaal}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1152
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #99
	bl {vg_gf25519_r16_sqr17_umaal}
	movw r1, #1088
	movw r2, #1152
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #49
	bl {vg_gf25519_r16_sqr16_umaal}
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #5
	bl {vg_gf25519_r16_sqr15_umaal}
	movw r1, #1024
	movw r2, #1024
	movw r3, #960
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #64
	movw r2, #64
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #128
	movw r2, #128
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	ldr r3, [r0, #64]
	str r3, [r0, #1472]
	ldr r3, [r0, #68]
	str r3, [r0, #1476]
	ldr r3, [r0, #72]
	str r3, [r0, #1480]
	ldr r3, [r0, #76]
	str r3, [r0, #1484]
	ldr r3, [r0, #80]
	str r3, [r0, #1488]
	ldr r3, [r0, #84]
	str r3, [r0, #1492]
	ldr r3, [r0, #88]
	str r3, [r0, #1496]
	ldr r3, [r0, #92]
	str r3, [r0, #1500]
	ldr r3, [r0, #96]
	str r3, [r0, #1504]
	ldr r3, [r0, #100]
	str r3, [r0, #1508]
	ldr r3, [r0, #104]
	str r3, [r0, #1512]
	ldr r3, [r0, #108]
	str r3, [r0, #1516]
	ldr r3, [r0, #112]
	str r3, [r0, #1520]
	ldr r3, [r0, #116]
	str r3, [r0, #1524]
	ldr r3, [r0, #120]
	str r3, [r0, #1528]
	ldr r3, [r0, #124]
	str r3, [r0, #1532]
	movw r6, #65535
	ldr r3, [r0, #1532]
	lsr r5, r3, #15
	lsl r3, r3, #17
	lsr r3, r3, #17
	str r3, [r0, #1532]
	mov r2, #19
	mul r5, r5, r2
	ldr r3, [r0, #1472]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1472]
	lsr r5, r3, #16
	ldr r3, [r0, #1476]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1476]
	lsr r5, r3, #16
	ldr r3, [r0, #1480]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1480]
	lsr r5, r3, #16
	ldr r3, [r0, #1484]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1484]
	lsr r5, r3, #16
	ldr r3, [r0, #1488]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1488]
	lsr r5, r3, #16
	ldr r3, [r0, #1492]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1492]
	lsr r5, r3, #16
	ldr r3, [r0, #1496]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1496]
	lsr r5, r3, #16
	ldr r3, [r0, #1500]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1500]
	lsr r5, r3, #16
	ldr r3, [r0, #1504]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1504]
	lsr r5, r3, #16
	ldr r3, [r0, #1508]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1508]
	lsr r5, r3, #16
	ldr r3, [r0, #1512]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1512]
	lsr r5, r3, #16
	ldr r3, [r0, #1516]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1516]
	lsr r5, r3, #16
	ldr r3, [r0, #1520]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1520]
	lsr r5, r3, #16
	ldr r3, [r0, #1524]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1524]
	lsr r5, r3, #16
	ldr r3, [r0, #1528]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1528]
	lsr r5, r3, #16
	ldr r3, [r0, #1532]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1532]
	lsr r5, r3, #16
	mov r5, #19
	ldr r3, [r0, #1472]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1536]
	lsr r5, r3, #16
	ldr r3, [r0, #1476]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1540]
	lsr r5, r3, #16
	ldr r3, [r0, #1480]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1544]
	lsr r5, r3, #16
	ldr r3, [r0, #1484]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1548]
	lsr r5, r3, #16
	ldr r3, [r0, #1488]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1552]
	lsr r5, r3, #16
	ldr r3, [r0, #1492]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1556]
	lsr r5, r3, #16
	ldr r3, [r0, #1496]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1560]
	lsr r5, r3, #16
	ldr r3, [r0, #1500]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1564]
	lsr r5, r3, #16
	ldr r3, [r0, #1504]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1568]
	lsr r5, r3, #16
	ldr r3, [r0, #1508]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1572]
	lsr r5, r3, #16
	ldr r3, [r0, #1512]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1576]
	lsr r5, r3, #16
	ldr r3, [r0, #1516]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1580]
	lsr r5, r3, #16
	ldr r3, [r0, #1520]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1584]
	lsr r5, r3, #16
	ldr r3, [r0, #1524]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1588]
	lsr r5, r3, #16
	ldr r3, [r0, #1528]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1592]
	lsr r5, r3, #16
	ldr r3, [r0, #1532]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1596]
	lsr r5, r3, #16
	ldr r3, [r0, #1596]
	lsr r9, r3, #15
	mov r1, #0
	sub r9, r1, r9
	lsl r3, r3, #17
	lsr r3, r3, #17
	str r3, [r0, #1596]
	ldr r3, [r0, #1472]
	ldr r2, [r0, #1536]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1472]
	ldr r3, [r0, #1476]
	ldr r2, [r0, #1540]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1476]
	ldr r3, [r0, #1480]
	ldr r2, [r0, #1544]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1480]
	ldr r3, [r0, #1484]
	ldr r2, [r0, #1548]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1484]
	ldr r3, [r0, #1488]
	ldr r2, [r0, #1552]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1488]
	ldr r3, [r0, #1492]
	ldr r2, [r0, #1556]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1492]
	ldr r3, [r0, #1496]
	ldr r2, [r0, #1560]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1496]
	ldr r3, [r0, #1500]
	ldr r2, [r0, #1564]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1500]
	ldr r3, [r0, #1504]
	ldr r2, [r0, #1568]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1504]
	ldr r3, [r0, #1508]
	ldr r2, [r0, #1572]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1508]
	ldr r3, [r0, #1512]
	ldr r2, [r0, #1576]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1512]
	ldr r3, [r0, #1516]
	ldr r2, [r0, #1580]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1516]
	ldr r3, [r0, #1520]
	ldr r2, [r0, #1584]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1520]
	ldr r3, [r0, #1524]
	ldr r2, [r0, #1588]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1524]
	ldr r3, [r0, #1528]
	ldr r2, [r0, #1592]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1528]
	ldr r3, [r0, #1532]
	ldr r2, [r0, #1596]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1532]
	movw r12, #8172
	add r12, r0, r12
	ldr lr, [r12, #0]
	ldr r12, [r0, #48]
	ldr r3, [r0, #1472]
	strb r3, [r12, #0]
	lsr r3, r3, #8
	strb r3, [r12, #1]
	ldr r3, [r0, #1476]
	strb r3, [r12, #2]
	lsr r3, r3, #8
	strb r3, [r12, #3]
	ldr r3, [r0, #1480]
	strb r3, [r12, #4]
	lsr r3, r3, #8
	strb r3, [r12, #5]
	ldr r3, [r0, #1484]
	strb r3, [r12, #6]
	lsr r3, r3, #8
	strb r3, [r12, #7]
	ldr r3, [r0, #1488]
	strb r3, [r12, #8]
	lsr r3, r3, #8
	strb r3, [r12, #9]
	ldr r3, [r0, #1492]
	strb r3, [r12, #10]
	lsr r3, r3, #8
	strb r3, [r12, #11]
	ldr r3, [r0, #1496]
	strb r3, [r12, #12]
	lsr r3, r3, #8
	strb r3, [r12, #13]
	ldr r3, [r0, #1500]
	strb r3, [r12, #14]
	lsr r3, r3, #8
	strb r3, [r12, #15]
	ldr r3, [r0, #1504]
	strb r3, [r12, #16]
	lsr r3, r3, #8
	strb r3, [r12, #17]
	ldr r3, [r0, #1508]
	strb r3, [r12, #18]
	lsr r3, r3, #8
	strb r3, [r12, #19]
	ldr r3, [r0, #1512]
	strb r3, [r12, #20]
	lsr r3, r3, #8
	strb r3, [r12, #21]
	ldr r3, [r0, #1516]
	strb r3, [r12, #22]
	lsr r3, r3, #8
	strb r3, [r12, #23]
	ldr r3, [r0, #1520]
	strb r3, [r12, #24]
	lsr r3, r3, #8
	strb r3, [r12, #25]
	ldr r3, [r0, #1524]
	strb r3, [r12, #26]
	lsr r3, r3, #8
	strb r3, [r12, #27]
	ldr r3, [r0, #1528]
	strb r3, [r12, #28]
	lsr r3, r3, #8
	strb r3, [r12, #29]
	ldr r3, [r0, #1532]
	strb r3, [r12, #30]
	lsr r3, r3, #8
	strb r3, [r12, #31]
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr r11, [r0, #28]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_x25519_base:
	str r4, [r2, #0]
	str r5, [r2, #4]
	str r6, [r2, #8]
	str r7, [r2, #12]
	str r8, [r2, #16]
	str r9, [r2, #20]
	str r10, [r2, #24]
	str r11, [r2, #28]
	str r0, [r2, #48]
	mov r0, r2
	movw r12, #8172
	add r12, r0, r12
	str lr, [r12, #0]
	mov r12, r1
	mov r3, #0
	str r3, [r0, #64]
	str r3, [r0, #68]
	str r3, [r0, #72]
	str r3, [r0, #76]
	str r3, [r0, #80]
	str r3, [r0, #84]
	str r3, [r0, #88]
	str r3, [r0, #92]
	str r3, [r0, #96]
	str r3, [r0, #100]
	str r3, [r0, #104]
	str r3, [r0, #108]
	str r3, [r0, #112]
	str r3, [r0, #116]
	str r3, [r0, #120]
	str r3, [r0, #124]
	str r3, [r0, #128]
	str r3, [r0, #132]
	str r3, [r0, #136]
	str r3, [r0, #140]
	str r3, [r0, #144]
	str r3, [r0, #148]
	str r3, [r0, #152]
	str r3, [r0, #156]
	str r3, [r0, #160]
	str r3, [r0, #164]
	str r3, [r0, #168]
	str r3, [r0, #172]
	str r3, [r0, #176]
	str r3, [r0, #180]
	str r3, [r0, #184]
	str r3, [r0, #188]
	str r3, [r0, #192]
	str r3, [r0, #196]
	str r3, [r0, #200]
	str r3, [r0, #204]
	str r3, [r0, #208]
	str r3, [r0, #212]
	str r3, [r0, #216]
	str r3, [r0, #220]
	str r3, [r0, #224]
	str r3, [r0, #228]
	str r3, [r0, #232]
	str r3, [r0, #236]
	str r3, [r0, #240]
	str r3, [r0, #244]
	str r3, [r0, #248]
	str r3, [r0, #252]
	str r3, [r0, #256]
	str r3, [r0, #260]
	str r3, [r0, #264]
	str r3, [r0, #268]
	str r3, [r0, #272]
	str r3, [r0, #276]
	str r3, [r0, #280]
	str r3, [r0, #284]
	str r3, [r0, #288]
	str r3, [r0, #292]
	str r3, [r0, #296]
	str r3, [r0, #300]
	str r3, [r0, #304]
	str r3, [r0, #308]
	str r3, [r0, #312]
	str r3, [r0, #316]
	str r3, [r0, #320]
	str r3, [r0, #324]
	str r3, [r0, #328]
	str r3, [r0, #332]
	str r3, [r0, #336]
	str r3, [r0, #340]
	str r3, [r0, #344]
	str r3, [r0, #348]
	str r3, [r0, #352]
	str r3, [r0, #356]
	str r3, [r0, #360]
	str r3, [r0, #364]
	str r3, [r0, #368]
	str r3, [r0, #372]
	str r3, [r0, #376]
	str r3, [r0, #380]
	str r3, [r0, #384]
	str r3, [r0, #388]
	str r3, [r0, #392]
	str r3, [r0, #396]
	str r3, [r0, #400]
	str r3, [r0, #404]
	str r3, [r0, #408]
	str r3, [r0, #412]
	str r3, [r0, #416]
	str r3, [r0, #420]
	str r3, [r0, #424]
	str r3, [r0, #428]
	str r3, [r0, #432]
	str r3, [r0, #436]
	str r3, [r0, #440]
	str r3, [r0, #444]
	str r3, [r0, #448]
	str r3, [r0, #452]
	str r3, [r0, #456]
	str r3, [r0, #460]
	str r3, [r0, #464]
	str r3, [r0, #468]
	str r3, [r0, #472]
	str r3, [r0, #476]
	str r3, [r0, #480]
	str r3, [r0, #484]
	str r3, [r0, #488]
	str r3, [r0, #492]
	str r3, [r0, #496]
	str r3, [r0, #500]
	str r3, [r0, #504]
	str r3, [r0, #508]
	str r3, [r0, #512]
	str r3, [r0, #516]
	str r3, [r0, #520]
	str r3, [r0, #524]
	str r3, [r0, #528]
	str r3, [r0, #532]
	str r3, [r0, #536]
	str r3, [r0, #540]
	str r3, [r0, #544]
	str r3, [r0, #548]
	str r3, [r0, #552]
	str r3, [r0, #556]
	str r3, [r0, #560]
	str r3, [r0, #564]
	str r3, [r0, #568]
	str r3, [r0, #572]
	str r3, [r0, #576]
	str r3, [r0, #580]
	str r3, [r0, #584]
	str r3, [r0, #588]
	str r3, [r0, #592]
	str r3, [r0, #596]
	str r3, [r0, #600]
	str r3, [r0, #604]
	str r3, [r0, #608]
	str r3, [r0, #612]
	str r3, [r0, #616]
	str r3, [r0, #620]
	str r3, [r0, #624]
	str r3, [r0, #628]
	str r3, [r0, #632]
	str r3, [r0, #636]
	str r3, [r0, #640]
	str r3, [r0, #644]
	str r3, [r0, #648]
	str r3, [r0, #652]
	str r3, [r0, #656]
	str r3, [r0, #660]
	str r3, [r0, #664]
	str r3, [r0, #668]
	str r3, [r0, #672]
	str r3, [r0, #676]
	str r3, [r0, #680]
	str r3, [r0, #684]
	str r3, [r0, #688]
	str r3, [r0, #692]
	str r3, [r0, #696]
	str r3, [r0, #700]
	str r3, [r0, #704]
	str r3, [r0, #708]
	str r3, [r0, #712]
	str r3, [r0, #716]
	str r3, [r0, #720]
	str r3, [r0, #724]
	str r3, [r0, #728]
	str r3, [r0, #732]
	str r3, [r0, #736]
	str r3, [r0, #740]
	str r3, [r0, #744]
	str r3, [r0, #748]
	str r3, [r0, #752]
	str r3, [r0, #756]
	str r3, [r0, #760]
	str r3, [r0, #764]
	str r3, [r0, #768]
	str r3, [r0, #772]
	str r3, [r0, #776]
	str r3, [r0, #780]
	str r3, [r0, #784]
	str r3, [r0, #788]
	str r3, [r0, #792]
	str r3, [r0, #796]
	str r3, [r0, #800]
	str r3, [r0, #804]
	str r3, [r0, #808]
	str r3, [r0, #812]
	str r3, [r0, #816]
	str r3, [r0, #820]
	str r3, [r0, #824]
	str r3, [r0, #828]
	str r3, [r0, #832]
	str r3, [r0, #836]
	str r3, [r0, #840]
	str r3, [r0, #844]
	str r3, [r0, #848]
	str r3, [r0, #852]
	str r3, [r0, #856]
	str r3, [r0, #860]
	str r3, [r0, #864]
	str r3, [r0, #868]
	str r3, [r0, #872]
	str r3, [r0, #876]
	str r3, [r0, #880]
	str r3, [r0, #884]
	str r3, [r0, #888]
	str r3, [r0, #892]
	str r3, [r0, #896]
	str r3, [r0, #900]
	str r3, [r0, #904]
	str r3, [r0, #908]
	str r3, [r0, #912]
	str r3, [r0, #916]
	str r3, [r0, #920]
	str r3, [r0, #924]
	str r3, [r0, #928]
	str r3, [r0, #932]
	str r3, [r0, #936]
	str r3, [r0, #940]
	str r3, [r0, #944]
	str r3, [r0, #948]
	str r3, [r0, #952]
	str r3, [r0, #956]
	str r3, [r0, #960]
	str r3, [r0, #964]
	str r3, [r0, #968]
	str r3, [r0, #972]
	str r3, [r0, #976]
	str r3, [r0, #980]
	str r3, [r0, #984]
	str r3, [r0, #988]
	str r3, [r0, #992]
	str r3, [r0, #996]
	str r3, [r0, #1000]
	str r3, [r0, #1004]
	str r3, [r0, #1008]
	str r3, [r0, #1012]
	str r3, [r0, #1016]
	str r3, [r0, #1020]
	str r3, [r0, #1024]
	str r3, [r0, #1028]
	str r3, [r0, #1032]
	str r3, [r0, #1036]
	str r3, [r0, #1040]
	str r3, [r0, #1044]
	str r3, [r0, #1048]
	str r3, [r0, #1052]
	str r3, [r0, #1056]
	str r3, [r0, #1060]
	str r3, [r0, #1064]
	str r3, [r0, #1068]
	str r3, [r0, #1072]
	str r3, [r0, #1076]
	str r3, [r0, #1080]
	str r3, [r0, #1084]
	str r3, [r0, #1088]
	str r3, [r0, #1092]
	str r3, [r0, #1096]
	str r3, [r0, #1100]
	str r3, [r0, #1104]
	str r3, [r0, #1108]
	str r3, [r0, #1112]
	str r3, [r0, #1116]
	str r3, [r0, #1120]
	str r3, [r0, #1124]
	str r3, [r0, #1128]
	str r3, [r0, #1132]
	str r3, [r0, #1136]
	str r3, [r0, #1140]
	str r3, [r0, #1144]
	str r3, [r0, #1148]
	str r3, [r0, #1152]
	str r3, [r0, #1156]
	str r3, [r0, #1160]
	str r3, [r0, #1164]
	str r3, [r0, #1168]
	str r3, [r0, #1172]
	str r3, [r0, #1176]
	str r3, [r0, #1180]
	str r3, [r0, #1184]
	str r3, [r0, #1188]
	str r3, [r0, #1192]
	str r3, [r0, #1196]
	str r3, [r0, #1200]
	str r3, [r0, #1204]
	str r3, [r0, #1208]
	str r3, [r0, #1212]
	str r3, [r0, #1216]
	str r3, [r0, #1220]
	str r3, [r0, #1224]
	str r3, [r0, #1228]
	str r3, [r0, #1232]
	str r3, [r0, #1236]
	str r3, [r0, #1240]
	str r3, [r0, #1244]
	str r3, [r0, #1248]
	str r3, [r0, #1252]
	str r3, [r0, #1256]
	str r3, [r0, #1260]
	str r3, [r0, #1264]
	str r3, [r0, #1268]
	str r3, [r0, #1272]
	str r3, [r0, #1276]
	str r3, [r0, #1280]
	str r3, [r0, #1284]
	str r3, [r0, #1288]
	str r3, [r0, #1292]
	str r3, [r0, #1296]
	str r3, [r0, #1300]
	str r3, [r0, #1304]
	str r3, [r0, #1308]
	str r3, [r0, #1312]
	str r3, [r0, #1316]
	str r3, [r0, #1320]
	str r3, [r0, #1324]
	str r3, [r0, #1328]
	str r3, [r0, #1332]
	str r3, [r0, #1336]
	str r3, [r0, #1340]
	str r3, [r0, #1344]
	str r3, [r0, #1348]
	str r3, [r0, #1352]
	str r3, [r0, #1356]
	str r3, [r0, #1360]
	str r3, [r0, #1364]
	str r3, [r0, #1368]
	str r3, [r0, #1372]
	str r3, [r0, #1376]
	str r3, [r0, #1380]
	str r3, [r0, #1384]
	str r3, [r0, #1388]
	str r3, [r0, #1392]
	str r3, [r0, #1396]
	str r3, [r0, #1400]
	str r3, [r0, #1404]
	str r3, [r0, #1408]
	str r3, [r0, #1412]
	str r3, [r0, #1416]
	str r3, [r0, #1420]
	str r3, [r0, #1424]
	str r3, [r0, #1428]
	str r3, [r0, #1432]
	str r3, [r0, #1436]
	str r3, [r0, #1440]
	str r3, [r0, #1444]
	str r3, [r0, #1448]
	str r3, [r0, #1452]
	str r3, [r0, #1456]
	str r3, [r0, #1460]
	str r3, [r0, #1464]
	str r3, [r0, #1468]
	ldrb r1, [r12, #0]
	strb r1, [r0, #2048]
	ldrb r1, [r12, #1]
	strb r1, [r0, #2049]
	ldrb r1, [r12, #2]
	strb r1, [r0, #2050]
	ldrb r1, [r12, #3]
	strb r1, [r0, #2051]
	ldrb r1, [r12, #4]
	strb r1, [r0, #2052]
	ldrb r1, [r12, #5]
	strb r1, [r0, #2053]
	ldrb r1, [r12, #6]
	strb r1, [r0, #2054]
	ldrb r1, [r12, #7]
	strb r1, [r0, #2055]
	ldrb r1, [r12, #8]
	strb r1, [r0, #2056]
	ldrb r1, [r12, #9]
	strb r1, [r0, #2057]
	ldrb r1, [r12, #10]
	strb r1, [r0, #2058]
	ldrb r1, [r12, #11]
	strb r1, [r0, #2059]
	ldrb r1, [r12, #12]
	strb r1, [r0, #2060]
	ldrb r1, [r12, #13]
	strb r1, [r0, #2061]
	ldrb r1, [r12, #14]
	strb r1, [r0, #2062]
	ldrb r1, [r12, #15]
	strb r1, [r0, #2063]
	ldrb r1, [r12, #16]
	strb r1, [r0, #2064]
	ldrb r1, [r12, #17]
	strb r1, [r0, #2065]
	ldrb r1, [r12, #18]
	strb r1, [r0, #2066]
	ldrb r1, [r12, #19]
	strb r1, [r0, #2067]
	ldrb r1, [r12, #20]
	strb r1, [r0, #2068]
	ldrb r1, [r12, #21]
	strb r1, [r0, #2069]
	ldrb r1, [r12, #22]
	strb r1, [r0, #2070]
	ldrb r1, [r12, #23]
	strb r1, [r0, #2071]
	ldrb r1, [r12, #24]
	strb r1, [r0, #2072]
	ldrb r1, [r12, #25]
	strb r1, [r0, #2073]
	ldrb r1, [r12, #26]
	strb r1, [r0, #2074]
	ldrb r1, [r12, #27]
	strb r1, [r0, #2075]
	ldrb r1, [r12, #28]
	strb r1, [r0, #2076]
	ldrb r1, [r12, #29]
	strb r1, [r0, #2077]
	ldrb r1, [r12, #30]
	strb r1, [r0, #2078]
	ldrb r1, [r12, #31]
	strb r1, [r0, #2079]
	ldrb r1, [r0, #2048]
	and r1, r1, #248
	strb r1, [r0, #2048]
	ldrb r1, [r0, #2079]
	and r1, r1, #127
	orr r1, r1, #64
	strb r1, [r0, #2079]
	movw r12, #2048
	add r12, r0, r12
	str r12, [r0, #60]
	bl {vg_ed25519_comb_multiply}
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #192]
	ldr r2, [r0, #128]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #64]
	lsr r5, r3, #16
	ldr r3, [r0, #196]
	ldr r2, [r0, #132]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #68]
	lsr r5, r3, #16
	ldr r3, [r0, #200]
	ldr r2, [r0, #136]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #72]
	lsr r5, r3, #16
	ldr r3, [r0, #204]
	ldr r2, [r0, #140]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #76]
	lsr r5, r3, #16
	ldr r3, [r0, #208]
	ldr r2, [r0, #144]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #80]
	lsr r5, r3, #16
	ldr r3, [r0, #212]
	ldr r2, [r0, #148]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #84]
	lsr r5, r3, #16
	ldr r3, [r0, #216]
	ldr r2, [r0, #152]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #88]
	lsr r5, r3, #16
	ldr r3, [r0, #220]
	ldr r2, [r0, #156]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #92]
	lsr r5, r3, #16
	ldr r3, [r0, #224]
	ldr r2, [r0, #160]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #96]
	lsr r5, r3, #16
	ldr r3, [r0, #228]
	ldr r2, [r0, #164]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #100]
	lsr r5, r3, #16
	ldr r3, [r0, #232]
	ldr r2, [r0, #168]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #104]
	lsr r5, r3, #16
	ldr r3, [r0, #236]
	ldr r2, [r0, #172]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #108]
	lsr r5, r3, #16
	ldr r3, [r0, #240]
	ldr r2, [r0, #176]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #112]
	lsr r5, r3, #16
	ldr r3, [r0, #244]
	ldr r2, [r0, #180]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #116]
	lsr r5, r3, #16
	ldr r3, [r0, #248]
	ldr r2, [r0, #184]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #120]
	lsr r5, r3, #16
	ldr r3, [r0, #252]
	ldr r2, [r0, #188]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #124]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #64]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #64]
	lsr r5, r3, #16
	ldr r3, [r0, #68]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #68]
	lsr r5, r3, #16
	ldr r3, [r0, #72]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #72]
	lsr r5, r3, #16
	ldr r3, [r0, #76]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #76]
	lsr r5, r3, #16
	ldr r3, [r0, #80]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #80]
	lsr r5, r3, #16
	ldr r3, [r0, #84]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #84]
	lsr r5, r3, #16
	ldr r3, [r0, #88]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #88]
	lsr r5, r3, #16
	ldr r3, [r0, #92]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #92]
	lsr r5, r3, #16
	ldr r3, [r0, #96]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #96]
	lsr r5, r3, #16
	ldr r3, [r0, #100]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #100]
	lsr r5, r3, #16
	ldr r3, [r0, #104]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #104]
	lsr r5, r3, #16
	ldr r3, [r0, #108]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #108]
	lsr r5, r3, #16
	ldr r3, [r0, #112]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #112]
	lsr r5, r3, #16
	ldr r3, [r0, #116]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #116]
	lsr r5, r3, #16
	ldr r3, [r0, #120]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #120]
	lsr r5, r3, #16
	ldr r3, [r0, #124]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #124]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #64]
	add r3, r3, r5
	str r3, [r0, #64]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #192]
	add r3, r3, #262144
	sub r3, r3, #76
	ldr r2, [r0, #128]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #192]
	lsr r5, r3, #16
	ldr r3, [r0, #196]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #132]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #196]
	lsr r5, r3, #16
	ldr r3, [r0, #200]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #136]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #200]
	lsr r5, r3, #16
	ldr r3, [r0, #204]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #140]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #204]
	lsr r5, r3, #16
	ldr r3, [r0, #208]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #144]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #208]
	lsr r5, r3, #16
	ldr r3, [r0, #212]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #148]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #212]
	lsr r5, r3, #16
	ldr r3, [r0, #216]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #152]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #216]
	lsr r5, r3, #16
	ldr r3, [r0, #220]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #156]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #220]
	lsr r5, r3, #16
	ldr r3, [r0, #224]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #160]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #224]
	lsr r5, r3, #16
	ldr r3, [r0, #228]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #164]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #228]
	lsr r5, r3, #16
	ldr r3, [r0, #232]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #168]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #232]
	lsr r5, r3, #16
	ldr r3, [r0, #236]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #172]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #236]
	lsr r5, r3, #16
	ldr r3, [r0, #240]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #176]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #240]
	lsr r5, r3, #16
	ldr r3, [r0, #244]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #180]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #244]
	lsr r5, r3, #16
	ldr r3, [r0, #248]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #184]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #248]
	lsr r5, r3, #16
	ldr r3, [r0, #252]
	add r3, r3, #131072
	sub r3, r3, #4
	ldr r2, [r0, #188]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #252]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #192]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #192]
	lsr r5, r3, #16
	ldr r3, [r0, #196]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #196]
	lsr r5, r3, #16
	ldr r3, [r0, #200]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #200]
	lsr r5, r3, #16
	ldr r3, [r0, #204]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #204]
	lsr r5, r3, #16
	ldr r3, [r0, #208]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #208]
	lsr r5, r3, #16
	ldr r3, [r0, #212]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #212]
	lsr r5, r3, #16
	ldr r3, [r0, #216]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #216]
	lsr r5, r3, #16
	ldr r3, [r0, #220]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #220]
	lsr r5, r3, #16
	ldr r3, [r0, #224]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #224]
	lsr r5, r3, #16
	ldr r3, [r0, #228]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #228]
	lsr r5, r3, #16
	ldr r3, [r0, #232]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #232]
	lsr r5, r3, #16
	ldr r3, [r0, #236]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #236]
	lsr r5, r3, #16
	ldr r3, [r0, #240]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #240]
	lsr r5, r3, #16
	ldr r3, [r0, #244]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #244]
	lsr r5, r3, #16
	ldr r3, [r0, #248]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #248]
	lsr r5, r3, #16
	ldr r3, [r0, #252]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #252]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #192]
	add r3, r3, r5
	str r3, [r0, #192]
	movw r1, #960
	movw r2, #192
	movw r3, #192
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #960
	movw r3, #960
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #192
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #960
	movw r2, #960
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #960
	movw r3, #960
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #1024
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #4
	bl {vg_gf25519_r16_sqr16}
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #9
	bl {vg_gf25519_r16_sqr16}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1152
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #19
	bl {vg_gf25519_r16_sqr17}
	movw r1, #1088
	movw r2, #1152
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #9
	bl {vg_gf25519_r16_sqr16}
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #49
	bl {vg_gf25519_r16_sqr16}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1152
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #99
	bl {vg_gf25519_r16_sqr17}
	movw r1, #1088
	movw r2, #1152
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #49
	bl {vg_gf25519_r16_sqr16}
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #5
	bl {vg_gf25519_r16_sqr15}
	movw r1, #1024
	movw r2, #1024
	movw r3, #960
	bl {vg_gf25519_r16_mul}
	movw r1, #64
	movw r2, #64
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #128
	movw r2, #128
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	ldr r3, [r0, #64]
	str r3, [r0, #1472]
	ldr r3, [r0, #68]
	str r3, [r0, #1476]
	ldr r3, [r0, #72]
	str r3, [r0, #1480]
	ldr r3, [r0, #76]
	str r3, [r0, #1484]
	ldr r3, [r0, #80]
	str r3, [r0, #1488]
	ldr r3, [r0, #84]
	str r3, [r0, #1492]
	ldr r3, [r0, #88]
	str r3, [r0, #1496]
	ldr r3, [r0, #92]
	str r3, [r0, #1500]
	ldr r3, [r0, #96]
	str r3, [r0, #1504]
	ldr r3, [r0, #100]
	str r3, [r0, #1508]
	ldr r3, [r0, #104]
	str r3, [r0, #1512]
	ldr r3, [r0, #108]
	str r3, [r0, #1516]
	ldr r3, [r0, #112]
	str r3, [r0, #1520]
	ldr r3, [r0, #116]
	str r3, [r0, #1524]
	ldr r3, [r0, #120]
	str r3, [r0, #1528]
	ldr r3, [r0, #124]
	str r3, [r0, #1532]
	movw r6, #65535
	ldr r3, [r0, #1532]
	lsr r5, r3, #15
	lsl r3, r3, #17
	lsr r3, r3, #17
	str r3, [r0, #1532]
	mov r2, #19
	mul r5, r5, r2
	ldr r3, [r0, #1472]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1472]
	lsr r5, r3, #16
	ldr r3, [r0, #1476]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1476]
	lsr r5, r3, #16
	ldr r3, [r0, #1480]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1480]
	lsr r5, r3, #16
	ldr r3, [r0, #1484]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1484]
	lsr r5, r3, #16
	ldr r3, [r0, #1488]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1488]
	lsr r5, r3, #16
	ldr r3, [r0, #1492]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1492]
	lsr r5, r3, #16
	ldr r3, [r0, #1496]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1496]
	lsr r5, r3, #16
	ldr r3, [r0, #1500]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1500]
	lsr r5, r3, #16
	ldr r3, [r0, #1504]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1504]
	lsr r5, r3, #16
	ldr r3, [r0, #1508]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1508]
	lsr r5, r3, #16
	ldr r3, [r0, #1512]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1512]
	lsr r5, r3, #16
	ldr r3, [r0, #1516]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1516]
	lsr r5, r3, #16
	ldr r3, [r0, #1520]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1520]
	lsr r5, r3, #16
	ldr r3, [r0, #1524]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1524]
	lsr r5, r3, #16
	ldr r3, [r0, #1528]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1528]
	lsr r5, r3, #16
	ldr r3, [r0, #1532]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1532]
	lsr r5, r3, #16
	mov r5, #19
	ldr r3, [r0, #1472]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1536]
	lsr r5, r3, #16
	ldr r3, [r0, #1476]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1540]
	lsr r5, r3, #16
	ldr r3, [r0, #1480]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1544]
	lsr r5, r3, #16
	ldr r3, [r0, #1484]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1548]
	lsr r5, r3, #16
	ldr r3, [r0, #1488]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1552]
	lsr r5, r3, #16
	ldr r3, [r0, #1492]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1556]
	lsr r5, r3, #16
	ldr r3, [r0, #1496]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1560]
	lsr r5, r3, #16
	ldr r3, [r0, #1500]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1564]
	lsr r5, r3, #16
	ldr r3, [r0, #1504]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1568]
	lsr r5, r3, #16
	ldr r3, [r0, #1508]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1572]
	lsr r5, r3, #16
	ldr r3, [r0, #1512]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1576]
	lsr r5, r3, #16
	ldr r3, [r0, #1516]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1580]
	lsr r5, r3, #16
	ldr r3, [r0, #1520]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1584]
	lsr r5, r3, #16
	ldr r3, [r0, #1524]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1588]
	lsr r5, r3, #16
	ldr r3, [r0, #1528]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1592]
	lsr r5, r3, #16
	ldr r3, [r0, #1532]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1596]
	lsr r5, r3, #16
	ldr r3, [r0, #1596]
	lsr r9, r3, #15
	mov r1, #0
	sub r9, r1, r9
	lsl r3, r3, #17
	lsr r3, r3, #17
	str r3, [r0, #1596]
	ldr r3, [r0, #1472]
	ldr r2, [r0, #1536]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1472]
	ldr r3, [r0, #1476]
	ldr r2, [r0, #1540]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1476]
	ldr r3, [r0, #1480]
	ldr r2, [r0, #1544]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1480]
	ldr r3, [r0, #1484]
	ldr r2, [r0, #1548]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1484]
	ldr r3, [r0, #1488]
	ldr r2, [r0, #1552]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1488]
	ldr r3, [r0, #1492]
	ldr r2, [r0, #1556]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1492]
	ldr r3, [r0, #1496]
	ldr r2, [r0, #1560]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1496]
	ldr r3, [r0, #1500]
	ldr r2, [r0, #1564]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1500]
	ldr r3, [r0, #1504]
	ldr r2, [r0, #1568]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1504]
	ldr r3, [r0, #1508]
	ldr r2, [r0, #1572]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1508]
	ldr r3, [r0, #1512]
	ldr r2, [r0, #1576]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1512]
	ldr r3, [r0, #1516]
	ldr r2, [r0, #1580]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1516]
	ldr r3, [r0, #1520]
	ldr r2, [r0, #1584]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1520]
	ldr r3, [r0, #1524]
	ldr r2, [r0, #1588]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1524]
	ldr r3, [r0, #1528]
	ldr r2, [r0, #1592]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1528]
	ldr r3, [r0, #1532]
	ldr r2, [r0, #1596]
	eor r2, r2, r3
	and r2, r2, r9
	eor r3, r3, r2
	str r3, [r0, #1532]
	movw r12, #8172
	add r12, r0, r12
	ldr lr, [r12, #0]
	ldr r12, [r0, #48]
	ldr r3, [r0, #1472]
	strb r3, [r12, #0]
	lsr r3, r3, #8
	strb r3, [r12, #1]
	ldr r3, [r0, #1476]
	strb r3, [r12, #2]
	lsr r3, r3, #8
	strb r3, [r12, #3]
	ldr r3, [r0, #1480]
	strb r3, [r12, #4]
	lsr r3, r3, #8
	strb r3, [r12, #5]
	ldr r3, [r0, #1484]
	strb r3, [r12, #6]
	lsr r3, r3, #8
	strb r3, [r12, #7]
	ldr r3, [r0, #1488]
	strb r3, [r12, #8]
	lsr r3, r3, #8
	strb r3, [r12, #9]
	ldr r3, [r0, #1492]
	strb r3, [r12, #10]
	lsr r3, r3, #8
	strb r3, [r12, #11]
	ldr r3, [r0, #1496]
	strb r3, [r12, #12]
	lsr r3, r3, #8
	strb r3, [r12, #13]
	ldr r3, [r0, #1500]
	strb r3, [r12, #14]
	lsr r3, r3, #8
	strb r3, [r12, #15]
	ldr r3, [r0, #1504]
	strb r3, [r12, #16]
	lsr r3, r3, #8
	strb r3, [r12, #17]
	ldr r3, [r0, #1508]
	strb r3, [r12, #18]
	lsr r3, r3, #8
	strb r3, [r12, #19]
	ldr r3, [r0, #1512]
	strb r3, [r12, #20]
	lsr r3, r3, #8
	strb r3, [r12, #21]
	ldr r3, [r0, #1516]
	strb r3, [r12, #22]
	lsr r3, r3, #8
	strb r3, [r12, #23]
	ldr r3, [r0, #1520]
	strb r3, [r12, #24]
	lsr r3, r3, #8
	strb r3, [r12, #25]
	ldr r3, [r0, #1524]
	strb r3, [r12, #26]
	lsr r3, r3, #8
	strb r3, [r12, #27]
	ldr r3, [r0, #1528]
	strb r3, [r12, #28]
	lsr r3, r3, #8
	strb r3, [r12, #29]
	ldr r3, [r0, #1532]
	strb r3, [r12, #30]
	lsr r3, r3, #8
	strb r3, [r12, #31]
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr r11, [r0, #28]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5
