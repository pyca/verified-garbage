// The functions of `src/internal/vg_sm4_expand_key_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_expand_key_core:
	sub sp, sp, #1456
	ldr r12, [sp]
	mov r12, #0
	add r2, sp, #0
	str r4, [r2, #1408]
	str r5, [r2, #1412]
	str r6, [r2, #1416]
	str r7, [r2, #1420]
	str r8, [r2, #1424]
	str r9, [r2, #1428]
	str r10, [r2, #1432]
	str r11, [r2, #1436]
	str lr, [r2, #1440]
	mov r8, r2
	str r1, [r8, #1448]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #384]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #388]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #392]
	movw r12, #0
	movt r12, #255
	str r12, [r8, #396]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #400]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #404]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #408]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #412]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #416]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #420]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #424]
	movw r12, #255
	movt r12, #255
	str r12, [r8, #428]
	movw r12, #255
	movt r12, #65280
	str r12, [r8, #432]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #436]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #440]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #444]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #448]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #452]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #456]
	movw r12, #65535
	movt r12, #65280
	str r12, [r8, #460]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #464]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #468]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #472]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #476]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #480]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #484]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #488]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #492]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #496]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #500]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #504]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #508]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #512]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #516]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #520]
	movw r12, #0
	movt r12, #255
	str r12, [r8, #524]
	movw r12, #65535
	movt r12, #255
	str r12, [r8, #528]
	movw r12, #65535
	movt r12, #255
	str r12, [r8, #532]
	movw r12, #65535
	movt r12, #255
	str r12, [r8, #536]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #540]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #544]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #548]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #552]
	movw r12, #255
	movt r12, #255
	str r12, [r8, #556]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #560]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #564]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #568]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #572]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #576]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #580]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #584]
	movw r12, #65535
	movt r12, #65280
	str r12, [r8, #588]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #592]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #596]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #600]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #604]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #608]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #612]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #616]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #620]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #624]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #628]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #632]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #636]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #640]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #644]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #648]
	movw r12, #0
	movt r12, #255
	str r12, [r8, #652]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #656]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #660]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #664]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #668]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #672]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #676]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #680]
	movw r12, #255
	movt r12, #255
	str r12, [r8, #684]
	movw r12, #255
	movt r12, #65280
	str r12, [r8, #688]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #692]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #696]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #700]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #704]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #708]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #712]
	movw r12, #65535
	movt r12, #65280
	str r12, [r8, #716]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #720]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #724]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #728]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #732]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #736]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #740]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #744]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #748]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #752]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #756]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #760]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #764]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #768]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #772]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #776]
	movw r12, #0
	movt r12, #255
	str r12, [r8, #780]
	movw r12, #65535
	movt r12, #255
	str r12, [r8, #784]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #788]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #792]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #796]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #800]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #804]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #808]
	movw r12, #255
	movt r12, #255
	str r12, [r8, #812]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #816]
	movw r12, #65535
	movt r12, #255
	str r12, [r8, #820]
	movw r12, #65535
	movt r12, #255
	str r12, [r8, #824]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #828]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #832]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #836]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #840]
	movw r12, #65535
	movt r12, #65280
	str r12, [r8, #844]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #848]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #852]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #856]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #860]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #864]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #868]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #872]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #876]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #880]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #884]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #888]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #892]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #896]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #900]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #904]
	movw r12, #0
	movt r12, #255
	str r12, [r8, #908]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #912]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #916]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #920]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #924]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #928]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #932]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #936]
	movw r12, #255
	movt r12, #255
	str r12, [r8, #940]
	movw r12, #255
	movt r12, #65280
	str r12, [r8, #944]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #948]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #952]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #956]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #960]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #964]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #968]
	movw r12, #65535
	movt r12, #65280
	str r12, [r8, #972]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #976]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #980]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #984]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #988]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #992]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #996]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #1000]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1004]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #1008]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #1012]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1016]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1020]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1024]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1028]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #1032]
	movw r12, #0
	movt r12, #255
	str r12, [r8, #1036]
	movw r12, #65535
	movt r12, #255
	str r12, [r8, #1040]
	movw r12, #65535
	movt r12, #255
	str r12, [r8, #1044]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #1048]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1052]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1056]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1060]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #1064]
	movw r12, #255
	movt r12, #255
	str r12, [r8, #1068]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1072]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #1076]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1080]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1084]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1088]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1092]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #1096]
	movw r12, #65535
	movt r12, #65280
	str r12, [r8, #1100]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #1104]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1108]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1112]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1116]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1120]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1124]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #1128]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1132]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #1136]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1140]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1144]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1148]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1152]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1156]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #1160]
	movw r12, #0
	movt r12, #255
	str r12, [r8, #1164]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #1168]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1172]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1176]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1180]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1184]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1188]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #1192]
	movw r12, #255
	movt r12, #255
	str r12, [r8, #1196]
	movw r12, #255
	movt r12, #65280
	str r12, [r8, #1200]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #1204]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #1208]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1212]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1216]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1220]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #1224]
	movw r12, #65535
	movt r12, #65280
	str r12, [r8, #1228]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #1232]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #1236]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1240]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1244]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1248]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1252]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #1256]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1260]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #1264]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #1268]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #1272]
	movw r12, #65535
	movt r12, #0
	str r12, [r8, #1276]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1280]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1284]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #1288]
	movw r12, #0
	movt r12, #255
	str r12, [r8, #1292]
	movw r12, #65535
	movt r12, #255
	str r12, [r8, #1296]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #1300]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1304]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1308]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1312]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1316]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #1320]
	movw r12, #255
	movt r12, #255
	str r12, [r8, #1324]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1328]
	movw r12, #65535
	movt r12, #255
	str r12, [r8, #1332]
	movw r12, #0
	movt r12, #65280
	str r12, [r8, #1336]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1340]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1344]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1348]
	movw r12, #65280
	movt r12, #65535
	str r12, [r8, #1352]
	movw r12, #65535
	movt r12, #65280
	str r12, [r8, #1356]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #1360]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1364]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1368]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1372]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1376]
	movw r12, #65280
	movt r12, #255
	str r12, [r8, #1380]
	movw r12, #255
	movt r12, #0
	str r12, [r8, #1384]
	movw r12, #65280
	movt r12, #65280
	str r12, [r8, #1388]
	movw r12, #0
	movt r12, #65535
	str r12, [r8, #1392]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1396]
	movw r12, #65535
	movt r12, #65535
	str r12, [r8, #1400]
	movw r12, #0
	movt r12, #0
	str r12, [r8, #1404]
	ldr r10, [r0, #0]
	movw r12, #45475
	movt r12, #50874
	eor r10, r10, r12
	str r10, [r8, #256]
	str r10, [r8, #272]
	str r10, [r8, #288]
	str r10, [r8, #304]
	str r10, [r8, #320]
	str r10, [r8, #336]
	str r10, [r8, #352]
	str r10, [r8, #368]
	ldr r10, [r0, #4]
	movw r12, #43606
	movt r12, #20531
	eor r10, r10, r12
	str r10, [r8, #260]
	str r10, [r8, #276]
	str r10, [r8, #292]
	str r10, [r8, #308]
	str r10, [r8, #324]
	str r10, [r8, #340]
	str r10, [r8, #356]
	str r10, [r8, #372]
	ldr r10, [r0, #8]
	movw r12, #32103
	movt r12, #38801
	eor r10, r10, r12
	str r10, [r8, #264]
	str r10, [r8, #280]
	str r10, [r8, #296]
	str r10, [r8, #312]
	str r10, [r8, #328]
	str r10, [r8, #344]
	str r10, [r8, #360]
	str r10, [r8, #376]
	ldr r10, [r0, #12]
	movw r12, #28850
	movt r12, #56354
	eor r10, r10, r12
	str r10, [r8, #268]
	str r10, [r8, #284]
	str r10, [r8, #300]
	str r10, [r8, #316]
	str r10, [r8, #332]
	str r10, [r8, #348]
	str r10, [r8, #364]
	str r10, [r8, #380]
	ldr r0, [r8, #256]
	ldr r1, [r8, #272]
	ldr r2, [r8, #288]
	ldr r3, [r8, #304]
	ldr r4, [r8, #320]
	ldr r5, [r8, #336]
	ldr r6, [r8, #352]
	ldr r7, [r8, #368]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #128]
	str r1, [r8, #132]
	str r2, [r8, #136]
	str r3, [r8, #140]
	str r4, [r8, #144]
	str r5, [r8, #148]
	str r6, [r8, #152]
	str r7, [r8, #156]
	ldr r0, [r8, #260]
	ldr r1, [r8, #276]
	ldr r2, [r8, #292]
	ldr r3, [r8, #308]
	ldr r4, [r8, #324]
	ldr r5, [r8, #340]
	ldr r6, [r8, #356]
	ldr r7, [r8, #372]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #160]
	str r1, [r8, #164]
	str r2, [r8, #168]
	str r3, [r8, #172]
	str r4, [r8, #176]
	str r5, [r8, #180]
	str r6, [r8, #184]
	str r7, [r8, #188]
	ldr r0, [r8, #264]
	ldr r1, [r8, #280]
	ldr r2, [r8, #296]
	ldr r3, [r8, #312]
	ldr r4, [r8, #328]
	ldr r5, [r8, #344]
	ldr r6, [r8, #360]
	ldr r7, [r8, #376]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #192]
	str r1, [r8, #196]
	str r2, [r8, #200]
	str r3, [r8, #204]
	str r4, [r8, #208]
	str r5, [r8, #212]
	str r6, [r8, #216]
	str r7, [r8, #220]
	ldr r0, [r8, #268]
	ldr r1, [r8, #284]
	ldr r2, [r8, #300]
	ldr r3, [r8, #316]
	ldr r4, [r8, #332]
	ldr r5, [r8, #348]
	ldr r6, [r8, #364]
	ldr r7, [r8, #380]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #224]
	str r1, [r8, #228]
	str r2, [r8, #232]
	str r3, [r8, #236]
	str r4, [r8, #240]
	str r5, [r8, #244]
	str r6, [r8, #248]
	str r7, [r8, #252]
	add r9, r8, #384
20:
	ldr r0, [r8, #160]
	ldr r10, [r8, #192]
	eor r0, r0, r10
	ldr r10, [r8, #224]
	eor r0, r0, r10
	ldr r10, [r9, #0]
	eor r0, r0, r10
	ldr r1, [r8, #164]
	ldr r10, [r8, #196]
	eor r1, r1, r10
	ldr r10, [r8, #228]
	eor r1, r1, r10
	ldr r10, [r9, #4]
	eor r1, r1, r10
	ldr r2, [r8, #168]
	ldr r10, [r8, #200]
	eor r2, r2, r10
	ldr r10, [r8, #232]
	eor r2, r2, r10
	ldr r10, [r9, #8]
	eor r2, r2, r10
	ldr r3, [r8, #172]
	ldr r10, [r8, #204]
	eor r3, r3, r10
	ldr r10, [r8, #236]
	eor r3, r3, r10
	ldr r10, [r9, #12]
	eor r3, r3, r10
	ldr r4, [r8, #176]
	ldr r10, [r8, #208]
	eor r4, r4, r10
	ldr r10, [r8, #240]
	eor r4, r4, r10
	ldr r10, [r9, #16]
	eor r4, r4, r10
	ldr r5, [r8, #180]
	ldr r10, [r8, #212]
	eor r5, r5, r10
	ldr r10, [r8, #244]
	eor r5, r5, r10
	ldr r10, [r9, #20]
	eor r5, r5, r10
	ldr r6, [r8, #184]
	ldr r10, [r8, #216]
	eor r6, r6, r10
	ldr r10, [r8, #248]
	eor r6, r6, r10
	ldr r10, [r9, #24]
	eor r6, r6, r10
	ldr r7, [r8, #188]
	ldr r10, [r8, #220]
	eor r7, r7, r10
	ldr r10, [r8, #252]
	eor r7, r7, r10
	ldr r10, [r9, #28]
	eor r7, r7, r10
	str r0, [r8, #0]
	eor r0, r3, r0
	eor r12, r4, r2
	eor r10, r7, r3
	eor lr, r7, r2
	str lr, [r8, #4]
	eor lr, r5, r12
	eor r2, r6, r2
	str r2, [r8, #8]
	eor r2, r5, r10
	str r2, [r8, #12]
	eor r2, r0, lr
	str r2, [r8, #16]
	eor r3, r3, lr
	str r3, [r8, #20]
	eor r4, r7, r4
	eor r2, r1, r10
	str r2, [r8, #24]
	eor r10, r7, r12
	str r10, [r8, #28]
	eor lr, r0, r10
	eor lr, r6, lr
	str lr, [r8, #32]
	eor r0, r1, r0
	and r2, lr, r2
	eor lr, r5, r0
	eor r5, r5, r10
	eor r10, r6, r5
	str r10, [r8, #36]
	eor r6, r6, r4
	eor r7, r7, r0
	str r7, [r8, #40]
	eor r4, r0, r4
	str r4, [r8, #44]
	bic r7, r10, r7
	eor r10, r1, r10
	str r10, [r8, #48]
	bic r3, lr, r3
	eor r0, r12, r0
	str r0, [r8, #52]
	eor r5, r1, r5
	str r5, [r8, #56]
	bic r5, r10, r5
	bic r0, r4, r0
	eor r7, r7, r0
	eor r4, r2, r5
	eor r3, r3, r5
	eor r3, r3, r7
	ldr r5, [r8, #16]
	and r5, r1, r5
	ldr r2, [r8, #8]
	ldr r10, [r8, #12]
	bic r10, r2, r10
	eor r10, r10, r5
	eor r7, r10, r7
	eor r12, r12, lr
	eor r7, r7, r12
	eor r10, lr, r2
	str r10, [r8, #60]
	ldr r12, [r8, #28]
	and r10, r10, r12
	eor r0, r10, r0
	eor r4, r4, r0
	ldr r10, [r8, #0]
	eor r12, r10, r12
	eor r10, r10, r6
	eor r2, r1, r2
	eor r6, lr, r6
	eor r4, r4, r6
	ldr r6, [r8, #4]
	eor r6, r3, r6
	bic r3, r2, r12
	eor r3, r3, r5
	eor r0, r3, r0
	eor r3, r1, r10
	eor r0, r0, r3
	eor r3, r6, r4
	eor r5, r7, r0
	bic r6, r7, r6
	eor r10, r4, r6
	eor r6, r0, r6
	bic r5, r10, r5
	orr r10, r3, r6
	eor r4, r10, r4
	eor r5, r5, r0
	str r5, [r8, #64]
	eor r10, r6, r5
	bic r0, r10, r0
	eor r7, r7, r5
	eor r7, r0, r7
	bic r2, r2, r4
	eor r10, r4, r5
	bic lr, lr, r7
	orr r12, r4, r12
	eor r0, r6, r0
	eor r6, r5, r7
	orr r0, r4, r0
	eor r0, r3, r0
	eor r4, r4, r0
	ldr r3, [r8, #16]
	bic r3, r3, r4
	str r3, [r8, #68]
	bic r4, r1, r4
	ldr r1, [r8, #20]
	orr r1, r7, r1
	ldr r3, [r8, #56]
	bic r3, r6, r3
	eor r5, r3, r12
	ldr r12, [r8, #48]
	and r6, r6, r12
	ldr r12, [r8, #44]
	and r12, r10, r12
	eor r4, r4, r12
	eor r6, r6, r12
	eor r7, r0, r7
	ldr r12, [r8, #60]
	bic r12, r12, r7
	eor r3, r3, r1
	str r3, [r8, #72]
	ldr r3, [r8, #28]
	bic r3, r3, r7
	eor r12, r12, r6
	str r12, [r8, #76]
	eor r1, r1, r3
	ldr r3, [r8, #52]
	bic r3, r10, r3
	eor r7, r10, r7
	eor r3, r3, lr
	ldr r12, [r8, #8]
	and r10, r0, r12
	eor r12, r10, r3
	eor r2, r2, r12
	ldr r12, [r8, #36]
	bic r12, r12, r7
	eor r10, r10, r12
	eor r12, r12, r1
	eor r6, r6, r12
	ldr r12, [r8, #12]
	bic r12, r0, r12
	ldr r0, [r8, #40]
	orr r0, r7, r0
	ldr r7, [r8, #68]
	eor r7, r7, r5
	eor r5, r12, r5
	eor r7, r6, r7
	eor r7, lr, r7
	eor r3, r3, r5
	eor lr, r0, r2
	eor r0, r0, r7
	eor r7, r10, r4
	eor r4, r6, r3
	ldr r6, [r8, #64]
	ldr r3, [r8, #32]
	bic r3, r3, r6
	eor r5, r3, r5
	ldr r10, [r8, #24]
	bic r6, r10, r6
	eor r6, r6, lr
	eor r6, r5, r6
	eor r1, r1, r5
	ldr r5, [r8, #76]
	eor r10, lr, r5
	eor r1, r2, r1
	eor r3, r3, r5
	ldr r5, [r8, #68]
	eor r2, r5, r10
	ldr r5, [r8, #72]
	eor r5, r10, r5
	eor r2, r12, r2
	mvn r1, r1
	mvn r2, r2
	mvn r4, r4
	mvn r6, r6
	mvn r7, r7
	eor r10, r0, r3, ror #16
	eor r10, r10, r1, ror #24
	ldr r12, [r8, #128]
	eor r10, r10, r12
	str r10, [r8, #128]
	eor r10, r1, r4, ror #16
	eor r10, r10, r2, ror #24
	ldr r12, [r8, #132]
	eor r10, r10, r12
	str r10, [r8, #132]
	eor r10, r2, r5, ror #16
	eor r10, r10, r3, ror #24
	ldr r12, [r8, #136]
	eor r10, r10, r12
	str r10, [r8, #136]
	eor r10, r3, r6, ror #16
	eor r10, r10, r4, ror #24
	ldr r12, [r8, #140]
	eor r10, r10, r12
	str r10, [r8, #140]
	eor r10, r4, r7, ror #16
	eor r10, r10, r5, ror #24
	ldr r12, [r8, #144]
	eor r10, r10, r12
	str r10, [r8, #144]
	eor r10, r5, r0, ror #8
	eor r10, r10, r6, ror #24
	ldr r12, [r8, #148]
	eor r10, r10, r12
	str r10, [r8, #148]
	eor r10, r6, r1, ror #8
	eor r10, r10, r7, ror #24
	ldr r12, [r8, #152]
	eor r10, r10, r12
	str r10, [r8, #152]
	eor r10, r7, r2, ror #8
	eor r10, r10, r0, ror #16
	ldr r12, [r8, #156]
	eor r10, r10, r12
	str r10, [r8, #156]
	ldr r0, [r8, #192]
	ldr r10, [r8, #224]
	eor r0, r0, r10
	ldr r10, [r8, #128]
	eor r0, r0, r10
	ldr r10, [r9, #32]
	eor r0, r0, r10
	ldr r1, [r8, #196]
	ldr r10, [r8, #228]
	eor r1, r1, r10
	ldr r10, [r8, #132]
	eor r1, r1, r10
	ldr r10, [r9, #36]
	eor r1, r1, r10
	ldr r2, [r8, #200]
	ldr r10, [r8, #232]
	eor r2, r2, r10
	ldr r10, [r8, #136]
	eor r2, r2, r10
	ldr r10, [r9, #40]
	eor r2, r2, r10
	ldr r3, [r8, #204]
	ldr r10, [r8, #236]
	eor r3, r3, r10
	ldr r10, [r8, #140]
	eor r3, r3, r10
	ldr r10, [r9, #44]
	eor r3, r3, r10
	ldr r4, [r8, #208]
	ldr r10, [r8, #240]
	eor r4, r4, r10
	ldr r10, [r8, #144]
	eor r4, r4, r10
	ldr r10, [r9, #48]
	eor r4, r4, r10
	ldr r5, [r8, #212]
	ldr r10, [r8, #244]
	eor r5, r5, r10
	ldr r10, [r8, #148]
	eor r5, r5, r10
	ldr r10, [r9, #52]
	eor r5, r5, r10
	ldr r6, [r8, #216]
	ldr r10, [r8, #248]
	eor r6, r6, r10
	ldr r10, [r8, #152]
	eor r6, r6, r10
	ldr r10, [r9, #56]
	eor r6, r6, r10
	ldr r7, [r8, #220]
	ldr r10, [r8, #252]
	eor r7, r7, r10
	ldr r10, [r8, #156]
	eor r7, r7, r10
	ldr r10, [r9, #60]
	eor r7, r7, r10
	str r0, [r8, #0]
	eor r0, r3, r0
	eor r12, r4, r2
	eor r10, r7, r3
	eor lr, r7, r2
	str lr, [r8, #4]
	eor lr, r5, r12
	eor r2, r6, r2
	str r2, [r8, #8]
	eor r2, r5, r10
	str r2, [r8, #12]
	eor r2, r0, lr
	str r2, [r8, #16]
	eor r3, r3, lr
	str r3, [r8, #20]
	eor r4, r7, r4
	eor r2, r1, r10
	str r2, [r8, #24]
	eor r10, r7, r12
	str r10, [r8, #28]
	eor lr, r0, r10
	eor lr, r6, lr
	str lr, [r8, #32]
	eor r0, r1, r0
	and r2, lr, r2
	eor lr, r5, r0
	eor r5, r5, r10
	eor r10, r6, r5
	str r10, [r8, #36]
	eor r6, r6, r4
	eor r7, r7, r0
	str r7, [r8, #40]
	eor r4, r0, r4
	str r4, [r8, #44]
	bic r7, r10, r7
	eor r10, r1, r10
	str r10, [r8, #48]
	bic r3, lr, r3
	eor r0, r12, r0
	str r0, [r8, #52]
	eor r5, r1, r5
	str r5, [r8, #56]
	bic r5, r10, r5
	bic r0, r4, r0
	eor r7, r7, r0
	eor r4, r2, r5
	eor r3, r3, r5
	eor r3, r3, r7
	ldr r5, [r8, #16]
	and r5, r1, r5
	ldr r2, [r8, #8]
	ldr r10, [r8, #12]
	bic r10, r2, r10
	eor r10, r10, r5
	eor r7, r10, r7
	eor r12, r12, lr
	eor r7, r7, r12
	eor r10, lr, r2
	str r10, [r8, #60]
	ldr r12, [r8, #28]
	and r10, r10, r12
	eor r0, r10, r0
	eor r4, r4, r0
	ldr r10, [r8, #0]
	eor r12, r10, r12
	eor r10, r10, r6
	eor r2, r1, r2
	eor r6, lr, r6
	eor r4, r4, r6
	ldr r6, [r8, #4]
	eor r6, r3, r6
	bic r3, r2, r12
	eor r3, r3, r5
	eor r0, r3, r0
	eor r3, r1, r10
	eor r0, r0, r3
	eor r3, r6, r4
	eor r5, r7, r0
	bic r6, r7, r6
	eor r10, r4, r6
	eor r6, r0, r6
	bic r5, r10, r5
	orr r10, r3, r6
	eor r4, r10, r4
	eor r5, r5, r0
	str r5, [r8, #64]
	eor r10, r6, r5
	bic r0, r10, r0
	eor r7, r7, r5
	eor r7, r0, r7
	bic r2, r2, r4
	eor r10, r4, r5
	bic lr, lr, r7
	orr r12, r4, r12
	eor r0, r6, r0
	eor r6, r5, r7
	orr r0, r4, r0
	eor r0, r3, r0
	eor r4, r4, r0
	ldr r3, [r8, #16]
	bic r3, r3, r4
	str r3, [r8, #68]
	bic r4, r1, r4
	ldr r1, [r8, #20]
	orr r1, r7, r1
	ldr r3, [r8, #56]
	bic r3, r6, r3
	eor r5, r3, r12
	ldr r12, [r8, #48]
	and r6, r6, r12
	ldr r12, [r8, #44]
	and r12, r10, r12
	eor r4, r4, r12
	eor r6, r6, r12
	eor r7, r0, r7
	ldr r12, [r8, #60]
	bic r12, r12, r7
	eor r3, r3, r1
	str r3, [r8, #72]
	ldr r3, [r8, #28]
	bic r3, r3, r7
	eor r12, r12, r6
	str r12, [r8, #76]
	eor r1, r1, r3
	ldr r3, [r8, #52]
	bic r3, r10, r3
	eor r7, r10, r7
	eor r3, r3, lr
	ldr r12, [r8, #8]
	and r10, r0, r12
	eor r12, r10, r3
	eor r2, r2, r12
	ldr r12, [r8, #36]
	bic r12, r12, r7
	eor r10, r10, r12
	eor r12, r12, r1
	eor r6, r6, r12
	ldr r12, [r8, #12]
	bic r12, r0, r12
	ldr r0, [r8, #40]
	orr r0, r7, r0
	ldr r7, [r8, #68]
	eor r7, r7, r5
	eor r5, r12, r5
	eor r7, r6, r7
	eor r7, lr, r7
	eor r3, r3, r5
	eor lr, r0, r2
	eor r0, r0, r7
	eor r7, r10, r4
	eor r4, r6, r3
	ldr r6, [r8, #64]
	ldr r3, [r8, #32]
	bic r3, r3, r6
	eor r5, r3, r5
	ldr r10, [r8, #24]
	bic r6, r10, r6
	eor r6, r6, lr
	eor r6, r5, r6
	eor r1, r1, r5
	ldr r5, [r8, #76]
	eor r10, lr, r5
	eor r1, r2, r1
	eor r3, r3, r5
	ldr r5, [r8, #68]
	eor r2, r5, r10
	ldr r5, [r8, #72]
	eor r5, r10, r5
	eor r2, r12, r2
	mvn r1, r1
	mvn r2, r2
	mvn r4, r4
	mvn r6, r6
	mvn r7, r7
	eor r10, r0, r3, ror #16
	eor r10, r10, r1, ror #24
	ldr r12, [r8, #160]
	eor r10, r10, r12
	str r10, [r8, #160]
	eor r10, r1, r4, ror #16
	eor r10, r10, r2, ror #24
	ldr r12, [r8, #164]
	eor r10, r10, r12
	str r10, [r8, #164]
	eor r10, r2, r5, ror #16
	eor r10, r10, r3, ror #24
	ldr r12, [r8, #168]
	eor r10, r10, r12
	str r10, [r8, #168]
	eor r10, r3, r6, ror #16
	eor r10, r10, r4, ror #24
	ldr r12, [r8, #172]
	eor r10, r10, r12
	str r10, [r8, #172]
	eor r10, r4, r7, ror #16
	eor r10, r10, r5, ror #24
	ldr r12, [r8, #176]
	eor r10, r10, r12
	str r10, [r8, #176]
	eor r10, r5, r0, ror #8
	eor r10, r10, r6, ror #24
	ldr r12, [r8, #180]
	eor r10, r10, r12
	str r10, [r8, #180]
	eor r10, r6, r1, ror #8
	eor r10, r10, r7, ror #24
	ldr r12, [r8, #184]
	eor r10, r10, r12
	str r10, [r8, #184]
	eor r10, r7, r2, ror #8
	eor r10, r10, r0, ror #16
	ldr r12, [r8, #188]
	eor r10, r10, r12
	str r10, [r8, #188]
	ldr r0, [r8, #224]
	ldr r10, [r8, #128]
	eor r0, r0, r10
	ldr r10, [r8, #160]
	eor r0, r0, r10
	ldr r10, [r9, #64]
	eor r0, r0, r10
	ldr r1, [r8, #228]
	ldr r10, [r8, #132]
	eor r1, r1, r10
	ldr r10, [r8, #164]
	eor r1, r1, r10
	ldr r10, [r9, #68]
	eor r1, r1, r10
	ldr r2, [r8, #232]
	ldr r10, [r8, #136]
	eor r2, r2, r10
	ldr r10, [r8, #168]
	eor r2, r2, r10
	ldr r10, [r9, #72]
	eor r2, r2, r10
	ldr r3, [r8, #236]
	ldr r10, [r8, #140]
	eor r3, r3, r10
	ldr r10, [r8, #172]
	eor r3, r3, r10
	ldr r10, [r9, #76]
	eor r3, r3, r10
	ldr r4, [r8, #240]
	ldr r10, [r8, #144]
	eor r4, r4, r10
	ldr r10, [r8, #176]
	eor r4, r4, r10
	ldr r10, [r9, #80]
	eor r4, r4, r10
	ldr r5, [r8, #244]
	ldr r10, [r8, #148]
	eor r5, r5, r10
	ldr r10, [r8, #180]
	eor r5, r5, r10
	ldr r10, [r9, #84]
	eor r5, r5, r10
	ldr r6, [r8, #248]
	ldr r10, [r8, #152]
	eor r6, r6, r10
	ldr r10, [r8, #184]
	eor r6, r6, r10
	ldr r10, [r9, #88]
	eor r6, r6, r10
	ldr r7, [r8, #252]
	ldr r10, [r8, #156]
	eor r7, r7, r10
	ldr r10, [r8, #188]
	eor r7, r7, r10
	ldr r10, [r9, #92]
	eor r7, r7, r10
	str r0, [r8, #0]
	eor r0, r3, r0
	eor r12, r4, r2
	eor r10, r7, r3
	eor lr, r7, r2
	str lr, [r8, #4]
	eor lr, r5, r12
	eor r2, r6, r2
	str r2, [r8, #8]
	eor r2, r5, r10
	str r2, [r8, #12]
	eor r2, r0, lr
	str r2, [r8, #16]
	eor r3, r3, lr
	str r3, [r8, #20]
	eor r4, r7, r4
	eor r2, r1, r10
	str r2, [r8, #24]
	eor r10, r7, r12
	str r10, [r8, #28]
	eor lr, r0, r10
	eor lr, r6, lr
	str lr, [r8, #32]
	eor r0, r1, r0
	and r2, lr, r2
	eor lr, r5, r0
	eor r5, r5, r10
	eor r10, r6, r5
	str r10, [r8, #36]
	eor r6, r6, r4
	eor r7, r7, r0
	str r7, [r8, #40]
	eor r4, r0, r4
	str r4, [r8, #44]
	bic r7, r10, r7
	eor r10, r1, r10
	str r10, [r8, #48]
	bic r3, lr, r3
	eor r0, r12, r0
	str r0, [r8, #52]
	eor r5, r1, r5
	str r5, [r8, #56]
	bic r5, r10, r5
	bic r0, r4, r0
	eor r7, r7, r0
	eor r4, r2, r5
	eor r3, r3, r5
	eor r3, r3, r7
	ldr r5, [r8, #16]
	and r5, r1, r5
	ldr r2, [r8, #8]
	ldr r10, [r8, #12]
	bic r10, r2, r10
	eor r10, r10, r5
	eor r7, r10, r7
	eor r12, r12, lr
	eor r7, r7, r12
	eor r10, lr, r2
	str r10, [r8, #60]
	ldr r12, [r8, #28]
	and r10, r10, r12
	eor r0, r10, r0
	eor r4, r4, r0
	ldr r10, [r8, #0]
	eor r12, r10, r12
	eor r10, r10, r6
	eor r2, r1, r2
	eor r6, lr, r6
	eor r4, r4, r6
	ldr r6, [r8, #4]
	eor r6, r3, r6
	bic r3, r2, r12
	eor r3, r3, r5
	eor r0, r3, r0
	eor r3, r1, r10
	eor r0, r0, r3
	eor r3, r6, r4
	eor r5, r7, r0
	bic r6, r7, r6
	eor r10, r4, r6
	eor r6, r0, r6
	bic r5, r10, r5
	orr r10, r3, r6
	eor r4, r10, r4
	eor r5, r5, r0
	str r5, [r8, #64]
	eor r10, r6, r5
	bic r0, r10, r0
	eor r7, r7, r5
	eor r7, r0, r7
	bic r2, r2, r4
	eor r10, r4, r5
	bic lr, lr, r7
	orr r12, r4, r12
	eor r0, r6, r0
	eor r6, r5, r7
	orr r0, r4, r0
	eor r0, r3, r0
	eor r4, r4, r0
	ldr r3, [r8, #16]
	bic r3, r3, r4
	str r3, [r8, #68]
	bic r4, r1, r4
	ldr r1, [r8, #20]
	orr r1, r7, r1
	ldr r3, [r8, #56]
	bic r3, r6, r3
	eor r5, r3, r12
	ldr r12, [r8, #48]
	and r6, r6, r12
	ldr r12, [r8, #44]
	and r12, r10, r12
	eor r4, r4, r12
	eor r6, r6, r12
	eor r7, r0, r7
	ldr r12, [r8, #60]
	bic r12, r12, r7
	eor r3, r3, r1
	str r3, [r8, #72]
	ldr r3, [r8, #28]
	bic r3, r3, r7
	eor r12, r12, r6
	str r12, [r8, #76]
	eor r1, r1, r3
	ldr r3, [r8, #52]
	bic r3, r10, r3
	eor r7, r10, r7
	eor r3, r3, lr
	ldr r12, [r8, #8]
	and r10, r0, r12
	eor r12, r10, r3
	eor r2, r2, r12
	ldr r12, [r8, #36]
	bic r12, r12, r7
	eor r10, r10, r12
	eor r12, r12, r1
	eor r6, r6, r12
	ldr r12, [r8, #12]
	bic r12, r0, r12
	ldr r0, [r8, #40]
	orr r0, r7, r0
	ldr r7, [r8, #68]
	eor r7, r7, r5
	eor r5, r12, r5
	eor r7, r6, r7
	eor r7, lr, r7
	eor r3, r3, r5
	eor lr, r0, r2
	eor r0, r0, r7
	eor r7, r10, r4
	eor r4, r6, r3
	ldr r6, [r8, #64]
	ldr r3, [r8, #32]
	bic r3, r3, r6
	eor r5, r3, r5
	ldr r10, [r8, #24]
	bic r6, r10, r6
	eor r6, r6, lr
	eor r6, r5, r6
	eor r1, r1, r5
	ldr r5, [r8, #76]
	eor r10, lr, r5
	eor r1, r2, r1
	eor r3, r3, r5
	ldr r5, [r8, #68]
	eor r2, r5, r10
	ldr r5, [r8, #72]
	eor r5, r10, r5
	eor r2, r12, r2
	mvn r1, r1
	mvn r2, r2
	mvn r4, r4
	mvn r6, r6
	mvn r7, r7
	eor r10, r0, r3, ror #16
	eor r10, r10, r1, ror #24
	ldr r12, [r8, #192]
	eor r10, r10, r12
	str r10, [r8, #192]
	eor r10, r1, r4, ror #16
	eor r10, r10, r2, ror #24
	ldr r12, [r8, #196]
	eor r10, r10, r12
	str r10, [r8, #196]
	eor r10, r2, r5, ror #16
	eor r10, r10, r3, ror #24
	ldr r12, [r8, #200]
	eor r10, r10, r12
	str r10, [r8, #200]
	eor r10, r3, r6, ror #16
	eor r10, r10, r4, ror #24
	ldr r12, [r8, #204]
	eor r10, r10, r12
	str r10, [r8, #204]
	eor r10, r4, r7, ror #16
	eor r10, r10, r5, ror #24
	ldr r12, [r8, #208]
	eor r10, r10, r12
	str r10, [r8, #208]
	eor r10, r5, r0, ror #8
	eor r10, r10, r6, ror #24
	ldr r12, [r8, #212]
	eor r10, r10, r12
	str r10, [r8, #212]
	eor r10, r6, r1, ror #8
	eor r10, r10, r7, ror #24
	ldr r12, [r8, #216]
	eor r10, r10, r12
	str r10, [r8, #216]
	eor r10, r7, r2, ror #8
	eor r10, r10, r0, ror #16
	ldr r12, [r8, #220]
	eor r10, r10, r12
	str r10, [r8, #220]
	ldr r0, [r8, #128]
	ldr r10, [r8, #160]
	eor r0, r0, r10
	ldr r10, [r8, #192]
	eor r0, r0, r10
	ldr r10, [r9, #96]
	eor r0, r0, r10
	ldr r1, [r8, #132]
	ldr r10, [r8, #164]
	eor r1, r1, r10
	ldr r10, [r8, #196]
	eor r1, r1, r10
	ldr r10, [r9, #100]
	eor r1, r1, r10
	ldr r2, [r8, #136]
	ldr r10, [r8, #168]
	eor r2, r2, r10
	ldr r10, [r8, #200]
	eor r2, r2, r10
	ldr r10, [r9, #104]
	eor r2, r2, r10
	ldr r3, [r8, #140]
	ldr r10, [r8, #172]
	eor r3, r3, r10
	ldr r10, [r8, #204]
	eor r3, r3, r10
	ldr r10, [r9, #108]
	eor r3, r3, r10
	ldr r4, [r8, #144]
	ldr r10, [r8, #176]
	eor r4, r4, r10
	ldr r10, [r8, #208]
	eor r4, r4, r10
	ldr r10, [r9, #112]
	eor r4, r4, r10
	ldr r5, [r8, #148]
	ldr r10, [r8, #180]
	eor r5, r5, r10
	ldr r10, [r8, #212]
	eor r5, r5, r10
	ldr r10, [r9, #116]
	eor r5, r5, r10
	ldr r6, [r8, #152]
	ldr r10, [r8, #184]
	eor r6, r6, r10
	ldr r10, [r8, #216]
	eor r6, r6, r10
	ldr r10, [r9, #120]
	eor r6, r6, r10
	ldr r7, [r8, #156]
	ldr r10, [r8, #188]
	eor r7, r7, r10
	ldr r10, [r8, #220]
	eor r7, r7, r10
	ldr r10, [r9, #124]
	eor r7, r7, r10
	str r0, [r8, #0]
	eor r0, r3, r0
	eor r12, r4, r2
	eor r10, r7, r3
	eor lr, r7, r2
	str lr, [r8, #4]
	eor lr, r5, r12
	eor r2, r6, r2
	str r2, [r8, #8]
	eor r2, r5, r10
	str r2, [r8, #12]
	eor r2, r0, lr
	str r2, [r8, #16]
	eor r3, r3, lr
	str r3, [r8, #20]
	eor r4, r7, r4
	eor r2, r1, r10
	str r2, [r8, #24]
	eor r10, r7, r12
	str r10, [r8, #28]
	eor lr, r0, r10
	eor lr, r6, lr
	str lr, [r8, #32]
	eor r0, r1, r0
	and r2, lr, r2
	eor lr, r5, r0
	eor r5, r5, r10
	eor r10, r6, r5
	str r10, [r8, #36]
	eor r6, r6, r4
	eor r7, r7, r0
	str r7, [r8, #40]
	eor r4, r0, r4
	str r4, [r8, #44]
	bic r7, r10, r7
	eor r10, r1, r10
	str r10, [r8, #48]
	bic r3, lr, r3
	eor r0, r12, r0
	str r0, [r8, #52]
	eor r5, r1, r5
	str r5, [r8, #56]
	bic r5, r10, r5
	bic r0, r4, r0
	eor r7, r7, r0
	eor r4, r2, r5
	eor r3, r3, r5
	eor r3, r3, r7
	ldr r5, [r8, #16]
	and r5, r1, r5
	ldr r2, [r8, #8]
	ldr r10, [r8, #12]
	bic r10, r2, r10
	eor r10, r10, r5
	eor r7, r10, r7
	eor r12, r12, lr
	eor r7, r7, r12
	eor r10, lr, r2
	str r10, [r8, #60]
	ldr r12, [r8, #28]
	and r10, r10, r12
	eor r0, r10, r0
	eor r4, r4, r0
	ldr r10, [r8, #0]
	eor r12, r10, r12
	eor r10, r10, r6
	eor r2, r1, r2
	eor r6, lr, r6
	eor r4, r4, r6
	ldr r6, [r8, #4]
	eor r6, r3, r6
	bic r3, r2, r12
	eor r3, r3, r5
	eor r0, r3, r0
	eor r3, r1, r10
	eor r0, r0, r3
	eor r3, r6, r4
	eor r5, r7, r0
	bic r6, r7, r6
	eor r10, r4, r6
	eor r6, r0, r6
	bic r5, r10, r5
	orr r10, r3, r6
	eor r4, r10, r4
	eor r5, r5, r0
	str r5, [r8, #64]
	eor r10, r6, r5
	bic r0, r10, r0
	eor r7, r7, r5
	eor r7, r0, r7
	bic r2, r2, r4
	eor r10, r4, r5
	bic lr, lr, r7
	orr r12, r4, r12
	eor r0, r6, r0
	eor r6, r5, r7
	orr r0, r4, r0
	eor r0, r3, r0
	eor r4, r4, r0
	ldr r3, [r8, #16]
	bic r3, r3, r4
	str r3, [r8, #68]
	bic r4, r1, r4
	ldr r1, [r8, #20]
	orr r1, r7, r1
	ldr r3, [r8, #56]
	bic r3, r6, r3
	eor r5, r3, r12
	ldr r12, [r8, #48]
	and r6, r6, r12
	ldr r12, [r8, #44]
	and r12, r10, r12
	eor r4, r4, r12
	eor r6, r6, r12
	eor r7, r0, r7
	ldr r12, [r8, #60]
	bic r12, r12, r7
	eor r3, r3, r1
	str r3, [r8, #72]
	ldr r3, [r8, #28]
	bic r3, r3, r7
	eor r12, r12, r6
	str r12, [r8, #76]
	eor r1, r1, r3
	ldr r3, [r8, #52]
	bic r3, r10, r3
	eor r7, r10, r7
	eor r3, r3, lr
	ldr r12, [r8, #8]
	and r10, r0, r12
	eor r12, r10, r3
	eor r2, r2, r12
	ldr r12, [r8, #36]
	bic r12, r12, r7
	eor r10, r10, r12
	eor r12, r12, r1
	eor r6, r6, r12
	ldr r12, [r8, #12]
	bic r12, r0, r12
	ldr r0, [r8, #40]
	orr r0, r7, r0
	ldr r7, [r8, #68]
	eor r7, r7, r5
	eor r5, r12, r5
	eor r7, r6, r7
	eor r7, lr, r7
	eor r3, r3, r5
	eor lr, r0, r2
	eor r0, r0, r7
	eor r7, r10, r4
	eor r4, r6, r3
	ldr r6, [r8, #64]
	ldr r3, [r8, #32]
	bic r3, r3, r6
	eor r5, r3, r5
	ldr r10, [r8, #24]
	bic r6, r10, r6
	eor r6, r6, lr
	eor r6, r5, r6
	eor r1, r1, r5
	ldr r5, [r8, #76]
	eor r10, lr, r5
	eor r1, r2, r1
	eor r3, r3, r5
	ldr r5, [r8, #68]
	eor r2, r5, r10
	ldr r5, [r8, #72]
	eor r5, r10, r5
	eor r2, r12, r2
	mvn r1, r1
	mvn r2, r2
	mvn r4, r4
	mvn r6, r6
	mvn r7, r7
	eor r10, r0, r3, ror #16
	eor r10, r10, r1, ror #24
	ldr r12, [r8, #224]
	eor r10, r10, r12
	str r10, [r8, #224]
	eor r10, r1, r4, ror #16
	eor r10, r10, r2, ror #24
	ldr r12, [r8, #228]
	eor r10, r10, r12
	str r10, [r8, #228]
	eor r10, r2, r5, ror #16
	eor r10, r10, r3, ror #24
	ldr r12, [r8, #232]
	eor r10, r10, r12
	str r10, [r8, #232]
	eor r10, r3, r6, ror #16
	eor r10, r10, r4, ror #24
	ldr r12, [r8, #236]
	eor r10, r10, r12
	str r10, [r8, #236]
	eor r10, r4, r7, ror #16
	eor r10, r10, r5, ror #24
	ldr r12, [r8, #240]
	eor r10, r10, r12
	str r10, [r8, #240]
	eor r10, r5, r0, ror #8
	eor r10, r10, r6, ror #24
	ldr r12, [r8, #244]
	eor r10, r10, r12
	str r10, [r8, #244]
	eor r10, r6, r1, ror #8
	eor r10, r10, r7, ror #24
	ldr r12, [r8, #248]
	eor r10, r10, r12
	str r10, [r8, #248]
	eor r10, r7, r2, ror #8
	eor r10, r10, r0, ror #16
	ldr r12, [r8, #252]
	eor r10, r10, r12
	str r10, [r8, #252]
	add r9, r9, #128
	ldr r0, [r8, #224]
	ldr r1, [r8, #228]
	ldr r2, [r8, #232]
	ldr r3, [r8, #236]
	ldr r4, [r8, #240]
	ldr r5, [r8, #244]
	ldr r6, [r8, #248]
	ldr r7, [r8, #252]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #256]
	str r1, [r8, #272]
	str r2, [r8, #288]
	str r3, [r8, #304]
	str r4, [r8, #320]
	str r5, [r8, #336]
	str r6, [r8, #352]
	str r7, [r8, #368]
	ldr r0, [r8, #192]
	ldr r1, [r8, #196]
	ldr r2, [r8, #200]
	ldr r3, [r8, #204]
	ldr r4, [r8, #208]
	ldr r5, [r8, #212]
	ldr r6, [r8, #216]
	ldr r7, [r8, #220]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #260]
	str r1, [r8, #276]
	str r2, [r8, #292]
	str r3, [r8, #308]
	str r4, [r8, #324]
	str r5, [r8, #340]
	str r6, [r8, #356]
	str r7, [r8, #372]
	ldr r0, [r8, #160]
	ldr r1, [r8, #164]
	ldr r2, [r8, #168]
	ldr r3, [r8, #172]
	ldr r4, [r8, #176]
	ldr r5, [r8, #180]
	ldr r6, [r8, #184]
	ldr r7, [r8, #188]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #264]
	str r1, [r8, #280]
	str r2, [r8, #296]
	str r3, [r8, #312]
	str r4, [r8, #328]
	str r5, [r8, #344]
	str r6, [r8, #360]
	str r7, [r8, #376]
	ldr r0, [r8, #128]
	ldr r1, [r8, #132]
	ldr r2, [r8, #136]
	ldr r3, [r8, #140]
	ldr r4, [r8, #144]
	ldr r5, [r8, #148]
	ldr r6, [r8, #152]
	ldr r7, [r8, #156]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #268]
	str r1, [r8, #284]
	str r2, [r8, #300]
	str r3, [r8, #316]
	str r4, [r8, #332]
	str r5, [r8, #348]
	str r6, [r8, #364]
	str r7, [r8, #380]
	ldr r12, [r8, #1448]
	ldr r10, [r8, #268]
	rev r10, r10
	str r10, [r12, #0]
	ldr r10, [r8, #264]
	rev r10, r10
	str r10, [r12, #4]
	ldr r10, [r8, #260]
	rev r10, r10
	str r10, [r12, #8]
	ldr r10, [r8, #256]
	rev r10, r10
	str r10, [r12, #12]
	add r12, r12, #16
	str r12, [r8, #1448]
	sub r10, r9, r8
	cmp r10, #1408
	bne 20b
	mov r12, r8
	ldr r4, [r12, #1408]
	ldr r5, [r12, #1412]
	ldr r6, [r12, #1416]
	ldr r7, [r12, #1420]
	ldr r8, [r12, #1424]
	ldr r9, [r12, #1428]
	ldr r10, [r12, #1432]
	ldr r11, [r12, #1436]
	ldr lr, [r12, #1440]
	add sp, sp, #1456
	bx lr
	.p2align 6
