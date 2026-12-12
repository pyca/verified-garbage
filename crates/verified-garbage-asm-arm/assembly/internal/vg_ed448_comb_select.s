// The functions of `src/internal/vg_ed448_comb_select.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_comb_select:
	mov r3, #0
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
	eor r2, r5, #0
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #1
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #0
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #1
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #49246
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #50956
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #43051
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #9766
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #37774
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #35584
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #32993
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #17211
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #25873
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #10934
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #6903
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #4782
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #42084
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #41939
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #58148
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #60013
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #5991
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #18191
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #25968
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #40468
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #14042
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #8895
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #5542
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #8733
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #3565
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #27629
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #28870
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #20249
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #64020
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #62000
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #31067
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #38920
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #51373
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #20183
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #4908
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #64957
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #14788
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #59004
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #65308
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #15059
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #49879
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #1440
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #39966
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #34680
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #38976
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #27811
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #29555
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #19434
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #51042
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #22217
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #8247
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #34934
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #48164
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #28342
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #18033
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #26943
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #2
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #25176
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #36071
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #39032
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #30115
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #38073
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #53364
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #12337
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #57314
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #8259
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #28005
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #60490
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #17409
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #33947
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #56090
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #48076
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #48360
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #7867
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #40696
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #28414
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #54385
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #37757
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #24268
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #3832
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #6453
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #15260
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #5159
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #37666
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #9741
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #61859
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #59259
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #32289
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #46877
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #21582
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #26778
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #6557
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #60752
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #6476
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #42388
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #43677
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #41134
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #3048
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #29094
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #15185
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #57965
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #14858
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #10264
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #57239
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #30376
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #18929
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #1652
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #58147
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #17270
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #7284
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #9556
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #8622
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #45771
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #3
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #3863
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #45239
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #19666
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #41082
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #56238
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #12473
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #2206
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #4629
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #38784
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #37758
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #61242
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #57100
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #48971
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #50456
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #62333
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #58120
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #39350
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #48651
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #23102
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #32708
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #62939
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #3232
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #53089
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #15782
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #40722
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #47276
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #57867
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #53033
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #54515
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #47117
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #48322
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #10127
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #57271
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #63638
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #23260
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #38211
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #43633
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #31930
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #37811
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #43664
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #8640
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #35006
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #17527
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #53089
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #14390
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #60799
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #29917
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #51534
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #34474
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #51647
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #28312
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #47721
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #14106
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #46075
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #10213
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #10768
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #4
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #46688
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #30094
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #26984
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #19447
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #13802
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #64043
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #30682
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #4123
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #3746
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #19844
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #1381
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #37699
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #4145
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #41463
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #14784
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #52486
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #56424
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #57336
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #24575
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #2997
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #645
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #47110
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #773
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #24651
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #27142
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #30337
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #26515
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #1081
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #29333
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #4962
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #31609
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #40931
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #34266
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #1847
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #24487
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #28704
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #24288
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #22302
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #5435
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #41513
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #58495
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #64743
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #50927
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #59718
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #679
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #50557
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #1101
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #13686
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #35515
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #27664
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #31980
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #8240
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #11901
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #24346
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #18070
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #59401
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #5
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #58437
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #3012
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #46212
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #8815
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #13096
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #51575
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #36918
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #41579
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #35597
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #48803
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #42323
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #47716
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #57271
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #10605
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #22934
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #14841
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #24542
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #31518
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #2233
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #29076
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #17617
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #14645
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #64083
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #36645
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #2944
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #36904
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #26189
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #6443
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #24187
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #10097
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #36296
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #34575
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #22347
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #35294
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #25670
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #52487
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #41534
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #26260
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #43266
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #59500
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #32677
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #54359
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #15572
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #28337
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #46737
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #34933
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #23574
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #27134
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #54123
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #17171
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #9275
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #27144
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #7977
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #60028
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #57034
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #9623
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #6
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #14474
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #32913
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #20731
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #53187
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #3153
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #49557
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #22543
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #6110
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #45833
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #24136
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #8677
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #37816
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #16696
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #16113
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #29228
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #9816
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #61459
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #46482
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #51139
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #31151
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #4290
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #7241
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #53399
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #1975
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #2610
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #53398
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #10171
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #19795
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #21635
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #34585
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #5667
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #45708
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #8045
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #52909
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #47073
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #53570
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #51834
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #8319
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #17816
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #48065
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #22159
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #11681
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #51806
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #211
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #56841
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #23685
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #10583
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #3207
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #45951
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #11479
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #19301
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #43914
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #24724
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #37738
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #30909
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #9490
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #7
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #48018
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #8789
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #33814
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #58350
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #1992
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #17406
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #31447
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #39189
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #36739
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #37216
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #38475
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #49634
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #24633
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #15360
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #65388
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #10092
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #48251
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #22091
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #52884
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #20060
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #41141
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #41217
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #13492
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #39906
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #38109
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #14026
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #40475
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #19260
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #34516
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #15165
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #62538
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #61831
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #43835
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #44678
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #5402
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #33102
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #56270
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #41689
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #53934
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #27564
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #55158
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #41298
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #32136
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #46565
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #925
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #9857
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #6423
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #18129
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #2025
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #63319
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #28836
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #23428
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #4640
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #21087
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #50896
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #40154
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #8
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #49344
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #13468
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #6279
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #22766
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #7056
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #59148
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #35784
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #37558
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #53445
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #11851
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #57545
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #45647
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #64862
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #29280
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #57302
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #15162
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #22918
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #18442
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #14413
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #62394
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #42806
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #15438
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #55517
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #23977
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #64572
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #39031
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #22954
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #35673
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #30547
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #57400
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #11148
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #51855
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #38785
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #22366
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #17891
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #59504
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #41248
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #33060
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #26522
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #25483
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #29711
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #18190
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #64625
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #30890
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #43925
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #47631
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #34949
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #44387
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #14233
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #61141
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #15226
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #31128
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #18636
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #49650
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #17750
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #8739
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #9
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #44824
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #64447
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #28821
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #54856
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #17629
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #46873
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #62983
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #25224
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #54132
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #14640
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #28427
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #61841
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #59726
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #34998
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #20703
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #36092
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #21066
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #35372
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #13606
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #3173
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #30108
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #1824
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #27263
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #27685
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #64311
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #26136
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #62858
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #18366
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #64448
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #39591
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #20708
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #62791
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #57928
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #24828
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #22008
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #17688
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #56308
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #53746
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #13071
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #30002
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #60895
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #51316
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #53581
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #13323
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #50758
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #1550
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #17846
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #18189
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #43159
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #55564
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #26133
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #21257
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #10965
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #24135
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #34099
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #18772
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #10
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #55056
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #476
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #62865
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #64018
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #29884
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #8631
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #27876
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #64910
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #9494
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #57901
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #35956
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #42326
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #58065
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #10042
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #37371
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #6366
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #37553
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #24245
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #17019
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #3501
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #10723
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #40889
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #55906
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #33465
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #46547
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #57262
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #11449
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #28136
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #33371
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #22660
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #46164
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #41973
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #2477
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #29037
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #55786
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #29009
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #23028
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #48620
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #26463
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #44414
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #8104
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #54764
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #59489
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #15544
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #28203
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #22297
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #2933
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #41790
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #10109
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #18220
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #63852
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #35274
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #20957
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #46268
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #32598
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #55397
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #11
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #29145
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #22174
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #20126
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #33045
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #41530
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #28917
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #15967
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #35057
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #8975
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #35036
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #17295
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #51445
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #58767
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #10149
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #37754
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #1598
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #13922
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #57730
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #2268
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #8595
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #45316
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #29143
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #1865
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #1724
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #60381
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #13261
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #5470
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #14467
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #22273
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #5398
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #50503
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #60743
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #42674
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #36239
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #43469
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #38296
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #5241
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #20474
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #25150
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #41359
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #40386
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #42659
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #39353
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #22562
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #13780
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #30841
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #23961
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #39646
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #58620
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #13993
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #58104
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #40034
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #59003
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #4027
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #37654
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #60288
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #12
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #35446
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #34650
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #15232
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #64124
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #22814
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #18781
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #45868
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #11037
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #16506
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #55801
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #54656
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #38808
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #10503
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #19146
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #36036
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #64984
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #55135
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #36129
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #64535
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #62588
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #18458
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #23999
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #58963
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #909
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #52599
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #36644
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #13044
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #2917
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #48481
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #17004
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #26804
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #22350
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #36122
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #35062
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #33971
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #27649
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #40428
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #25561
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #64579
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #57881
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #38538
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #2346
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #56816
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #62826
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #39250
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #18335
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #65413
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #27564
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #47145
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #3895
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #58026
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #25552
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #16561
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #60833
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #11130
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #47938
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #13
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #23257
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #32518
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #45524
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #43007
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #35532
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #54238
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #51289
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #38695
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #34940
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #21582
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #6520
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #17805
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #22343
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #36059
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #10596
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #15560
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #49521
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #64800
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #43252
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #17245
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #8895
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #38973
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #17268
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #50727
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #2029
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #29447
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #22002
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #64608
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #27388
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #9927
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #14431
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #50543
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #23821
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #63851
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #55900
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #38678
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #24778
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #8764
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #50310
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #18396
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #27658
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #8150
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #15978
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #65109
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #50507
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #38716
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #39489
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #61360
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #34143
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #24258
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #29104
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #8962
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #53099
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #43580
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #46182
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #15103
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #14
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #33919
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #7328
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #54680
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #23208
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #54466
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #57028
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #43660
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #57984
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #9318
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #46924
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #39357
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #7432
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #14532
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #11672
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #51845
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #43478
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #12600
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #52407
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #38984
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #43028
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #44834
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #64442
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #46461
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #61337
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #46628
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #36740
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #62474
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #57073
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #8050
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #50755
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #31932
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #29488
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #30703
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #47071
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #26848
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #47004
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #43437
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #64665
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #19429
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #46037
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #48153
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #1878
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #35023
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #21150
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #45877
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #4037
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #36312
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #60797
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #10316
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #34429
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #55592
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #10979
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #53779
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #57120
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #32736
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #22458
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	eor r2, r5, #15
	sub r2, r2, #1
	lsr r2, r2, #31
	mov r4, #0
	sub r4, r4, r2
	movw r2, #35654
	and r2, r2, r4
	ldr r3, [r0, #1088]
	orr r3, r3, r2
	str r3, [r0, #1088]
	movw r2, #33295
	and r2, r2, r4
	ldr r3, [r0, #1092]
	orr r3, r3, r2
	str r3, [r0, #1092]
	movw r2, #52249
	and r2, r2, r4
	ldr r3, [r0, #1096]
	orr r3, r3, r2
	str r3, [r0, #1096]
	movw r2, #36550
	and r2, r2, r4
	ldr r3, [r0, #1100]
	orr r3, r3, r2
	str r3, [r0, #1100]
	movw r2, #31247
	and r2, r2, r4
	ldr r3, [r0, #1104]
	orr r3, r3, r2
	str r3, [r0, #1104]
	movw r2, #41842
	and r2, r2, r4
	ldr r3, [r0, #1108]
	orr r3, r3, r2
	str r3, [r0, #1108]
	movw r2, #57428
	and r2, r2, r4
	ldr r3, [r0, #1112]
	orr r3, r3, r2
	str r3, [r0, #1112]
	movw r2, #22554
	and r2, r2, r4
	ldr r3, [r0, #1116]
	orr r3, r3, r2
	str r3, [r0, #1116]
	movw r2, #23461
	and r2, r2, r4
	ldr r3, [r0, #1120]
	orr r3, r3, r2
	str r3, [r0, #1120]
	movw r2, #33020
	and r2, r2, r4
	ldr r3, [r0, #1124]
	orr r3, r3, r2
	str r3, [r0, #1124]
	movw r2, #34774
	and r2, r2, r4
	ldr r3, [r0, #1128]
	orr r3, r3, r2
	str r3, [r0, #1128]
	movw r2, #8628
	and r2, r2, r4
	ldr r3, [r0, #1132]
	orr r3, r3, r2
	str r3, [r0, #1132]
	movw r2, #26816
	and r2, r2, r4
	ldr r3, [r0, #1136]
	orr r3, r3, r2
	str r3, [r0, #1136]
	movw r2, #46970
	and r2, r2, r4
	ldr r3, [r0, #1140]
	orr r3, r3, r2
	str r3, [r0, #1140]
	movw r2, #14340
	and r2, r2, r4
	ldr r3, [r0, #1144]
	orr r3, r3, r2
	str r3, [r0, #1144]
	movw r2, #44966
	and r2, r2, r4
	ldr r3, [r0, #1148]
	orr r3, r3, r2
	str r3, [r0, #1148]
	movw r2, #36004
	and r2, r2, r4
	ldr r3, [r0, #1152]
	orr r3, r3, r2
	str r3, [r0, #1152]
	movw r2, #12366
	and r2, r2, r4
	ldr r3, [r0, #1156]
	orr r3, r3, r2
	str r3, [r0, #1156]
	movw r2, #42783
	and r2, r2, r4
	ldr r3, [r0, #1160]
	orr r3, r3, r2
	str r3, [r0, #1160]
	movw r2, #61552
	and r2, r2, r4
	ldr r3, [r0, #1164]
	orr r3, r3, r2
	str r3, [r0, #1164]
	movw r2, #59040
	and r2, r2, r4
	ldr r3, [r0, #1168]
	orr r3, r3, r2
	str r3, [r0, #1168]
	movw r2, #61735
	and r2, r2, r4
	ldr r3, [r0, #1172]
	orr r3, r3, r2
	str r3, [r0, #1172]
	movw r2, #33914
	and r2, r2, r4
	ldr r3, [r0, #1176]
	orr r3, r3, r2
	str r3, [r0, #1176]
	movw r2, #40468
	and r2, r2, r4
	ldr r3, [r0, #1180]
	orr r3, r3, r2
	str r3, [r0, #1180]
	movw r2, #21491
	and r2, r2, r4
	ldr r3, [r0, #1184]
	orr r3, r3, r2
	str r3, [r0, #1184]
	movw r2, #41915
	and r2, r2, r4
	ldr r3, [r0, #1188]
	orr r3, r3, r2
	str r3, [r0, #1188]
	movw r2, #58044
	and r2, r2, r4
	ldr r3, [r0, #1192]
	orr r3, r3, r2
	str r3, [r0, #1192]
	movw r2, #28318
	and r2, r2, r4
	ldr r3, [r0, #1196]
	orr r3, r3, r2
	str r3, [r0, #1196]
	movw r2, #8194
	and r2, r2, r4
	ldr r3, [r0, #1216]
	orr r3, r3, r2
	str r3, [r0, #1216]
	movw r2, #24629
	and r2, r2, r4
	ldr r3, [r0, #1220]
	orr r3, r3, r2
	str r3, [r0, #1220]
	movw r2, #5133
	and r2, r2, r4
	ldr r3, [r0, #1224]
	orr r3, r3, r2
	str r3, [r0, #1224]
	movw r2, #52101
	and r2, r2, r4
	ldr r3, [r0, #1228]
	orr r3, r3, r2
	str r3, [r0, #1228]
	movw r2, #32300
	and r2, r2, r4
	ldr r3, [r0, #1232]
	orr r3, r3, r2
	str r3, [r0, #1232]
	movw r2, #2622
	and r2, r2, r4
	ldr r3, [r0, #1236]
	orr r3, r3, r2
	str r3, [r0, #1236]
	movw r2, #43597
	and r2, r2, r4
	ldr r3, [r0, #1240]
	orr r3, r3, r2
	str r3, [r0, #1240]
	movw r2, #23322
	and r2, r2, r4
	ldr r3, [r0, #1244]
	orr r3, r3, r2
	str r3, [r0, #1244]
	movw r2, #46167
	and r2, r2, r4
	ldr r3, [r0, #1248]
	orr r3, r3, r2
	str r3, [r0, #1248]
	movw r2, #49795
	and r2, r2, r4
	ldr r3, [r0, #1252]
	orr r3, r3, r2
	str r3, [r0, #1252]
	movw r2, #54621
	and r2, r2, r4
	ldr r3, [r0, #1256]
	orr r3, r3, r2
	str r3, [r0, #1256]
	movw r2, #23156
	and r2, r2, r4
	ldr r3, [r0, #1260]
	orr r3, r3, r2
	str r3, [r0, #1260]
	movw r2, #46461
	and r2, r2, r4
	ldr r3, [r0, #1264]
	orr r3, r3, r2
	str r3, [r0, #1264]
	movw r2, #49337
	and r2, r2, r4
	ldr r3, [r0, #1268]
	orr r3, r3, r2
	str r3, [r0, #1268]
	movw r2, #59234
	and r2, r2, r4
	ldr r3, [r0, #1272]
	orr r3, r3, r2
	str r3, [r0, #1272]
	movw r2, #2413
	and r2, r2, r4
	ldr r3, [r0, #1276]
	orr r3, r3, r2
	str r3, [r0, #1276]
	movw r2, #13144
	and r2, r2, r4
	ldr r3, [r0, #1280]
	orr r3, r3, r2
	str r3, [r0, #1280]
	movw r2, #18996
	and r2, r2, r4
	ldr r3, [r0, #1284]
	orr r3, r3, r2
	str r3, [r0, #1284]
	movw r2, #36358
	and r2, r2, r4
	ldr r3, [r0, #1288]
	orr r3, r3, r2
	str r3, [r0, #1288]
	movw r2, #40745
	and r2, r2, r4
	ldr r3, [r0, #1292]
	orr r3, r3, r2
	str r3, [r0, #1292]
	movw r2, #56651
	and r2, r2, r4
	ldr r3, [r0, #1296]
	orr r3, r3, r2
	str r3, [r0, #1296]
	movw r2, #37509
	and r2, r2, r4
	ldr r3, [r0, #1300]
	orr r3, r3, r2
	str r3, [r0, #1300]
	movw r2, #26408
	and r2, r2, r4
	ldr r3, [r0, #1304]
	orr r3, r3, r2
	str r3, [r0, #1304]
	movw r2, #12280
	and r2, r2, r4
	ldr r3, [r0, #1308]
	orr r3, r3, r2
	str r3, [r0, #1308]
	movw r2, #47057
	and r2, r2, r4
	ldr r3, [r0, #1312]
	orr r3, r3, r2
	str r3, [r0, #1312]
	movw r2, #40403
	and r2, r2, r4
	ldr r3, [r0, #1316]
	orr r3, r3, r2
	str r3, [r0, #1316]
	movw r2, #63601
	and r2, r2, r4
	ldr r3, [r0, #1320]
	orr r3, r3, r2
	str r3, [r0, #1320]
	movw r2, #44485
	and r2, r2, r4
	ldr r3, [r0, #1324]
	orr r3, r3, r2
	str r3, [r0, #1324]
	bx lr
	.p2align 5
