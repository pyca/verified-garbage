// The functions of `src/internal/vg_brainpoolp384r1_mul_public_add_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_mul_public_add_umaal:
	mov r12, r0
	mov r10, lr
	mov r0, r12
	movw r1, #1168
	movw r2, #976
	movw r3, #976
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1120
	movw r3, #1120
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1264
	movw r2, #880
	movw r3, #1216
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1312
	movw r2, #1024
	movw r3, #1168
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #928
	movw r3, #1120
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #1360
	movw r3, #1216
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1408
	movw r2, #1072
	movw r3, #976
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1408
	movw r2, #1408
	movw r3, #1168
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1312
	movw r2, #1312
	movw r3, #1264
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1408
	movw r2, #1408
	movw r3, #1360
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #1312]
	ldr r4, [r12, #1316]
	orr r5, r5, r4
	ldr r4, [r12, #1320]
	orr r5, r5, r4
	ldr r4, [r12, #1324]
	orr r5, r5, r4
	ldr r4, [r12, #1328]
	orr r5, r5, r4
	ldr r4, [r12, #1332]
	orr r5, r5, r4
	ldr r4, [r12, #1336]
	orr r5, r5, r4
	ldr r4, [r12, #1340]
	orr r5, r5, r4
	ldr r4, [r12, #1344]
	orr r5, r5, r4
	ldr r4, [r12, #1348]
	orr r5, r5, r4
	ldr r4, [r12, #1352]
	orr r5, r5, r4
	ldr r4, [r12, #1356]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r7, r5
	ldr r5, [r12, #976]
	ldr r4, [r12, #980]
	orr r5, r5, r4
	ldr r4, [r12, #984]
	orr r5, r5, r4
	ldr r4, [r12, #988]
	orr r5, r5, r4
	ldr r4, [r12, #992]
	orr r5, r5, r4
	ldr r4, [r12, #996]
	orr r5, r5, r4
	ldr r4, [r12, #1000]
	orr r5, r5, r4
	ldr r4, [r12, #1004]
	orr r5, r5, r4
	ldr r4, [r12, #1008]
	orr r5, r5, r4
	ldr r4, [r12, #1012]
	orr r5, r5, r4
	ldr r4, [r12, #1016]
	orr r5, r5, r4
	ldr r4, [r12, #1020]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r7, r7, r5
	ldr r5, [r12, #1120]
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
	ldr r4, [r12, #1152]
	orr r5, r5, r4
	ldr r4, [r12, #1156]
	orr r5, r5, r4
	ldr r4, [r12, #1160]
	orr r5, r5, r4
	ldr r4, [r12, #1164]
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
	movw r1, #736
	movw r2, #880
	movw r3, #976
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1168
	movw r2, #976
	movw r3, #976
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #832
	movw r2, #1168
	movw r3, #976
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #784
	movw r2, #928
	movw r3, #208
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #832]
	ldr r4, [r12, #836]
	orr r5, r5, r4
	ldr r4, [r12, #840]
	orr r5, r5, r4
	ldr r4, [r12, #844]
	orr r5, r5, r4
	ldr r4, [r12, #848]
	orr r5, r5, r4
	ldr r4, [r12, #852]
	orr r5, r5, r4
	ldr r4, [r12, #856]
	orr r5, r5, r4
	ldr r4, [r12, #860]
	orr r5, r5, r4
	ldr r4, [r12, #864]
	orr r5, r5, r4
	ldr r4, [r12, #868]
	orr r5, r5, r4
	ldr r4, [r12, #872]
	orr r5, r5, r4
	ldr r4, [r12, #876]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r10, r5
	ldr r4, [r12, #304]
	ldr r5, [r12, #784]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #784]
	ldr r4, [r12, #308]
	ldr r5, [r12, #788]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #788]
	ldr r4, [r12, #312]
	ldr r5, [r12, #792]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #792]
	ldr r4, [r12, #316]
	ldr r5, [r12, #796]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #796]
	ldr r4, [r12, #320]
	ldr r5, [r12, #800]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #800]
	ldr r4, [r12, #324]
	ldr r5, [r12, #804]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #804]
	ldr r4, [r12, #328]
	ldr r5, [r12, #808]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #808]
	ldr r4, [r12, #332]
	ldr r5, [r12, #812]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #812]
	ldr r4, [r12, #336]
	ldr r5, [r12, #816]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #816]
	ldr r4, [r12, #340]
	ldr r5, [r12, #820]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #820]
	ldr r4, [r12, #344]
	ldr r5, [r12, #824]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #824]
	ldr r4, [r12, #348]
	ldr r5, [r12, #828]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #828]
	mov r10, lr
	mov r0, r12
	movw r1, #880
	movw r2, #1024
	movw r3, #1120
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1168
	movw r2, #1120
	movw r3, #1120
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #976
	movw r2, #1168
	movw r3, #1120
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #1072
	movw r3, #208
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #976]
	ldr r4, [r12, #980]
	orr r5, r5, r4
	ldr r4, [r12, #984]
	orr r5, r5, r4
	ldr r4, [r12, #988]
	orr r5, r5, r4
	ldr r4, [r12, #992]
	orr r5, r5, r4
	ldr r4, [r12, #996]
	orr r5, r5, r4
	ldr r4, [r12, #1000]
	orr r5, r5, r4
	ldr r4, [r12, #1004]
	orr r5, r5, r4
	ldr r4, [r12, #1008]
	orr r5, r5, r4
	ldr r4, [r12, #1012]
	orr r5, r5, r4
	ldr r4, [r12, #1016]
	orr r5, r5, r4
	ldr r4, [r12, #1020]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r10, r5
	ldr r4, [r12, #304]
	ldr r5, [r12, #928]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #928]
	ldr r4, [r12, #308]
	ldr r5, [r12, #932]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #932]
	ldr r4, [r12, #312]
	ldr r5, [r12, #936]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #936]
	ldr r4, [r12, #316]
	ldr r5, [r12, #940]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #940]
	ldr r4, [r12, #320]
	ldr r5, [r12, #944]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #944]
	ldr r4, [r12, #324]
	ldr r5, [r12, #948]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #948]
	ldr r4, [r12, #328]
	ldr r5, [r12, #952]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #952]
	ldr r4, [r12, #332]
	ldr r5, [r12, #956]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #956]
	ldr r4, [r12, #336]
	ldr r5, [r12, #960]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #960]
	ldr r4, [r12, #340]
	ldr r5, [r12, #964]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #964]
	ldr r4, [r12, #344]
	ldr r5, [r12, #968]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #968]
	ldr r4, [r12, #348]
	ldr r5, [r12, #972]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #972]
	mov r10, lr
	mov r0, r12
	movw r1, #1168
	movw r2, #736
	movw r3, #880
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #784
	movw r3, #928
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1264
	movw r2, #832
	movw r3, #976
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1312
	movw r2, #736
	movw r3, #784
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #880
	movw r3, #928
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1312
	movw r2, #1312
	movw r3, #1360
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #1168
	movw r3, #1216
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1312
	movw r2, #1312
	movw r3, #1360
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #736
	movw r3, #832
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1408
	movw r2, #880
	movw r3, #976
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #1360
	movw r3, #1408
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1408
	movw r2, #1168
	movw r3, #1264
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #1360
	movw r3, #1408
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1408
	movw r2, #784
	movw r3, #832
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #928
	movw r3, #976
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1408
	movw r2, #1408
	movw r3, #1024
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #1216
	movw r3, #1264
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1408
	movw r2, #1408
	movw r3, #1024
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1120
	movw r2, #352
	movw r3, #1360
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #400
	movw r3, #1264
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1120
	movw r2, #1024
	movw r3, #1120
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #1216
	movw r3, #1120
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1120
	movw r2, #1216
	movw r3, #1120
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1024
	movw r3, #1120
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1168
	movw r3, #1168
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1216
	movw r3, #1168
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1264
	movw r2, #352
	movw r3, #1264
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #400
	movw r3, #1360
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1216
	movw r3, #1264
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1264
	movw r2, #1168
	movw r3, #1264
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1264
	movw r2, #352
	movw r3, #1264
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #1360
	movw r3, #1264
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1168
	movw r2, #1216
	movw r3, #1360
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1072
	movw r3, #1168
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1168
	movw r2, #1408
	movw r3, #1360
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #1312
	movw r3, #1024
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #1024
	movw r3, #1168
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1168
	movw r2, #1312
	movw r3, #1216
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1120
	movw r2, #1408
	movw r3, #1120
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1120
	movw r2, #1120
	movw r3, #1168
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #1024
	movw r3, #1120
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1168
	movw r2, #1120
	movw r3, #1120
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #784
	movw r2, #1072
	movw r3, #1168
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #832
	movw r2, #1120
	movw r3, #208
	bl {vg_brainpoolp384r1_add_mod_p_umaal}
	mov lr, r10
	b 21f
20:
	mov r10, lr
	mov r0, r12
	movw r1, #1168
	movw r2, #1312
	movw r3, #1312
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1168
	movw r3, #1312
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1264
	movw r2, #1264
	movw r3, #1168
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #1408
	movw r3, #1408
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #1216
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #1264
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #1264
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #784
	movw r2, #1264
	movw r3, #736
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #784
	movw r2, #1408
	movw r3, #784
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1360
	movw r2, #1360
	movw r3, #1216
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #784
	movw r2, #784
	movw r3, #1360
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #832
	movw r2, #976
	movw r3, #1120
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #832
	movw r2, #832
	movw r3, #1312
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
21:
	bx lr
	.p2align 6
