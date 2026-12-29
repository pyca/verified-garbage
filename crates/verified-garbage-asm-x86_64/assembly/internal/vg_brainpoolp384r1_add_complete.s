// The functions of `src/internal/vg_brainpoolp384r1_add_complete.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_add_complete:
	mov r8, 736
	mov r9, 1024
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1168], r14
	mov QWORD PTR [rdi+1176], r15
	mov QWORD PTR [rdi+1184], r8
	mov QWORD PTR [rdi+1192], r9
	mov QWORD PTR [rdi+1200], r10
	mov QWORD PTR [rdi+1208], r11
	mov r8, 784
	mov r9, 1072
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1216], r14
	mov QWORD PTR [rdi+1224], r15
	mov QWORD PTR [rdi+1232], r8
	mov QWORD PTR [rdi+1240], r9
	mov QWORD PTR [rdi+1248], r10
	mov QWORD PTR [rdi+1256], r11
	mov r8, 832
	mov r9, 1120
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	mov edx, 784
	movabs rsi, 2307250384097247968
	call {vg_brainpoolp384r1_add_at}
	mov edx, 1072
	movabs rsi, 5766014897917789184
	call {vg_brainpoolp384r1_add_at}
	mov r8, 1312
	mov r9, 1360
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov edx, 1216
	movabs rsi, 5766014897917789328
	call {vg_brainpoolp384r1_add_at}
	mov edx, 1360
	movabs rsi, 2307250384097248544
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 832
	movabs rsi, 5766014897917788896
	call {vg_brainpoolp384r1_add_at}
	mov edx, 1120
	movabs rsi, -9221964661971221504
	call {vg_brainpoolp384r1_add_at}
	mov r8, 1360
	mov r9, 1408
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
	mov edx, 1264
	movabs rsi, -9221964661971221360
	call {vg_brainpoolp384r1_add_at}
	mov edx, 1408
	movabs rsi, 5766014897917789520
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 832
	movabs rsi, -9221964661971221744
	call {vg_brainpoolp384r1_add_at}
	mov edx, 1120
	movabs rsi, 8071294957178061872
	call {vg_brainpoolp384r1_add_at}
	mov r8, 1408
	mov r9, 880
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1408], r14
	mov QWORD PTR [rdi+1416], r15
	mov QWORD PTR [rdi+1424], r8
	mov QWORD PTR [rdi+1432], r9
	mov QWORD PTR [rdi+1440], r10
	mov QWORD PTR [rdi+1448], r11
	mov edx, 1264
	movabs rsi, 8071294957178062016
	call {vg_brainpoolp384r1_add_at}
	mov edx, 880
	movabs rsi, -9221964661971221120
	call {vg_brainpoolp384r1_sub_at}
	mov r8, 352
	mov r9, 1360
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov QWORD PTR [rdi+992], r8
	mov QWORD PTR [rdi+1000], r9
	mov QWORD PTR [rdi+1008], r10
	mov QWORD PTR [rdi+1016], r11
	mov r8, 1504
	mov r9, 1264
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+880], r14
	mov QWORD PTR [rdi+888], r15
	mov QWORD PTR [rdi+896], r8
	mov QWORD PTR [rdi+904], r9
	mov QWORD PTR [rdi+912], r10
	mov QWORD PTR [rdi+920], r11
	mov edx, 976
	movabs rsi, -3457920088890408080
	call {vg_brainpoolp384r1_add_at}
	mov edx, 976
	movabs rsi, 8071294957178062016
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 976
	movabs rsi, -3457920088890407744
	call {vg_brainpoolp384r1_add_at}
	mov r8, 880
	mov r9, 976
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+928], r14
	mov QWORD PTR [rdi+936], r15
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov QWORD PTR [rdi+960], r10
	mov QWORD PTR [rdi+968], r11
	mov edx, 1168
	movabs rsi, -4610560118520544112
	call {vg_brainpoolp384r1_add_at}
	mov edx, 1168
	movabs rsi, -4610560118520544064
	call {vg_brainpoolp384r1_add_at}
	mov r8, 352
	mov r9, 1264
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	mov r8, 1504
	mov r9, 1360
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
	mov edx, 1264
	movabs rsi, -4610560118520544064
	call {vg_brainpoolp384r1_add_at}
	mov edx, 1264
	movabs rsi, -1151795604700003184
	call {vg_brainpoolp384r1_sub_at}
	mov r8, 352
	mov r9, 1264
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	mov edx, 1264
	movabs rsi, 5766014897917789520
	call {vg_brainpoolp384r1_add_at}
	mov r8, 1216
	mov r9, 1360
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1168], r14
	mov QWORD PTR [rdi+1176], r15
	mov QWORD PTR [rdi+1184], r8
	mov QWORD PTR [rdi+1192], r9
	mov QWORD PTR [rdi+1200], r10
	mov QWORD PTR [rdi+1208], r11
	mov edx, 1168
	movabs rsi, -6916684602710948960
	call {vg_brainpoolp384r1_add_at}
	mov r8, 1408
	mov r9, 1360
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1168], r14
	mov QWORD PTR [rdi+1176], r15
	mov QWORD PTR [rdi+1184], r8
	mov QWORD PTR [rdi+1192], r9
	mov QWORD PTR [rdi+1200], r10
	mov QWORD PTR [rdi+1208], r11
	mov r8, 1312
	mov r9, 880
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+880], r14
	mov QWORD PTR [rdi+888], r15
	mov QWORD PTR [rdi+896], r8
	mov QWORD PTR [rdi+904], r9
	mov QWORD PTR [rdi+912], r10
	mov QWORD PTR [rdi+920], r11
	mov edx, 1168
	movabs rsi, 8071294957178061680
	call {vg_brainpoolp384r1_sub_at}
	mov r8, 1312
	mov r9, 1216
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1168], r14
	mov QWORD PTR [rdi+1176], r15
	mov QWORD PTR [rdi+1184], r8
	mov QWORD PTR [rdi+1192], r9
	mov QWORD PTR [rdi+1200], r10
	mov QWORD PTR [rdi+1208], r11
	mov r8, 1408
	mov r9, 976
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov QWORD PTR [rdi+992], r8
	mov QWORD PTR [rdi+1000], r9
	mov QWORD PTR [rdi+1008], r10
	mov QWORD PTR [rdi+1016], r11
	mov edx, 1168
	movabs rsi, -3457920088890407984
	call {vg_brainpoolp384r1_add_at}
	ret
	.p2align 6
