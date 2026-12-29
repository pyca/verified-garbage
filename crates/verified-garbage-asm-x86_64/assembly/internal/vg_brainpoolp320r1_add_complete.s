// The functions of `src/internal/vg_brainpoolp320r1_add_complete.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_add_complete:
	mov r8, 624
	mov r9, 864
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+984], r13
	mov QWORD PTR [rdi+992], r14
	mov QWORD PTR [rdi+1000], r8
	mov QWORD PTR [rdi+1008], r9
	mov QWORD PTR [rdi+1016], r10
	mov r8, 664
	mov r9, 904
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1024], r13
	mov QWORD PTR [rdi+1032], r14
	mov QWORD PTR [rdi+1040], r8
	mov QWORD PTR [rdi+1048], r9
	mov QWORD PTR [rdi+1056], r10
	mov r8, 704
	mov r9, 944
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1064], r13
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r8
	mov QWORD PTR [rdi+1088], r9
	mov QWORD PTR [rdi+1096], r10
	mov edx, 664
	movabs rsi, 5765733422941078128
	call {vg_brainpoolp320r1_add_at}
	mov edx, 904
	movabs rsi, 8648037184458195808
	call {vg_brainpoolp320r1_add_at}
	mov r8, 1104
	mov r9, 1144
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1104], r13
	mov QWORD PTR [rdi+1112], r14
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov edx, 1024
	movabs rsi, 8648037184458195928
	call {vg_brainpoolp320r1_add_at}
	mov edx, 1144
	movabs rsi, 5765733422941078608
	call {vg_brainpoolp320r1_sub_at}
	mov edx, 704
	movabs rsi, 8648037184458195568
	call {vg_brainpoolp320r1_add_at}
	mov edx, 944
	movabs rsi, -6916403127734238368
	call {vg_brainpoolp320r1_add_at}
	mov r8, 1144
	mov r9, 1184
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1144], r13
	mov QWORD PTR [rdi+1152], r14
	mov QWORD PTR [rdi+1160], r8
	mov QWORD PTR [rdi+1168], r9
	mov QWORD PTR [rdi+1176], r10
	mov edx, 1064
	movabs rsi, -6916403127734238248
	call {vg_brainpoolp320r1_add_at}
	mov edx, 1184
	movabs rsi, 8648037184458196088
	call {vg_brainpoolp320r1_sub_at}
	mov edx, 704
	movabs rsi, -6916403127734238568
	call {vg_brainpoolp320r1_add_at}
	mov edx, 944
	movabs rsi, -1728819306956848248
	call {vg_brainpoolp320r1_add_at}
	mov r8, 1184
	mov r9, 744
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1184], r13
	mov QWORD PTR [rdi+1192], r14
	mov QWORD PTR [rdi+1200], r8
	mov QWORD PTR [rdi+1208], r9
	mov QWORD PTR [rdi+1216], r10
	mov edx, 1064
	movabs rsi, -1728819306956848128
	call {vg_brainpoolp320r1_add_at}
	mov edx, 744
	movabs rsi, -6916403127734238048
	call {vg_brainpoolp320r1_sub_at}
	mov r8, 304
	mov r9, 1144
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+824], r13
	mov QWORD PTR [rdi+832], r14
	mov QWORD PTR [rdi+840], r8
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov r8, 1264
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov QWORD PTR [rdi+760], r8
	mov QWORD PTR [rdi+768], r9
	mov QWORD PTR [rdi+776], r10
	mov edx, 824
	movabs rsi, 4036069691054097128
	call {vg_brainpoolp320r1_add_at}
	mov edx, 824
	movabs rsi, -1728819306956848128
	call {vg_brainpoolp320r1_sub_at}
	mov edx, 824
	movabs rsi, 4036069691054097408
	call {vg_brainpoolp320r1_add_at}
	mov r8, 744
	mov r9, 824
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+784], r13
	mov QWORD PTR [rdi+792], r14
	mov QWORD PTR [rdi+800], r8
	mov QWORD PTR [rdi+808], r9
	mov QWORD PTR [rdi+816], r10
	mov edx, 984
	movabs rsi, 1125899906843608
	call {vg_brainpoolp320r1_add_at}
	mov edx, 984
	movabs rsi, 1125899906843648
	call {vg_brainpoolp320r1_add_at}
	mov r8, 304
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1064], r13
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r8
	mov QWORD PTR [rdi+1088], r9
	mov QWORD PTR [rdi+1096], r10
	mov r8, 1264
	mov r9, 1144
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1144], r13
	mov QWORD PTR [rdi+1152], r14
	mov QWORD PTR [rdi+1160], r8
	mov QWORD PTR [rdi+1168], r9
	mov QWORD PTR [rdi+1176], r10
	mov edx, 1064
	movabs rsi, 1125899906843648
	call {vg_brainpoolp320r1_add_at}
	mov edx, 1064
	movabs rsi, 2883429661423961048
	call {vg_brainpoolp320r1_sub_at}
	mov r8, 304
	mov r9, 1064
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1064], r13
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r8
	mov QWORD PTR [rdi+1088], r9
	mov QWORD PTR [rdi+1096], r10
	mov edx, 1064
	movabs rsi, 8648037184458196088
	call {vg_brainpoolp320r1_add_at}
	mov r8, 1024
	mov r9, 1144
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+984], r13
	mov QWORD PTR [rdi+992], r14
	mov QWORD PTR [rdi+1000], r8
	mov QWORD PTR [rdi+1008], r9
	mov QWORD PTR [rdi+1016], r10
	mov edx, 984
	movabs rsi, 1153765929536979728
	call {vg_brainpoolp320r1_add_at}
	mov r8, 1184
	mov r9, 1144
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+984], r13
	mov QWORD PTR [rdi+992], r14
	mov QWORD PTR [rdi+1000], r8
	mov QWORD PTR [rdi+1008], r9
	mov QWORD PTR [rdi+1016], r10
	mov r8, 1104
	mov r9, 744
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov QWORD PTR [rdi+760], r8
	mov QWORD PTR [rdi+768], r9
	mov QWORD PTR [rdi+776], r10
	mov edx, 984
	movabs rsi, -1728819306956848408
	call {vg_brainpoolp320r1_sub_at}
	mov r8, 1104
	mov r9, 1024
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+984], r13
	mov QWORD PTR [rdi+992], r14
	mov QWORD PTR [rdi+1000], r8
	mov QWORD PTR [rdi+1008], r9
	mov QWORD PTR [rdi+1016], r10
	mov r8, 1184
	mov r9, 824
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+824], r13
	mov QWORD PTR [rdi+832], r14
	mov QWORD PTR [rdi+840], r8
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov edx, 984
	movabs rsi, 4036069691054097208
	call {vg_brainpoolp320r1_add_at}
	ret
	.p2align 6
