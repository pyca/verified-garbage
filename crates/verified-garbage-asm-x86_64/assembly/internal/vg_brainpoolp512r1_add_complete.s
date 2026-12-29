// The functions of `src/internal/vg_brainpoolp512r1_add_complete.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_add_complete:
	mov r12, 960
	mov r13, 1344
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1024
	mov r13, 1408
	mov r14, 1600
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1088
	mov r13, 1472
	mov r14, 1664
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1024
	movabs rsi, -4609997168567123008
	call {vg_brainpoolp512r1_add_at}
	mov edx, 1408
	movabs rsi, 1970324836975936
	call {vg_brainpoolp512r1_add_at}
	mov r12, 1728
	mov r13, 1792
	mov r14, 1728
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1600
	movabs rsi, 1970324836976128
	call {vg_brainpoolp512r1_add_at}
	mov edx, 1792
	movabs rsi, -4609997168567122240
	call {vg_brainpoolp512r1_sub_at}
	mov edx, 1088
	movabs rsi, 1970324836975552
	call {vg_brainpoolp512r1_add_at}
	mov edx, 1472
	movabs rsi, 4613656343264363840
	call {vg_brainpoolp512r1_add_at}
	mov r12, 1792
	mov r13, 1856
	mov r14, 1792
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1664
	movabs rsi, 4613656343264364032
	call {vg_brainpoolp512r1_add_at}
	mov edx, 1856
	movabs rsi, 1970324836976384
	call {vg_brainpoolp512r1_sub_at}
	mov edx, 1088
	movabs rsi, 4613656343264363520
	call {vg_brainpoolp512r1_add_at}
	mov edx, 1472
	movabs rsi, -9222246136947931776
	call {vg_brainpoolp512r1_add_at}
	mov r12, 1856
	mov r13, 1152
	mov r14, 1856
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1664
	movabs rsi, -9222246136947931584
	call {vg_brainpoolp512r1_add_at}
	mov edx, 1152
	movabs rsi, 4613656343264364352
	call {vg_brainpoolp512r1_sub_at}
	mov r12, 448
	mov r13, 1792
	mov r14, 1280
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1984
	mov r13, 1664
	mov r14, 1152
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1280
	movabs rsi, 1407374883554432
	call {vg_brainpoolp512r1_add_at}
	mov edx, 1280
	movabs rsi, -9222246136947931584
	call {vg_brainpoolp512r1_sub_at}
	mov edx, 1280
	movabs rsi, 1407374883554880
	call {vg_brainpoolp512r1_add_at}
	mov r12, 1152
	mov r13, 1280
	mov r14, 1216
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1536
	movabs rsi, 4613374868287653376
	call {vg_brainpoolp512r1_add_at}
	mov edx, 1536
	movabs rsi, 4613374868287653440
	call {vg_brainpoolp512r1_add_at}
	mov r12, 448
	mov r13, 1664
	mov r14, 1664
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1984
	mov r13, 1792
	mov r14, 1792
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1664
	movabs rsi, 4613374868287653440
	call {vg_brainpoolp512r1_add_at}
	mov edx, 1664
	movabs rsi, -9221683186994510336
	call {vg_brainpoolp512r1_sub_at}
	mov r12, 448
	mov r13, 1664
	mov r14, 1664
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1664
	movabs rsi, 1970324836976384
	call {vg_brainpoolp512r1_add_at}
	mov r12, 1600
	mov r13, 1792
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1536
	movabs rsi, -4610560118520544064
	call {vg_brainpoolp512r1_add_at}
	mov r12, 1856
	mov r13, 1792
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1728
	mov r13, 1152
	mov r14, 1152
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1536
	movabs rsi, -9222246136947932032
	call {vg_brainpoolp512r1_sub_at}
	mov r12, 1728
	mov r13, 1600
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1856
	mov r13, 1280
	mov r14, 1280
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 1536
	movabs rsi, 1407374883554560
	call {vg_brainpoolp512r1_add_at}
	ret
	.p2align 6
