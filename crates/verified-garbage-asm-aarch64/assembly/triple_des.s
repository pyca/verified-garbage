// The functions of `src/triple_des.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_expand_key:
	adrp x6, {VG_TRIPLE_DES_KEY_SELECT}
	add x6, x6, {VG_TRIPLE_DES_KEY_SELECT}
	ldr x4, [x0, #0]
	lsr x5, x4, #1
	mov v16.d[0], x4
	mov v16.d[1], x5
	ushr v17.2d, v16.2d, #2
	ushr v18.2d, v16.2d, #4
	ushr v19.2d, v16.2d, #6
	ldr q0, [x6, #0]
	ldr q1, [x6, #16]
	ldr q2, [x6, #32]
	ldr q3, [x6, #48]
	ldr q4, [x6, #64]
	ldr q5, [x6, #80]
	ldr q6, [x6, #96]
	ldr q7, [x6, #112]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #0]
	ldr q0, [x6, #128]
	ldr q1, [x6, #144]
	ldr q2, [x6, #160]
	ldr q3, [x6, #176]
	ldr q4, [x6, #192]
	ldr q5, [x6, #208]
	ldr q6, [x6, #224]
	ldr q7, [x6, #240]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #16]
	ldr q0, [x6, #256]
	ldr q1, [x6, #272]
	ldr q2, [x6, #288]
	ldr q3, [x6, #304]
	ldr q4, [x6, #320]
	ldr q5, [x6, #336]
	ldr q6, [x6, #352]
	ldr q7, [x6, #368]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #32]
	ldr q0, [x6, #384]
	ldr q1, [x6, #400]
	ldr q2, [x6, #416]
	ldr q3, [x6, #432]
	ldr q4, [x6, #448]
	ldr q5, [x6, #464]
	ldr q6, [x6, #480]
	ldr q7, [x6, #496]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #48]
	ldr q0, [x6, #512]
	ldr q1, [x6, #528]
	ldr q2, [x6, #544]
	ldr q3, [x6, #560]
	ldr q4, [x6, #576]
	ldr q5, [x6, #592]
	ldr q6, [x6, #608]
	ldr q7, [x6, #624]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #64]
	ldr q0, [x6, #640]
	ldr q1, [x6, #656]
	ldr q2, [x6, #672]
	ldr q3, [x6, #688]
	ldr q4, [x6, #704]
	ldr q5, [x6, #720]
	ldr q6, [x6, #736]
	ldr q7, [x6, #752]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #80]
	ldr q0, [x6, #768]
	ldr q1, [x6, #784]
	ldr q2, [x6, #800]
	ldr q3, [x6, #816]
	ldr q4, [x6, #832]
	ldr q5, [x6, #848]
	ldr q6, [x6, #864]
	ldr q7, [x6, #880]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #96]
	ldr q0, [x6, #896]
	ldr q1, [x6, #912]
	ldr q2, [x6, #928]
	ldr q3, [x6, #944]
	ldr q4, [x6, #960]
	ldr q5, [x6, #976]
	ldr q6, [x6, #992]
	ldr q7, [x6, #1008]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #112]
	ldr x4, [x0, #8]
	lsr x5, x4, #1
	mov v16.d[0], x4
	mov v16.d[1], x5
	ushr v17.2d, v16.2d, #2
	ushr v18.2d, v16.2d, #4
	ushr v19.2d, v16.2d, #6
	ldr q0, [x6, #0]
	ldr q1, [x6, #16]
	ldr q2, [x6, #32]
	ldr q3, [x6, #48]
	ldr q4, [x6, #64]
	ldr q5, [x6, #80]
	ldr q6, [x6, #96]
	ldr q7, [x6, #112]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #128]
	ldr q0, [x6, #128]
	ldr q1, [x6, #144]
	ldr q2, [x6, #160]
	ldr q3, [x6, #176]
	ldr q4, [x6, #192]
	ldr q5, [x6, #208]
	ldr q6, [x6, #224]
	ldr q7, [x6, #240]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #144]
	ldr q0, [x6, #256]
	ldr q1, [x6, #272]
	ldr q2, [x6, #288]
	ldr q3, [x6, #304]
	ldr q4, [x6, #320]
	ldr q5, [x6, #336]
	ldr q6, [x6, #352]
	ldr q7, [x6, #368]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #160]
	ldr q0, [x6, #384]
	ldr q1, [x6, #400]
	ldr q2, [x6, #416]
	ldr q3, [x6, #432]
	ldr q4, [x6, #448]
	ldr q5, [x6, #464]
	ldr q6, [x6, #480]
	ldr q7, [x6, #496]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #176]
	ldr q0, [x6, #512]
	ldr q1, [x6, #528]
	ldr q2, [x6, #544]
	ldr q3, [x6, #560]
	ldr q4, [x6, #576]
	ldr q5, [x6, #592]
	ldr q6, [x6, #608]
	ldr q7, [x6, #624]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #192]
	ldr q0, [x6, #640]
	ldr q1, [x6, #656]
	ldr q2, [x6, #672]
	ldr q3, [x6, #688]
	ldr q4, [x6, #704]
	ldr q5, [x6, #720]
	ldr q6, [x6, #736]
	ldr q7, [x6, #752]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #208]
	ldr q0, [x6, #768]
	ldr q1, [x6, #784]
	ldr q2, [x6, #800]
	ldr q3, [x6, #816]
	ldr q4, [x6, #832]
	ldr q5, [x6, #848]
	ldr q6, [x6, #864]
	ldr q7, [x6, #880]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #224]
	ldr q0, [x6, #896]
	ldr q1, [x6, #912]
	ldr q2, [x6, #928]
	ldr q3, [x6, #944]
	ldr q4, [x6, #960]
	ldr q5, [x6, #976]
	ldr q6, [x6, #992]
	ldr q7, [x6, #1008]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #240]
	sub x4, x1, #16
	cbz x4, 20f
	ldr x4, [x0, #16]
	lsr x5, x4, #1
	mov v16.d[0], x4
	mov v16.d[1], x5
	ushr v17.2d, v16.2d, #2
	ushr v18.2d, v16.2d, #4
	ushr v19.2d, v16.2d, #6
	ldr q0, [x6, #0]
	ldr q1, [x6, #16]
	ldr q2, [x6, #32]
	ldr q3, [x6, #48]
	ldr q4, [x6, #64]
	ldr q5, [x6, #80]
	ldr q6, [x6, #96]
	ldr q7, [x6, #112]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #256]
	ldr q0, [x6, #128]
	ldr q1, [x6, #144]
	ldr q2, [x6, #160]
	ldr q3, [x6, #176]
	ldr q4, [x6, #192]
	ldr q5, [x6, #208]
	ldr q6, [x6, #224]
	ldr q7, [x6, #240]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #272]
	ldr q0, [x6, #256]
	ldr q1, [x6, #272]
	ldr q2, [x6, #288]
	ldr q3, [x6, #304]
	ldr q4, [x6, #320]
	ldr q5, [x6, #336]
	ldr q6, [x6, #352]
	ldr q7, [x6, #368]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #288]
	ldr q0, [x6, #384]
	ldr q1, [x6, #400]
	ldr q2, [x6, #416]
	ldr q3, [x6, #432]
	ldr q4, [x6, #448]
	ldr q5, [x6, #464]
	ldr q6, [x6, #480]
	ldr q7, [x6, #496]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #304]
	ldr q0, [x6, #512]
	ldr q1, [x6, #528]
	ldr q2, [x6, #544]
	ldr q3, [x6, #560]
	ldr q4, [x6, #576]
	ldr q5, [x6, #592]
	ldr q6, [x6, #608]
	ldr q7, [x6, #624]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #320]
	ldr q0, [x6, #640]
	ldr q1, [x6, #656]
	ldr q2, [x6, #672]
	ldr q3, [x6, #688]
	ldr q4, [x6, #704]
	ldr q5, [x6, #720]
	ldr q6, [x6, #736]
	ldr q7, [x6, #752]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #336]
	ldr q0, [x6, #768]
	ldr q1, [x6, #784]
	ldr q2, [x6, #800]
	ldr q3, [x6, #816]
	ldr q4, [x6, #832]
	ldr q5, [x6, #848]
	ldr q6, [x6, #864]
	ldr q7, [x6, #880]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #352]
	ldr q0, [x6, #896]
	ldr q1, [x6, #912]
	ldr q2, [x6, #928]
	ldr q3, [x6, #944]
	ldr q4, [x6, #960]
	ldr q5, [x6, #976]
	ldr q6, [x6, #992]
	ldr q7, [x6, #1008]
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v1.16b
	tbl v2.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v2.16b
	tbl v3.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v3.16b
	tbl v4.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v4.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v5.16b
	tbl v6.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v7.16b
	sli v0.16b, v1.16b, #1
	sli v0.16b, v2.16b, #2
	sli v0.16b, v3.16b, #3
	sli v0.16b, v4.16b, #4
	sli v0.16b, v5.16b, #5
	sli v0.16b, v6.16b, #6
	sli v0.16b, v7.16b, #7
	str q0, [x2, #368]
	b 21f
20:
	ldr x4, [x2, #0]
	str x4, [x2, #256]
	ldr x4, [x2, #8]
	str x4, [x2, #264]
	ldr x4, [x2, #16]
	str x4, [x2, #272]
	ldr x4, [x2, #24]
	str x4, [x2, #280]
	ldr x4, [x2, #32]
	str x4, [x2, #288]
	ldr x4, [x2, #40]
	str x4, [x2, #296]
	ldr x4, [x2, #48]
	str x4, [x2, #304]
	ldr x4, [x2, #56]
	str x4, [x2, #312]
	ldr x4, [x2, #64]
	str x4, [x2, #320]
	ldr x4, [x2, #72]
	str x4, [x2, #328]
	ldr x4, [x2, #80]
	str x4, [x2, #336]
	ldr x4, [x2, #88]
	str x4, [x2, #344]
	ldr x4, [x2, #96]
	str x4, [x2, #352]
	ldr x4, [x2, #104]
	str x4, [x2, #360]
	ldr x4, [x2, #112]
	str x4, [x2, #368]
	ldr x4, [x2, #120]
	str x4, [x2, #376]
21:
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	ret
	.p2align 6

vg_triple_des_ecb_encrypt:
	sub sp, sp, #1024
	add x3, sp, #0
	add x13, x2, #5
	lsr x13, x13, #4
	cbz x13, 20f
	cbz x2, 22f
23:
	lsr x10, x2, #7
	cbz x10, 24f
	add x4, x1, #0
	b 25f
24:
	add x11, x1, #0
	add x12, x3, #0
	add x13, x2, #0
26:
	ldr x10, [x11, #0]
	str x10, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x13, x13, #1
	cbnz x13, 26b
	add x4, x3, #0
25:
	add x5, x0, #0
	movz x7, #8, lsl #0
	add x14, x30, #0
	bl {vg_triple_des_batch}
	add x30, x14, #0
	lsr x10, x2, #7
	cbz x10, 27f
	add x1, x1, #1024
	sub x2, x2, #128
	b 28f
27:
	add x11, x3, #0
	add x12, x1, #0
	add x13, x2, #0
29:
	ldr x10, [x11, #0]
	str x10, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x13, x13, #1
	cbnz x13, 29b
	movz x2, #0, lsl #0
28:
	cbnz x2, 23b
22:
	b 21f
20:
	add x14, x0, #0
	add x15, x3, #0
	cbz x2, 210f
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
211:
	ldr x5, [x1, #0]
	rev x5, x5
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	rev x5, x5
	str x5, [x1, #0]
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 211b
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
210:
21:
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add sp, sp, #1024
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	ret
	.p2align 6

vg_triple_des_ecb_decrypt:
	sub sp, sp, #1024
	add x3, sp, #0
	add x13, x2, #5
	lsr x13, x13, #4
	cbz x13, 20f
	cbz x2, 22f
23:
	lsr x10, x2, #7
	cbz x10, 24f
	add x4, x1, #0
	b 25f
24:
	add x11, x1, #0
	add x12, x3, #0
	add x13, x2, #0
26:
	ldr x10, [x11, #0]
	str x10, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x13, x13, #1
	cbnz x13, 26b
	add x4, x3, #0
25:
	add x5, x0, #376
	movz x7, #0, lsl #0
	sub x7, x7, #8
	add x14, x30, #0
	bl {vg_triple_des_batch}
	add x30, x14, #0
	lsr x10, x2, #7
	cbz x10, 27f
	add x1, x1, #1024
	sub x2, x2, #128
	b 28f
27:
	add x11, x3, #0
	add x12, x1, #0
	add x13, x2, #0
29:
	ldr x10, [x11, #0]
	str x10, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x13, x13, #1
	cbnz x13, 29b
	movz x2, #0, lsl #0
28:
	cbnz x2, 23b
22:
	b 21f
20:
	add x14, x0, #0
	add x15, x3, #0
	cbz x2, 210f
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
211:
	ldr x5, [x1, #0]
	rev x5, x5
	add x10, x15, #376
	movz x13, #0, lsl #0
	sub x13, x13, #8
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	rev x5, x5
	str x5, [x1, #0]
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 211b
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
210:
21:
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add sp, sp, #1024
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	ret
	.p2align 6
