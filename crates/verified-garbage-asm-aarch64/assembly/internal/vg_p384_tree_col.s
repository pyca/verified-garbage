// The functions of `src/internal/vg_p384_tree_col.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_tree_col:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v29.d[0], x30
	add x5, x0, #624
	add x26, x0, #48
	add x27, x0, #0
	bl {vg_p384_plain_sub}
	add x5, x0, #672
	add x26, x0, #144
	add x27, x0, #96
	bl {vg_p384_plain_sub}
	add x5, x0, #720
	add x26, x0, #240
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x5, x0, #768
	add x26, x0, #336
	add x27, x0, #288
	bl {vg_p384_plain_sub}
	add x26, x0, #816
	mov v22.d[0], x26
	add x26, x0, #624
	add x27, x0, #672
	bl {vg_p384_plain_mul}
	add x26, x0, #864
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #672
	bl {vg_p384_plain_mul}
	add x26, x0, #912
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #672
	mov v22.d[0], x26
	add x26, x0, #864
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #624
	mov v22.d[0], x26
	add x26, x0, #720
	add x27, x0, #864
	bl {vg_p384_plain_mul}
	add x26, x0, #720
	mov v22.d[0], x26
	add x26, x0, #768
	add x27, x0, #912
	bl {vg_p384_plain_mul}
	add x26, x0, #864
	mov v22.d[0], x26
	add x26, x0, #672
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #768
	mov v22.d[0], x26
	add x26, x0, #864
	add x27, x0, #672
	bl {vg_p384_plain_mul}
	add x26, x0, #912
	mov v22.d[0], x26
	add x26, x0, #816
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #816
	mov v22.d[0], x26
	add x26, x0, #912
	add x27, x0, #816
	bl {vg_p384_plain_mul}
	add x26, x0, #912
	mov v22.d[0], x26
	add x26, x0, #480
	add x27, x0, #912
	bl {vg_p384_plain_mul}
	add x26, x0, #816
	mov v22.d[0], x26
	add x26, x0, #528
	add x27, x0, #816
	bl {vg_p384_plain_mul}
	add x5, x0, #0
	add x26, x0, #0
	add x27, x0, #48
	bl {vg_p384_plain_add}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #864
	add x27, x0, #0
	bl {vg_p384_plain_mul_neg}
	add x5, x0, #0
	add x26, x0, #192
	add x27, x0, #240
	bl {vg_p384_plain_add}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #768
	add x27, x0, #0
	bl {vg_p384_plain_mul_wide}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #624
	add x27, x0, #48
	bl {vg_p384_plain_sqr_add}
	add x5, x0, #240
	add x26, x0, #192
	add x27, x0, #48
	bl {vg_p384_plain_add}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #624
	add x27, x0, #240
	bl {vg_p384_plain_mul_add}
	add x5, x0, #48
	add x26, x0, #96
	add x27, x0, #144
	bl {vg_p384_plain_add}
	add x26, x0, #624
	mov v22.d[0], x26
	add x26, x0, #864
	add x27, x0, #48
	bl {vg_p384_plain_mul_neg}
	add x5, x0, #240
	add x26, x0, #288
	add x27, x0, #336
	bl {vg_p384_plain_add}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #768
	add x27, x0, #240
	bl {vg_p384_plain_mul_wide}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #720
	add x27, x0, #624
	bl {vg_p384_plain_sqr_add}
	add x5, x0, #144
	add x26, x0, #96
	add x27, x0, #624
	bl {vg_p384_plain_add}
	add x26, x0, #864
	mov v22.d[0], x26
	add x26, x0, #720
	add x27, x0, #144
	bl {vg_p384_plain_mul_add}
	add x5, x0, #48
	add x26, x0, #192
	add x27, x0, #912
	bl {vg_p384_plain_sub}
	add x5, x0, #288
	add x26, x0, #96
	add x27, x0, #912
	bl {vg_p384_plain_sub}
	add x5, x0, #336
	add x26, x0, #0
	add x27, x0, #816
	bl {vg_p384_plain_sub}
	add x5, x0, #768
	add x26, x0, #864
	add x27, x0, #816
	bl {vg_p384_plain_sub}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x5, x0, #624
	add x26, x0, #48
	add x27, x0, #48
	bl {vg_p384_plain_add}
	add x5, x0, #720
	add x26, x0, #288
	add x27, x0, #288
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #336
	add x27, x0, #720
	bl {vg_p384_plain_mul}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #768
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #240
	bl {vg_p384_plain_mul}
	add x5, x0, #720
	add x26, x0, #240
	add x27, x0, #240
	bl {vg_p384_plain_add}
	add x26, x0, #768
	mov v22.d[0], x26
	add x26, x0, #672
	add x27, x0, #720
	bl {vg_p384_plain_mul}
	add x5, x0, #624
	add x26, x0, #912
	add x27, x0, #192
	bl {vg_p384_plain_sum_2}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #624
	bl {vg_p384_plain_mul_neg}
	add x5, x0, #672
	add x26, x0, #816
	add x27, x0, #0
	bl {vg_p384_plain_sum_4}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #336
	add x27, x0, #672
	bl {vg_p384_plain_mul_wide}
	add x26, x0, #720
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #240
	bl {vg_p384_plain_sqr_add}
	add x5, x0, #192
	add x26, x0, #720
	add x27, x0, #240
	bl {vg_p384_plain_add}
	add x26, x0, #624
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #192
	bl {vg_p384_plain_mul_add}
	add x5, x0, #0
	add x26, x0, #912
	add x27, x0, #96
	bl {vg_p384_plain_sum_2}
	add x26, x0, #672
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #0
	bl {vg_p384_plain_mul_neg}
	add x5, x0, #240
	add x26, x0, #816
	add x27, x0, #864
	bl {vg_p384_plain_sum_4}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #336
	add x27, x0, #240
	bl {vg_p384_plain_mul_wide}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #672
	bl {vg_p384_plain_sqr_add}
	add x5, x0, #192
	add x26, x0, #144
	add x27, x0, #672
	bl {vg_p384_plain_add}
	add x26, x0, #912
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #192
	bl {vg_p384_plain_mul_add}
	add x5, x0, #96
	add x26, x0, #144
	add x27, x0, #720
	bl {vg_p384_plain_sub}
	add x5, x0, #0
	add x26, x0, #912
	add x27, x0, #624
	bl {vg_p384_plain_sub_2}
	add x26, x0, #816
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #864
	mov v22.d[0], x26
	add x26, x0, #816
	add x27, x0, #96
	bl {vg_p384_plain_mul}
	add x5, x0, #336
	add x26, x0, #96
	add x27, x0, #96
	bl {vg_p384_plain_add}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #768
	add x27, x0, #336
	bl {vg_p384_plain_mul}
	add x5, x0, #240
	add x26, x0, #720
	add x27, x0, #144
	bl {vg_p384_plain_sum_2}
	add x26, x0, #672
	mov v22.d[0], x26
	add x26, x0, #816
	add x27, x0, #240
	bl {vg_p384_plain_mul_neg}
	add x5, x0, #48
	add x26, x0, #624
	add x27, x0, #912
	bl {vg_p384_plain_sum_4}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #864
	add x27, x0, #48
	bl {vg_p384_plain_mul_wide}
	add x26, x0, #480
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #672
	bl {vg_p384_plain_sqr_add}
	add x5, x0, #192
	add x26, x0, #480
	add x27, x0, #672
	bl {vg_p384_plain_add}
	add x26, x0, #528
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_mul_add}
	umov x30, v29.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
