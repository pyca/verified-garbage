// The functions of `src/internal/vg_p224_comb_dbl.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p224_comb_dbl:
	mov r14d, 544
	mov r15d, 544
	mov r13d, 800
	call {vg_p224_add_at}
	mov r14d, 800
	movabs r15, 4612530443357520672
	call {vg_p224_mul_at}
	mov r14d, 800
	movabs r15, 6918373452571214656
	call {vg_p224_mul_at}
	mov r14d, 512
	movabs r15, -9222527611924643008
	call {vg_p224_mul_at}
	mov r14d, 512
	movabs r15, -6916684602710949376
	call {vg_p224_mul_at}
	mov r14d, 928
	mov r15d, 928
	mov r13d, 608
	call {vg_p224_add_at}
	mov r14d, 608
	mov r15d, 928
	mov r13d, 928
	call {vg_p224_add_at}
	mov r14d, 576
	movabs r15, -9222809086901353920
	call {vg_p224_mul_at}
	mov r14d, 1344
	movabs r15, -9222809086901353856
	call {vg_p224_mul_at}
	mov r14d, 928
	mov r15d, 640
	mov r13d, 928
	call {vg_p224_add_at}
	mov r14d, 832
	movabs r15, -6916966077687659968
	call {vg_p224_mul_at}
	mov r14d, 864
	movabs r15, 1125899906843584
	call {vg_p224_mul_at}
	mov r14d, 928
	movabs r15, 6918091977594504096
	call {vg_p224_mul_at}
	mov r14d, 608
	mov r15d, 896
	mov r13d, 608
	call {vg_p224_sub_at}
	mov r14d, 608
	mov r15d, 896
	mov r13d, 608
	call {vg_p224_sub_at}
	mov r14d, 896
	mov r15d, 608
	mov r13d, 896
	call {vg_p224_sub_at}
	mov r14d, 928
	movabs r15, -9222527611924642944
	call {vg_p224_mul_at}
	mov r14d, 864
	movabs r15, 6918373452571214368
	call {vg_p224_mul_at}
	mov r14d, 896
	mov r15d, 864
	mov r13d, 640
	call {vg_p224_sub_at}
	ret
	.p2align 6
