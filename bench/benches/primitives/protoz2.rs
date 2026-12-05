//! A prototype that only measures speed (the `benchmarking` skill). Unproven
//! code, written by a script; never merged.

use criterion::Criterion;

pub const USES: &[&str] = &["ecdh_p521"];

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
.p2align 4
.global protoz2_calib
protoz2_calib:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoz2_w_base
protoz2_w_base:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x26, x0, #48
	add x27, x0, #96
	add x28, x0, #144
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x1, [x26, #0]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	ldr x1, [x26, #8]
	mul x2, x1, x8
	adds x22, x22, x2
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x26, #16]
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x2, x1, x10
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	adc x21, x21, x2
	ldr x1, [x26, #24]
	mul x2, x1, x8
	adds x11, x11, x2
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x26, #32]
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	adc x5, x5, x2
	ldr x1, [x26, #40]
	mul x2, x1, x8
	adds x13, x13, x2
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	stp x17, x22, [x0, #384]
	stp x23, x11, [x0, #400]
	stp x12, x13, [x0, #416]
	stp x14, x15, [x0, #432]
	stp x21, x4, [x0, #448]
	stp x5, x6, [x0, #464]
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoz2_w_h0
protoz2_w_h0:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x26, x0, #48
	add x27, x0, #96
	add x28, x0, #144
	ldr x1, [x26, #0]
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x27, [x26, #8]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x3, x1, x9
	adcs x23, x23, x3
	umulh x19, x1, x10
	adcs x11, x11, x19
	umulh x20, x1, x16
	adcs x12, x12, x20
	umulh x29, x1, x24
	adcs x13, x13, x29
	umulh x2, x1, x25
	ldr x1, [x26, #16]
	adc x14, x2, x7
	mul x3, x27, x8
	adds x22, x22, x3
	mul x19, x27, x9
	adcs x23, x23, x19
	mul x20, x27, x10
	adcs x11, x11, x20
	mul x29, x27, x16
	adcs x12, x12, x29
	mul x2, x27, x24
	adcs x13, x13, x2
	mul x3, x27, x25
	adcs x14, x14, x3
	adc x15, x7, x7
	umulh x19, x27, x8
	adds x23, x23, x19
	umulh x20, x27, x9
	adcs x11, x11, x20
	umulh x29, x27, x10
	adcs x12, x12, x29
	umulh x2, x27, x16
	adcs x13, x13, x2
	umulh x3, x27, x24
	adcs x14, x14, x3
	umulh x19, x27, x25
	ldr x27, [x26, #24]
	adc x15, x15, x19
	mul x20, x1, x8
	adds x23, x23, x20
	mul x29, x1, x9
	adcs x11, x11, x29
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x3, x1, x16
	adcs x13, x13, x3
	mul x19, x1, x24
	adcs x14, x14, x19
	mul x20, x1, x25
	adcs x15, x15, x20
	adc x21, x7, x7
	umulh x29, x1, x8
	adds x11, x11, x29
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x3, x1, x10
	adcs x13, x13, x3
	umulh x19, x1, x16
	adcs x14, x14, x19
	umulh x20, x1, x24
	adcs x15, x15, x20
	umulh x29, x1, x25
	ldr x1, [x26, #32]
	adc x21, x21, x29
	mul x2, x27, x8
	adds x11, x11, x2
	mul x3, x27, x9
	adcs x12, x12, x3
	mul x19, x27, x10
	adcs x13, x13, x19
	mul x20, x27, x16
	adcs x14, x14, x20
	mul x29, x27, x24
	adcs x15, x15, x29
	mul x2, x27, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x3, x27, x8
	adds x12, x12, x3
	umulh x19, x27, x9
	adcs x13, x13, x19
	umulh x20, x27, x10
	adcs x14, x14, x20
	umulh x29, x27, x16
	adcs x15, x15, x29
	umulh x2, x27, x24
	adcs x21, x21, x2
	umulh x3, x27, x25
	ldr x27, [x26, #40]
	adc x4, x4, x3
	mul x19, x1, x8
	adds x12, x12, x19
	mul x20, x1, x9
	adcs x13, x13, x20
	mul x29, x1, x10
	adcs x14, x14, x29
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x3, x1, x24
	adcs x21, x21, x3
	mul x19, x1, x25
	adcs x4, x4, x19
	adc x5, x7, x7
	umulh x20, x1, x8
	adds x13, x13, x20
	umulh x29, x1, x9
	adcs x14, x14, x29
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x3, x1, x16
	adcs x21, x21, x3
	umulh x19, x1, x24
	adcs x4, x4, x19
	umulh x20, x1, x25
	adc x5, x5, x20
	mul x29, x27, x8
	adds x13, x13, x29
	mul x2, x27, x9
	adcs x14, x14, x2
	mul x3, x27, x10
	adcs x15, x15, x3
	mul x19, x27, x16
	adcs x21, x21, x19
	mul x20, x27, x24
	adcs x4, x4, x20
	mul x29, x27, x25
	adcs x5, x5, x29
	adc x6, x7, x7
	umulh x2, x27, x8
	adds x14, x14, x2
	umulh x3, x27, x9
	adcs x15, x15, x3
	umulh x19, x27, x10
	adcs x21, x21, x19
	umulh x20, x27, x16
	adcs x4, x4, x20
	umulh x29, x27, x24
	adcs x5, x5, x29
	umulh x2, x27, x25
	adc x6, x6, x2
	stp x17, x22, [x0, #384]
	stp x23, x11, [x0, #400]
	stp x12, x13, [x0, #416]
	stp x14, x15, [x0, #432]
	stp x21, x4, [x0, #448]
	stp x5, x6, [x0, #464]
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoz2_w_h2
protoz2_w_h2:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x26, x0, #48
	add x27, x0, #96
	add x28, x0, #144
	ldr x1, [x26, #0]
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x27, [x26, #8]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	umulh x3, x1, x9
	umulh x19, x1, x10
	adds x22, x22, x2
	umulh x20, x1, x16
	adcs x23, x23, x3
	umulh x29, x1, x24
	adcs x11, x11, x19
	umulh x2, x1, x25
	adcs x12, x12, x20
	mul x3, x27, x8
	adcs x13, x13, x29
	ldr x1, [x26, #16]
	mul x19, x27, x9
	adc x14, x2, x7
	mul x20, x27, x10
	adds x22, x22, x3
	mul x29, x27, x16
	adcs x23, x23, x19
	mul x2, x27, x24
	adcs x11, x11, x20
	mul x3, x27, x25
	adcs x12, x12, x29
	umulh x19, x27, x8
	adcs x13, x13, x2
	umulh x20, x27, x9
	adcs x14, x14, x3
	adc x15, x7, x7
	umulh x29, x27, x10
	adds x23, x23, x19
	umulh x2, x27, x16
	adcs x11, x11, x20
	umulh x3, x27, x24
	adcs x12, x12, x29
	umulh x19, x27, x25
	adcs x13, x13, x2
	mul x20, x1, x8
	adcs x14, x14, x3
	ldr x27, [x26, #24]
	mul x29, x1, x9
	adc x15, x15, x19
	mul x2, x1, x10
	adds x23, x23, x20
	mul x3, x1, x16
	adcs x11, x11, x29
	mul x19, x1, x24
	adcs x12, x12, x2
	mul x20, x1, x25
	adcs x13, x13, x3
	umulh x29, x1, x8
	adcs x14, x14, x19
	umulh x2, x1, x9
	adcs x15, x15, x20
	adc x21, x7, x7
	umulh x3, x1, x10
	adds x11, x11, x29
	umulh x19, x1, x16
	adcs x12, x12, x2
	umulh x20, x1, x24
	adcs x13, x13, x3
	umulh x29, x1, x25
	adcs x14, x14, x19
	mul x2, x27, x8
	adcs x15, x15, x20
	ldr x1, [x26, #32]
	mul x3, x27, x9
	adc x21, x21, x29
	mul x19, x27, x10
	adds x11, x11, x2
	mul x20, x27, x16
	adcs x12, x12, x3
	mul x29, x27, x24
	adcs x13, x13, x19
	mul x2, x27, x25
	adcs x14, x14, x20
	umulh x3, x27, x8
	adcs x15, x15, x29
	umulh x19, x27, x9
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x20, x27, x10
	adds x12, x12, x3
	umulh x29, x27, x16
	adcs x13, x13, x19
	umulh x2, x27, x24
	adcs x14, x14, x20
	umulh x3, x27, x25
	adcs x15, x15, x29
	mul x19, x1, x8
	adcs x21, x21, x2
	ldr x27, [x26, #40]
	mul x20, x1, x9
	adc x4, x4, x3
	mul x29, x1, x10
	adds x12, x12, x19
	mul x2, x1, x16
	adcs x13, x13, x20
	mul x3, x1, x24
	adcs x14, x14, x29
	mul x19, x1, x25
	adcs x15, x15, x2
	umulh x20, x1, x8
	adcs x21, x21, x3
	umulh x29, x1, x9
	adcs x4, x4, x19
	adc x5, x7, x7
	umulh x2, x1, x10
	adds x13, x13, x20
	umulh x3, x1, x16
	adcs x14, x14, x29
	umulh x19, x1, x24
	adcs x15, x15, x2
	umulh x20, x1, x25
	adcs x21, x21, x3
	mul x29, x27, x8
	adcs x4, x4, x19
	mul x2, x27, x9
	adc x5, x5, x20
	mul x3, x27, x10
	adds x13, x13, x29
	mul x19, x27, x16
	adcs x14, x14, x2
	mul x20, x27, x24
	adcs x15, x15, x3
	mul x29, x27, x25
	adcs x21, x21, x19
	umulh x2, x27, x8
	adcs x4, x4, x20
	umulh x3, x27, x9
	adcs x5, x5, x29
	adc x6, x7, x7
	umulh x19, x27, x10
	adds x14, x14, x2
	umulh x20, x27, x16
	adcs x15, x15, x3
	umulh x29, x27, x24
	adcs x21, x21, x19
	umulh x2, x27, x25
	adcs x4, x4, x20
	adcs x5, x5, x29
	adc x6, x6, x2
	stp x17, x22, [x0, #384]
	stp x23, x11, [x0, #400]
	stp x12, x13, [x0, #416]
	stp x14, x15, [x0, #432]
	stp x21, x4, [x0, #448]
	stp x5, x6, [x0, #464]
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoz2_w_h4
protoz2_w_h4:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x26, x0, #48
	add x27, x0, #96
	add x28, x0, #144
	ldr x1, [x26, #0]
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x27, [x26, #8]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	umulh x3, x1, x9
	umulh x19, x1, x10
	umulh x20, x1, x16
	umulh x29, x1, x24
	adds x22, x22, x2
	umulh x2, x1, x25
	adcs x23, x23, x3
	mul x3, x27, x8
	adcs x11, x11, x19
	mul x19, x27, x9
	adcs x12, x12, x20
	mul x20, x27, x10
	adcs x13, x13, x29
	ldr x1, [x26, #16]
	mul x29, x27, x16
	adc x14, x2, x7
	mul x2, x27, x24
	adds x22, x22, x3
	mul x3, x27, x25
	adcs x23, x23, x19
	umulh x19, x27, x8
	adcs x11, x11, x20
	umulh x20, x27, x9
	adcs x12, x12, x29
	umulh x29, x27, x10
	adcs x13, x13, x2
	umulh x2, x27, x16
	adcs x14, x14, x3
	adc x15, x7, x7
	umulh x3, x27, x24
	adds x23, x23, x19
	umulh x19, x27, x25
	adcs x11, x11, x20
	mul x20, x1, x8
	adcs x12, x12, x29
	mul x29, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x3
	ldr x27, [x26, #24]
	mul x3, x1, x16
	adc x15, x15, x19
	mul x19, x1, x24
	adds x23, x23, x20
	mul x20, x1, x25
	adcs x11, x11, x29
	umulh x29, x1, x8
	adcs x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x3
	umulh x3, x1, x10
	adcs x14, x14, x19
	umulh x19, x1, x16
	adcs x15, x15, x20
	adc x21, x7, x7
	umulh x20, x1, x24
	adds x11, x11, x29
	umulh x29, x1, x25
	adcs x12, x12, x2
	mul x2, x27, x8
	adcs x13, x13, x3
	mul x3, x27, x9
	adcs x14, x14, x19
	mul x19, x27, x10
	adcs x15, x15, x20
	ldr x1, [x26, #32]
	mul x20, x27, x16
	adc x21, x21, x29
	mul x29, x27, x24
	adds x11, x11, x2
	mul x2, x27, x25
	adcs x12, x12, x3
	umulh x3, x27, x8
	adcs x13, x13, x19
	umulh x19, x27, x9
	adcs x14, x14, x20
	umulh x20, x27, x10
	adcs x15, x15, x29
	umulh x29, x27, x16
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x27, x24
	adds x12, x12, x3
	umulh x3, x27, x25
	adcs x13, x13, x19
	mul x19, x1, x8
	adcs x14, x14, x20
	mul x20, x1, x9
	adcs x15, x15, x29
	mul x29, x1, x10
	adcs x21, x21, x2
	ldr x27, [x26, #40]
	mul x2, x1, x16
	adc x4, x4, x3
	mul x3, x1, x24
	adds x12, x12, x19
	mul x19, x1, x25
	adcs x13, x13, x20
	umulh x20, x1, x8
	adcs x14, x14, x29
	umulh x29, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x3
	umulh x3, x1, x16
	adcs x4, x4, x19
	adc x5, x7, x7
	umulh x19, x1, x24
	adds x13, x13, x20
	umulh x20, x1, x25
	adcs x14, x14, x29
	mul x29, x27, x8
	adcs x15, x15, x2
	mul x2, x27, x9
	adcs x21, x21, x3
	mul x3, x27, x10
	adcs x4, x4, x19
	mul x19, x27, x16
	adc x5, x5, x20
	mul x20, x27, x24
	adds x13, x13, x29
	mul x29, x27, x25
	adcs x14, x14, x2
	umulh x2, x27, x8
	adcs x15, x15, x3
	umulh x3, x27, x9
	adcs x21, x21, x19
	umulh x19, x27, x10
	adcs x4, x4, x20
	umulh x20, x27, x16
	adcs x5, x5, x29
	adc x6, x7, x7
	umulh x29, x27, x24
	adds x14, x14, x2
	umulh x2, x27, x25
	adcs x15, x15, x3
	adcs x21, x21, x19
	adcs x4, x4, x20
	adcs x5, x5, x29
	adc x6, x6, x2
	stp x17, x22, [x0, #384]
	stp x23, x11, [x0, #400]
	stp x12, x13, [x0, #416]
	stp x14, x15, [x0, #432]
	stp x21, x4, [x0, #448]
	stp x5, x6, [x0, #464]
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoz2_w_n2
protoz2_w_n2:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x26, x0, #48
	add x27, x0, #96
	add x28, x0, #144
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x1, [x26, #0]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	umulh x3, x1, x9
	umulh x19, x1, x10
	adds x22, x22, x2
	umulh x20, x1, x16
	adcs x23, x23, x3
	umulh x29, x1, x24
	adcs x11, x11, x19
	umulh x2, x1, x25
	adcs x12, x12, x20
	adcs x13, x13, x29
	adc x14, x2, x7
	ldr x27, [x26, #8]
	mul x3, x27, x8
	mul x19, x27, x9
	mul x20, x27, x10
	adds x22, x22, x3
	mul x29, x27, x16
	adcs x23, x23, x19
	mul x2, x27, x24
	adcs x11, x11, x20
	mul x3, x27, x25
	adcs x12, x12, x29
	umulh x19, x27, x8
	adcs x13, x13, x2
	umulh x20, x27, x9
	adcs x14, x14, x3
	adc x15, x7, x7
	umulh x29, x27, x10
	adds x23, x23, x19
	umulh x2, x27, x16
	adcs x11, x11, x20
	umulh x3, x27, x24
	adcs x12, x12, x29
	umulh x19, x27, x25
	adcs x13, x13, x2
	adcs x14, x14, x3
	adc x15, x15, x19
	ldr x1, [x26, #16]
	mul x20, x1, x8
	mul x29, x1, x9
	mul x2, x1, x10
	adds x23, x23, x20
	mul x3, x1, x16
	adcs x11, x11, x29
	mul x19, x1, x24
	adcs x12, x12, x2
	mul x20, x1, x25
	adcs x13, x13, x3
	umulh x29, x1, x8
	adcs x14, x14, x19
	umulh x2, x1, x9
	adcs x15, x15, x20
	adc x21, x7, x7
	umulh x3, x1, x10
	adds x11, x11, x29
	umulh x19, x1, x16
	adcs x12, x12, x2
	umulh x20, x1, x24
	adcs x13, x13, x3
	umulh x29, x1, x25
	adcs x14, x14, x19
	adcs x15, x15, x20
	adc x21, x21, x29
	ldr x27, [x26, #24]
	mul x2, x27, x8
	mul x3, x27, x9
	mul x19, x27, x10
	adds x11, x11, x2
	mul x20, x27, x16
	adcs x12, x12, x3
	mul x29, x27, x24
	adcs x13, x13, x19
	mul x2, x27, x25
	adcs x14, x14, x20
	umulh x3, x27, x8
	adcs x15, x15, x29
	umulh x19, x27, x9
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x20, x27, x10
	adds x12, x12, x3
	umulh x29, x27, x16
	adcs x13, x13, x19
	umulh x2, x27, x24
	adcs x14, x14, x20
	umulh x3, x27, x25
	adcs x15, x15, x29
	adcs x21, x21, x2
	adc x4, x4, x3
	ldr x1, [x26, #32]
	mul x19, x1, x8
	mul x20, x1, x9
	mul x29, x1, x10
	adds x12, x12, x19
	mul x2, x1, x16
	adcs x13, x13, x20
	mul x3, x1, x24
	adcs x14, x14, x29
	mul x19, x1, x25
	adcs x15, x15, x2
	umulh x20, x1, x8
	adcs x21, x21, x3
	umulh x29, x1, x9
	adcs x4, x4, x19
	adc x5, x7, x7
	umulh x2, x1, x10
	adds x13, x13, x20
	umulh x3, x1, x16
	adcs x14, x14, x29
	umulh x19, x1, x24
	adcs x15, x15, x2
	umulh x20, x1, x25
	adcs x21, x21, x3
	adcs x4, x4, x19
	adc x5, x5, x20
	ldr x27, [x26, #40]
	mul x29, x27, x8
	mul x2, x27, x9
	mul x3, x27, x10
	adds x13, x13, x29
	mul x19, x27, x16
	adcs x14, x14, x2
	mul x20, x27, x24
	adcs x15, x15, x3
	mul x29, x27, x25
	adcs x21, x21, x19
	umulh x2, x27, x8
	adcs x4, x4, x20
	umulh x3, x27, x9
	adcs x5, x5, x29
	adc x6, x7, x7
	umulh x19, x27, x10
	adds x14, x14, x2
	umulh x20, x27, x16
	adcs x15, x15, x3
	umulh x29, x27, x24
	adcs x21, x21, x19
	umulh x2, x27, x25
	adcs x4, x4, x20
	adcs x5, x5, x29
	adc x6, x6, x2
	stp x17, x22, [x0, #384]
	stp x23, x11, [x0, #400]
	stp x12, x13, [x0, #416]
	stp x14, x15, [x0, #432]
	stp x21, x4, [x0, #448]
	stp x5, x6, [x0, #464]
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoz2_m_base
protoz2_m_base:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x26, x0, #48
	add x27, x0, #96
	add x28, x0, #144
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x1, [x26, #0]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	ldr x1, [x26, #8]
	mul x2, x1, x8
	adds x22, x22, x2
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x26, #16]
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x2, x1, x10
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	adc x21, x21, x2
	ldr x1, [x26, #24]
	mul x2, x1, x8
	adds x11, x11, x2
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x26, #32]
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	adc x5, x5, x2
	ldr x1, [x26, #40]
	mul x2, x1, x8
	adds x13, x13, x2
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoz2_m_h0
protoz2_m_h0:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x26, x0, #48
	add x27, x0, #96
	add x28, x0, #144
	ldr x1, [x26, #0]
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x27, [x26, #8]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x3, x1, x9
	adcs x23, x23, x3
	umulh x19, x1, x10
	adcs x11, x11, x19
	umulh x20, x1, x16
	adcs x12, x12, x20
	umulh x29, x1, x24
	adcs x13, x13, x29
	umulh x2, x1, x25
	ldr x1, [x26, #16]
	adc x14, x2, x7
	mul x3, x27, x8
	adds x22, x22, x3
	mul x19, x27, x9
	adcs x23, x23, x19
	mul x20, x27, x10
	adcs x11, x11, x20
	mul x29, x27, x16
	adcs x12, x12, x29
	mul x2, x27, x24
	adcs x13, x13, x2
	mul x3, x27, x25
	adcs x14, x14, x3
	adc x15, x7, x7
	umulh x19, x27, x8
	adds x23, x23, x19
	umulh x20, x27, x9
	adcs x11, x11, x20
	umulh x29, x27, x10
	adcs x12, x12, x29
	umulh x2, x27, x16
	adcs x13, x13, x2
	umulh x3, x27, x24
	adcs x14, x14, x3
	umulh x19, x27, x25
	ldr x27, [x26, #24]
	adc x15, x15, x19
	mul x20, x1, x8
	adds x23, x23, x20
	mul x29, x1, x9
	adcs x11, x11, x29
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x3, x1, x16
	adcs x13, x13, x3
	mul x19, x1, x24
	adcs x14, x14, x19
	mul x20, x1, x25
	adcs x15, x15, x20
	adc x21, x7, x7
	umulh x29, x1, x8
	adds x11, x11, x29
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x3, x1, x10
	adcs x13, x13, x3
	umulh x19, x1, x16
	adcs x14, x14, x19
	umulh x20, x1, x24
	adcs x15, x15, x20
	umulh x29, x1, x25
	ldr x1, [x26, #32]
	adc x21, x21, x29
	mul x2, x27, x8
	adds x11, x11, x2
	mul x3, x27, x9
	adcs x12, x12, x3
	mul x19, x27, x10
	adcs x13, x13, x19
	mul x20, x27, x16
	adcs x14, x14, x20
	mul x29, x27, x24
	adcs x15, x15, x29
	mul x2, x27, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x3, x27, x8
	adds x12, x12, x3
	umulh x19, x27, x9
	adcs x13, x13, x19
	umulh x20, x27, x10
	adcs x14, x14, x20
	umulh x29, x27, x16
	adcs x15, x15, x29
	umulh x2, x27, x24
	adcs x21, x21, x2
	umulh x3, x27, x25
	ldr x27, [x26, #40]
	adc x4, x4, x3
	mul x19, x1, x8
	adds x12, x12, x19
	mul x20, x1, x9
	adcs x13, x13, x20
	mul x29, x1, x10
	adcs x14, x14, x29
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x3, x1, x24
	adcs x21, x21, x3
	mul x19, x1, x25
	adcs x4, x4, x19
	adc x5, x7, x7
	umulh x20, x1, x8
	adds x13, x13, x20
	umulh x29, x1, x9
	adcs x14, x14, x29
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x3, x1, x16
	adcs x21, x21, x3
	umulh x19, x1, x24
	adcs x4, x4, x19
	umulh x20, x1, x25
	adc x5, x5, x20
	mul x29, x27, x8
	adds x13, x13, x29
	mul x2, x27, x9
	adcs x14, x14, x2
	mul x3, x27, x10
	adcs x15, x15, x3
	mul x19, x27, x16
	adcs x21, x21, x19
	mul x20, x27, x24
	adcs x4, x4, x20
	mul x29, x27, x25
	adcs x5, x5, x29
	adc x6, x7, x7
	umulh x2, x27, x8
	adds x14, x14, x2
	umulh x3, x27, x9
	adcs x15, x15, x3
	umulh x19, x27, x10
	adcs x21, x21, x19
	umulh x20, x27, x16
	adcs x4, x4, x20
	umulh x29, x27, x24
	adcs x5, x5, x29
	umulh x2, x27, x25
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoz2_m_h2
protoz2_m_h2:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x26, x0, #48
	add x27, x0, #96
	add x28, x0, #144
	ldr x1, [x26, #0]
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x27, [x26, #8]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	umulh x3, x1, x9
	umulh x19, x1, x10
	adds x22, x22, x2
	umulh x20, x1, x16
	adcs x23, x23, x3
	umulh x29, x1, x24
	adcs x11, x11, x19
	umulh x2, x1, x25
	adcs x12, x12, x20
	mul x3, x27, x8
	adcs x13, x13, x29
	ldr x1, [x26, #16]
	mul x19, x27, x9
	adc x14, x2, x7
	mul x20, x27, x10
	adds x22, x22, x3
	mul x29, x27, x16
	adcs x23, x23, x19
	mul x2, x27, x24
	adcs x11, x11, x20
	mul x3, x27, x25
	adcs x12, x12, x29
	umulh x19, x27, x8
	adcs x13, x13, x2
	umulh x20, x27, x9
	adcs x14, x14, x3
	adc x15, x7, x7
	umulh x29, x27, x10
	adds x23, x23, x19
	umulh x2, x27, x16
	adcs x11, x11, x20
	umulh x3, x27, x24
	adcs x12, x12, x29
	umulh x19, x27, x25
	adcs x13, x13, x2
	mul x20, x1, x8
	adcs x14, x14, x3
	ldr x27, [x26, #24]
	mul x29, x1, x9
	adc x15, x15, x19
	mul x2, x1, x10
	adds x23, x23, x20
	mul x3, x1, x16
	adcs x11, x11, x29
	mul x19, x1, x24
	adcs x12, x12, x2
	mul x20, x1, x25
	adcs x13, x13, x3
	umulh x29, x1, x8
	adcs x14, x14, x19
	umulh x2, x1, x9
	adcs x15, x15, x20
	adc x21, x7, x7
	umulh x3, x1, x10
	adds x11, x11, x29
	umulh x19, x1, x16
	adcs x12, x12, x2
	umulh x20, x1, x24
	adcs x13, x13, x3
	umulh x29, x1, x25
	adcs x14, x14, x19
	mul x2, x27, x8
	adcs x15, x15, x20
	ldr x1, [x26, #32]
	mul x3, x27, x9
	adc x21, x21, x29
	mul x19, x27, x10
	adds x11, x11, x2
	mul x20, x27, x16
	adcs x12, x12, x3
	mul x29, x27, x24
	adcs x13, x13, x19
	mul x2, x27, x25
	adcs x14, x14, x20
	umulh x3, x27, x8
	adcs x15, x15, x29
	umulh x19, x27, x9
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x20, x27, x10
	adds x12, x12, x3
	umulh x29, x27, x16
	adcs x13, x13, x19
	umulh x2, x27, x24
	adcs x14, x14, x20
	umulh x3, x27, x25
	adcs x15, x15, x29
	mul x19, x1, x8
	adcs x21, x21, x2
	ldr x27, [x26, #40]
	mul x20, x1, x9
	adc x4, x4, x3
	mul x29, x1, x10
	adds x12, x12, x19
	mul x2, x1, x16
	adcs x13, x13, x20
	mul x3, x1, x24
	adcs x14, x14, x29
	mul x19, x1, x25
	adcs x15, x15, x2
	umulh x20, x1, x8
	adcs x21, x21, x3
	umulh x29, x1, x9
	adcs x4, x4, x19
	adc x5, x7, x7
	umulh x2, x1, x10
	adds x13, x13, x20
	umulh x3, x1, x16
	adcs x14, x14, x29
	umulh x19, x1, x24
	adcs x15, x15, x2
	umulh x20, x1, x25
	adcs x21, x21, x3
	mul x29, x27, x8
	adcs x4, x4, x19
	mul x2, x27, x9
	adc x5, x5, x20
	mul x3, x27, x10
	adds x13, x13, x29
	mul x19, x27, x16
	adcs x14, x14, x2
	mul x20, x27, x24
	adcs x15, x15, x3
	mul x29, x27, x25
	adcs x21, x21, x19
	umulh x2, x27, x8
	adcs x4, x4, x20
	umulh x3, x27, x9
	adcs x5, x5, x29
	adc x6, x7, x7
	umulh x19, x27, x10
	adds x14, x14, x2
	umulh x20, x27, x16
	adcs x15, x15, x3
	umulh x29, x27, x24
	adcs x21, x21, x19
	umulh x2, x27, x25
	adcs x4, x4, x20
	adcs x5, x5, x29
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoz2_m_h4
protoz2_m_h4:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x26, x0, #48
	add x27, x0, #96
	add x28, x0, #144
	ldr x1, [x26, #0]
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x27, [x26, #8]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	umulh x3, x1, x9
	umulh x19, x1, x10
	umulh x20, x1, x16
	umulh x29, x1, x24
	adds x22, x22, x2
	umulh x2, x1, x25
	adcs x23, x23, x3
	mul x3, x27, x8
	adcs x11, x11, x19
	mul x19, x27, x9
	adcs x12, x12, x20
	mul x20, x27, x10
	adcs x13, x13, x29
	ldr x1, [x26, #16]
	mul x29, x27, x16
	adc x14, x2, x7
	mul x2, x27, x24
	adds x22, x22, x3
	mul x3, x27, x25
	adcs x23, x23, x19
	umulh x19, x27, x8
	adcs x11, x11, x20
	umulh x20, x27, x9
	adcs x12, x12, x29
	umulh x29, x27, x10
	adcs x13, x13, x2
	umulh x2, x27, x16
	adcs x14, x14, x3
	adc x15, x7, x7
	umulh x3, x27, x24
	adds x23, x23, x19
	umulh x19, x27, x25
	adcs x11, x11, x20
	mul x20, x1, x8
	adcs x12, x12, x29
	mul x29, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x3
	ldr x27, [x26, #24]
	mul x3, x1, x16
	adc x15, x15, x19
	mul x19, x1, x24
	adds x23, x23, x20
	mul x20, x1, x25
	adcs x11, x11, x29
	umulh x29, x1, x8
	adcs x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x3
	umulh x3, x1, x10
	adcs x14, x14, x19
	umulh x19, x1, x16
	adcs x15, x15, x20
	adc x21, x7, x7
	umulh x20, x1, x24
	adds x11, x11, x29
	umulh x29, x1, x25
	adcs x12, x12, x2
	mul x2, x27, x8
	adcs x13, x13, x3
	mul x3, x27, x9
	adcs x14, x14, x19
	mul x19, x27, x10
	adcs x15, x15, x20
	ldr x1, [x26, #32]
	mul x20, x27, x16
	adc x21, x21, x29
	mul x29, x27, x24
	adds x11, x11, x2
	mul x2, x27, x25
	adcs x12, x12, x3
	umulh x3, x27, x8
	adcs x13, x13, x19
	umulh x19, x27, x9
	adcs x14, x14, x20
	umulh x20, x27, x10
	adcs x15, x15, x29
	umulh x29, x27, x16
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x27, x24
	adds x12, x12, x3
	umulh x3, x27, x25
	adcs x13, x13, x19
	mul x19, x1, x8
	adcs x14, x14, x20
	mul x20, x1, x9
	adcs x15, x15, x29
	mul x29, x1, x10
	adcs x21, x21, x2
	ldr x27, [x26, #40]
	mul x2, x1, x16
	adc x4, x4, x3
	mul x3, x1, x24
	adds x12, x12, x19
	mul x19, x1, x25
	adcs x13, x13, x20
	umulh x20, x1, x8
	adcs x14, x14, x29
	umulh x29, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x3
	umulh x3, x1, x16
	adcs x4, x4, x19
	adc x5, x7, x7
	umulh x19, x1, x24
	adds x13, x13, x20
	umulh x20, x1, x25
	adcs x14, x14, x29
	mul x29, x27, x8
	adcs x15, x15, x2
	mul x2, x27, x9
	adcs x21, x21, x3
	mul x3, x27, x10
	adcs x4, x4, x19
	mul x19, x27, x16
	adc x5, x5, x20
	mul x20, x27, x24
	adds x13, x13, x29
	mul x29, x27, x25
	adcs x14, x14, x2
	umulh x2, x27, x8
	adcs x15, x15, x3
	umulh x3, x27, x9
	adcs x21, x21, x19
	umulh x19, x27, x10
	adcs x4, x4, x20
	umulh x20, x27, x16
	adcs x5, x5, x29
	adc x6, x7, x7
	umulh x29, x27, x24
	adds x14, x14, x2
	umulh x2, x27, x25
	adcs x15, x15, x3
	adcs x21, x21, x19
	adcs x4, x4, x20
	adcs x5, x5, x29
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoz2_m_n2
protoz2_m_n2:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x26, x0, #48
	add x27, x0, #96
	add x28, x0, #144
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x1, [x26, #0]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	umulh x3, x1, x9
	umulh x19, x1, x10
	adds x22, x22, x2
	umulh x20, x1, x16
	adcs x23, x23, x3
	umulh x29, x1, x24
	adcs x11, x11, x19
	umulh x2, x1, x25
	adcs x12, x12, x20
	adcs x13, x13, x29
	adc x14, x2, x7
	ldr x27, [x26, #8]
	mul x3, x27, x8
	mul x19, x27, x9
	mul x20, x27, x10
	adds x22, x22, x3
	mul x29, x27, x16
	adcs x23, x23, x19
	mul x2, x27, x24
	adcs x11, x11, x20
	mul x3, x27, x25
	adcs x12, x12, x29
	umulh x19, x27, x8
	adcs x13, x13, x2
	umulh x20, x27, x9
	adcs x14, x14, x3
	adc x15, x7, x7
	umulh x29, x27, x10
	adds x23, x23, x19
	umulh x2, x27, x16
	adcs x11, x11, x20
	umulh x3, x27, x24
	adcs x12, x12, x29
	umulh x19, x27, x25
	adcs x13, x13, x2
	adcs x14, x14, x3
	adc x15, x15, x19
	ldr x1, [x26, #16]
	mul x20, x1, x8
	mul x29, x1, x9
	mul x2, x1, x10
	adds x23, x23, x20
	mul x3, x1, x16
	adcs x11, x11, x29
	mul x19, x1, x24
	adcs x12, x12, x2
	mul x20, x1, x25
	adcs x13, x13, x3
	umulh x29, x1, x8
	adcs x14, x14, x19
	umulh x2, x1, x9
	adcs x15, x15, x20
	adc x21, x7, x7
	umulh x3, x1, x10
	adds x11, x11, x29
	umulh x19, x1, x16
	adcs x12, x12, x2
	umulh x20, x1, x24
	adcs x13, x13, x3
	umulh x29, x1, x25
	adcs x14, x14, x19
	adcs x15, x15, x20
	adc x21, x21, x29
	ldr x27, [x26, #24]
	mul x2, x27, x8
	mul x3, x27, x9
	mul x19, x27, x10
	adds x11, x11, x2
	mul x20, x27, x16
	adcs x12, x12, x3
	mul x29, x27, x24
	adcs x13, x13, x19
	mul x2, x27, x25
	adcs x14, x14, x20
	umulh x3, x27, x8
	adcs x15, x15, x29
	umulh x19, x27, x9
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x20, x27, x10
	adds x12, x12, x3
	umulh x29, x27, x16
	adcs x13, x13, x19
	umulh x2, x27, x24
	adcs x14, x14, x20
	umulh x3, x27, x25
	adcs x15, x15, x29
	adcs x21, x21, x2
	adc x4, x4, x3
	ldr x1, [x26, #32]
	mul x19, x1, x8
	mul x20, x1, x9
	mul x29, x1, x10
	adds x12, x12, x19
	mul x2, x1, x16
	adcs x13, x13, x20
	mul x3, x1, x24
	adcs x14, x14, x29
	mul x19, x1, x25
	adcs x15, x15, x2
	umulh x20, x1, x8
	adcs x21, x21, x3
	umulh x29, x1, x9
	adcs x4, x4, x19
	adc x5, x7, x7
	umulh x2, x1, x10
	adds x13, x13, x20
	umulh x3, x1, x16
	adcs x14, x14, x29
	umulh x19, x1, x24
	adcs x15, x15, x2
	umulh x20, x1, x25
	adcs x21, x21, x3
	adcs x4, x4, x19
	adc x5, x5, x20
	ldr x27, [x26, #40]
	mul x29, x27, x8
	mul x2, x27, x9
	mul x3, x27, x10
	adds x13, x13, x29
	mul x19, x27, x16
	adcs x14, x14, x2
	mul x20, x27, x24
	adcs x15, x15, x3
	mul x29, x27, x25
	adcs x21, x21, x19
	umulh x2, x27, x8
	adcs x4, x4, x20
	umulh x3, x27, x9
	adcs x5, x5, x29
	adc x6, x7, x7
	umulh x19, x27, x10
	adds x14, x14, x2
	umulh x20, x27, x16
	adcs x15, x15, x3
	umulh x29, x27, x24
	adcs x21, x21, x19
	umulh x2, x27, x25
	adcs x4, x4, x20
	adcs x5, x5, x29
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
"#
);

#[cfg(target_arch = "aarch64")]
unsafe extern "C" {
    fn protoz2_calib(buf: *mut u64, iters: u64);
    fn protoz2_w_base(buf: *mut u64, iters: u64);
    fn protoz2_w_h0(buf: *mut u64, iters: u64);
    fn protoz2_w_h2(buf: *mut u64, iters: u64);
    fn protoz2_w_h4(buf: *mut u64, iters: u64);
    fn protoz2_w_n2(buf: *mut u64, iters: u64);
    fn protoz2_m_base(buf: *mut u64, iters: u64);
    fn protoz2_m_h0(buf: *mut u64, iters: u64);
    fn protoz2_m_h2(buf: *mut u64, iters: u64);
    fn protoz2_m_h4(buf: *mut u64, iters: u64);
    fn protoz2_m_n2(buf: *mut u64, iters: u64);
}

#[cfg(target_arch = "aarch64")]
pub fn bench(c: &mut Criterion) {
    let mut buf = vec![0u64; 1024];
    let mut s = 0x1234_5678_9abc_def0u64;
    for w in buf.iter_mut() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        *w = (s >> 6) & 0x0fff_ffff_0fff_ffff;
    }
    let base = buf.clone();
    let ks: &[(&str, unsafe extern "C" fn(*mut u64, u64))] = &[
        ("calib", protoz2_calib),
        ("w_base", protoz2_w_base),
        ("w_h0", protoz2_w_h0),
        ("w_h2", protoz2_w_h2),
        ("w_h4", protoz2_w_h4),
        ("w_n2", protoz2_w_n2),
        ("m_base", protoz2_m_base),
        ("m_h0", protoz2_m_h0),
        ("m_h2", protoz2_m_h2),
        ("m_h4", protoz2_m_h4),
        ("m_n2", protoz2_m_n2),
    ];
    for (n, f) in ks {
        let mut g = c.benchmark_group(format!("protoz2_{n}"));
        g.bench_function(criterion::BenchmarkId::new(crate::VG, 64), |b| {
            b.iter(|| {
                buf.copy_from_slice(&base);
                unsafe { f(buf.as_mut_ptr(), 64) }
            })
        });
        g.finish();
    }
}

#[cfg(not(target_arch = "aarch64"))]
pub fn bench(_: &mut Criterion) {}
