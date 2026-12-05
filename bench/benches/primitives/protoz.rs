//! A prototype that only measures speed (the `benchmarking` skill). Unproven
//! code, written by a script; never merged.

use criterion::Criterion;

pub const USES: &[&str] = &["ecdh_p521"];

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
.p2align 4
.global protoz_calib
protoz_calib:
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
.global protoz_sq_base
protoz_sq_base:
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
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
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
.global protoz_sq_pipe1
protoz_sq_pipe1:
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
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	mul x16, x13, x19
	umulh x29, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x1, x1
	umulh x29, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	mul x16, x13, x20
	umulh x29, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x15, x6
	umulh x29, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	mul x16, x14, x20
	umulh x29, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x2, x2
	umulh x29, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	mul x16, x14, x21
	umulh x29, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x19, x7
	umulh x29, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	mul x16, x15, x21
	umulh x29, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x3, x3
	umulh x29, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	mul x16, x12, x4
	umulh x29, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x20, x8
	umulh x29, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	mul x16, x12, x5
	umulh x29, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x4, x4
	umulh x29, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	mul x16, x12, x6
	umulh x29, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x21, x9
	umulh x29, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	mul x16, x12, x7
	umulh x29, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x5, x5
	umulh x29, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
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
.global protoz_sq_cross
protoz_sq_cross:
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
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	mul x16, x10, x2
	umulh x29, x10, x2
	and x30, x22, x28
	extr x25, x23, x22, #58
	str x30, [x27, #0]
	lsr x26, x23, #58
	mov x22, x16
	mov x23, x29
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x16, x10, x3
	umulh x29, x10, x3
	adds x22, x22, x25
	adc x23, x23, x26
	and x30, x22, x28
	extr x25, x23, x22, #58
	str x30, [x27, #8]
	lsr x26, x23, #58
	mov x22, x16
	mov x23, x29
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	mul x16, x10, x4
	umulh x29, x10, x4
	adds x22, x22, x25
	adc x23, x23, x26
	and x30, x22, x28
	extr x25, x23, x22, #58
	str x30, [x27, #16]
	lsr x26, x23, #58
	mov x22, x16
	mov x23, x29
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x16, x10, x5
	umulh x29, x10, x5
	adds x22, x22, x25
	adc x23, x23, x26
	and x30, x22, x28
	extr x25, x23, x22, #58
	str x30, [x27, #24]
	lsr x26, x23, #58
	mov x22, x16
	mov x23, x29
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x16, x10, x6
	umulh x29, x10, x6
	adds x22, x22, x25
	adc x23, x23, x26
	and x30, x22, x28
	extr x25, x23, x22, #58
	str x30, [x27, #32]
	lsr x26, x23, #58
	mov x22, x16
	mov x23, x29
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x16, x10, x7
	umulh x29, x10, x7
	adds x22, x22, x25
	adc x23, x23, x26
	and x30, x22, x28
	extr x25, x23, x22, #58
	str x30, [x27, #40]
	lsr x26, x23, #58
	mov x22, x16
	mov x23, x29
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x16, x10, x8
	umulh x29, x10, x8
	adds x22, x22, x25
	adc x23, x23, x26
	and x30, x22, x28
	extr x25, x23, x22, #58
	str x30, [x27, #48]
	lsr x26, x23, #58
	mov x22, x16
	mov x23, x29
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	mul x16, x10, x9
	umulh x29, x10, x9
	adds x22, x22, x25
	adc x23, x23, x26
	and x30, x22, x28
	extr x25, x23, x22, #58
	str x30, [x27, #56]
	lsr x26, x23, #58
	mov x22, x16
	mov x23, x29
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x30, x22, x28
	extr x25, x23, x22, #58
	str x30, [x27, #64]
	lsr x26, x23, #58
	ldp x30, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x30, x30, x25
	add x17, x17, x26
	stp x30, x17, [x27, #0]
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
.global protoz_sqd_base
protoz_sqd_base:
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
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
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
.global protoz_sqd_pipe1
protoz_sqd_pipe1:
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
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	mul x16, x13, x19
	umulh x29, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x1, x1
	umulh x29, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	mul x16, x13, x20
	umulh x29, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x15, x6
	umulh x29, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	mul x16, x14, x20
	umulh x29, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x2, x2
	umulh x29, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	mul x16, x14, x21
	umulh x29, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x19, x7
	umulh x29, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	mul x16, x15, x21
	umulh x29, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x3, x3
	umulh x29, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	mul x16, x12, x4
	umulh x29, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x20, x8
	umulh x29, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	mul x16, x12, x5
	umulh x29, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x4, x4
	umulh x29, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	mul x16, x12, x6
	umulh x29, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x21, x9
	umulh x29, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	mul x16, x12, x7
	umulh x29, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x16
	adc x23, x23, x29
	mul x16, x5, x5
	umulh x29, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x16
	adc x23, x23, x29
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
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
    fn protoz_calib(buf: *mut u64, iters: u64);
    fn protoz_sq_base(buf: *mut u64, iters: u64);
    fn protoz_sq_pipe1(buf: *mut u64, iters: u64);
    fn protoz_sq_cross(buf: *mut u64, iters: u64);
    fn protoz_sqd_base(buf: *mut u64, iters: u64);
    fn protoz_sqd_pipe1(buf: *mut u64, iters: u64);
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
        ("calib", protoz_calib),
        ("sq_base", protoz_sq_base),
        ("sq_pipe1", protoz_sq_pipe1),
        ("sq_cross", protoz_sq_cross),
        ("sqd_base", protoz_sqd_base),
        ("sqd_pipe1", protoz_sqd_pipe1),
    ];
    for (n, f) in ks {
        let mut g = c.benchmark_group(format!("protoz_{n}"));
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
