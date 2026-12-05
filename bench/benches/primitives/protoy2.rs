//! A prototype that only measures speed (the `benchmarking` skill). Unproven
//! code, written by a script; never merged.

use criterion::Criterion;

pub const USES: &[&str] = &["ecdh_p521"];

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
.p2align 4
.global protoy2_calib
protoy2_calib:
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
.global protoy2_f16
protoy2_f16:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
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
.global protoy2_n16
protoy2_n16:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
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
.global protoy2_f32
protoy2_f32:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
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
.global protoy2_n32
protoy2_n32:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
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
.global protoy2_f48
protoy2_f48:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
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
.global protoy2_n48
protoy2_n48:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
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
.global protoy2_f64
protoy2_f64:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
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
.global protoy2_n64
protoy2_n64:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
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
.global protoy2_f96
protoy2_f96:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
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
.global protoy2_n96
protoy2_n96:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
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
.global protoy2_f128
protoy2_f128:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
	adds x1, x26, x27
	adds x2, x26, x27
	adds x3, x26, x27
	adds x4, x26, x27
	adds x5, x26, x27
	adds x6, x26, x27
	adds x8, x26, x27
	adds x9, x26, x27
	adds x10, x26, x27
	adds x11, x26, x27
	adds x12, x26, x27
	adds x13, x26, x27
	adds x14, x26, x27
	adds x15, x26, x27
	adds x16, x26, x27
	adds x17, x26, x27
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
.global protoy2_n128
protoy2_n128:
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
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	mul x20, x20, x20
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
	add x1, x26, x27
	add x2, x26, x27
	add x3, x26, x27
	add x4, x26, x27
	add x5, x26, x27
	add x6, x26, x27
	add x8, x26, x27
	add x9, x26, x27
	add x10, x26, x27
	add x11, x26, x27
	add x12, x26, x27
	add x13, x26, x27
	add x14, x26, x27
	add x15, x26, x27
	add x16, x26, x27
	add x17, x26, x27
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
    fn protoy2_calib(buf: *mut u64, iters: u64);
    fn protoy2_f16(buf: *mut u64, iters: u64);
    fn protoy2_n16(buf: *mut u64, iters: u64);
    fn protoy2_f32(buf: *mut u64, iters: u64);
    fn protoy2_n32(buf: *mut u64, iters: u64);
    fn protoy2_f48(buf: *mut u64, iters: u64);
    fn protoy2_n48(buf: *mut u64, iters: u64);
    fn protoy2_f64(buf: *mut u64, iters: u64);
    fn protoy2_n64(buf: *mut u64, iters: u64);
    fn protoy2_f96(buf: *mut u64, iters: u64);
    fn protoy2_n96(buf: *mut u64, iters: u64);
    fn protoy2_f128(buf: *mut u64, iters: u64);
    fn protoy2_n128(buf: *mut u64, iters: u64);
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
        ("calib", protoy2_calib),
        ("f16", protoy2_f16),
        ("n16", protoy2_n16),
        ("f32", protoy2_f32),
        ("n32", protoy2_n32),
        ("f48", protoy2_f48),
        ("n48", protoy2_n48),
        ("f64", protoy2_f64),
        ("n64", protoy2_n64),
        ("f96", protoy2_f96),
        ("n96", protoy2_n96),
        ("f128", protoy2_f128),
        ("n128", protoy2_n128),
    ];
    for (n, f) in ks {
        let mut g = c.benchmark_group(format!("protoy2_{n}"));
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
