//! A prototype that only measures speed (the `benchmarking` skill). Unproven
//! code, written by a script; never merged.

use criterion::Criterion;

pub const USES: &[&str] = &["ecdh_p521"];

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
.p2align 4
.global protod3_calib
protod3_calib:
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
.global protod3_red
protod3_red:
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
	mov x7, #0
	ldp x17, x22, [x0, #384]
	ldp x23, x11, [x0, #400]
	ldp x12, x13, [x0, #416]
	ldp x14, x15, [x0, #432]
	ldp x21, x4, [x0, #448]
	ldp x5, x6, [x0, #464]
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
.global protod3_fold
protod3_fold:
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
	mov x7, #0
	ldp x17, x22, [x0, #384]
	ldp x23, x11, [x0, #400]
	ldp x12, x13, [x0, #416]
	ldp x14, x15, [x0, #432]
	ldp x21, x4, [x0, #448]
	ldp x5, x6, [x0, #464]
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
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	stp x25, x6, [x28, #48]
	str x3, [x28, #64]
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
.global protod3_fold3csub
protod3_fold3csub:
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
	mov x7, #0
	ldp x17, x22, [x0, #384]
	ldp x23, x11, [x0, #400]
	ldp x12, x13, [x0, #416]
	ldp x25, x6, [x0, #432]
	ldr x3, [x0, #448]
	lsr x3, x3, #62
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
.global protod3_csub
protod3_csub:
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
	mov x7, #0
	ldp x17, x22, [x0, #384]
	ldp x23, x11, [x0, #400]
	ldp x12, x13, [x0, #416]
	ldr x6, [x0, #432]
	lsr x6, x6, #63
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
    fn protod3_calib(buf: *mut u64, iters: u64);
    fn protod3_red(buf: *mut u64, iters: u64);
    fn protod3_fold(buf: *mut u64, iters: u64);
    fn protod3_fold3csub(buf: *mut u64, iters: u64);
    fn protod3_csub(buf: *mut u64, iters: u64);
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
        ("calib", protod3_calib),
        ("red", protod3_red),
        ("fold", protod3_fold),
        ("fold3csub", protod3_fold3csub),
        ("csub", protod3_csub),
    ];
    for (n, f) in ks {
        let mut g = c.benchmark_group(format!("protod3_{n}"));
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
