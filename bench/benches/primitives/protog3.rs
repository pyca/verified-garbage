//! A prototype that only measures speed (the `benchmarking` skill). Unproven
//! code, written by a script; never merged.

use criterion::Criterion;

pub const USES: &[&str] = &["ecdh_p521"];

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
.p2align 4
.global protog3_calib
protog3_calib:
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
	mov x18, x1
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
	sub x18, x18, #1
	cbnz x18, 1b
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
.global protog3_str_ldr
protog3_str_ldr:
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
	mov x18, x1
.p2align 4
1:
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	ldr x1, [x0, #64]
	add x1, x1, #1
	sub x18, x18, #1
	cbnz x18, 1b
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
.global protog3_stp_ldp
protog3_stp_ldp:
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
	mov x18, x1
.p2align 4
1:
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	stp x1, x3, [x0, #64]
	ldp x1, x3, [x0, #64]
	add x1, x1, #1
	sub x18, x18, #1
	cbnz x18, 1b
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
.global protog3_stp_ldr_hi
protog3_stp_ldr_hi:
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
	mov x18, x1
.p2align 4
1:
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldr x1, [x0, #72]
	add x1, x1, #1
	sub x18, x18, #1
	cbnz x18, 1b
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
.global protog3_str2_ldp
protog3_str2_ldp:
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
	mov x18, x1
.p2align 4
1:
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	str x1, [x0, #64]
	str x3, [x0, #72]
	ldp x1, x4, [x0, #64]
	add x1, x1, #1
	sub x18, x18, #1
	cbnz x18, 1b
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
.global protog3_stp_ldp_off
protog3_stp_ldp_off:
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
	mov x18, x1
.p2align 4
1:
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	stp x3, x1, [x0, #64]
	ldp x1, x4, [x0, #72]
	add x1, x1, #1
	sub x18, x18, #1
	cbnz x18, 1b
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
.global protog3_add_only
protog3_add_only:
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
	mov x18, x1
.p2align 4
1:
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	sub x18, x18, #1
	cbnz x18, 1b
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
.global protog3_ldr_chain
protog3_ldr_chain:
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
	mov x18, x1
.p2align 4
1:
	add x1, x0, #512
	str x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	ldr x1, [x1]
	sub x18, x18, #1
	cbnz x18, 1b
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
    fn protog3_calib(buf: *mut u64, iters: u64);
    fn protog3_str_ldr(buf: *mut u64, iters: u64);
    fn protog3_stp_ldp(buf: *mut u64, iters: u64);
    fn protog3_stp_ldr_hi(buf: *mut u64, iters: u64);
    fn protog3_str2_ldp(buf: *mut u64, iters: u64);
    fn protog3_stp_ldp_off(buf: *mut u64, iters: u64);
    fn protog3_add_only(buf: *mut u64, iters: u64);
    fn protog3_ldr_chain(buf: *mut u64, iters: u64);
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
        ("calib", protog3_calib),
        ("str_ldr", protog3_str_ldr),
        ("stp_ldp", protog3_stp_ldp),
        ("stp_ldr_hi", protog3_stp_ldr_hi),
        ("str2_ldp", protog3_str2_ldp),
        ("stp_ldp_off", protog3_stp_ldp_off),
        ("add_only", protog3_add_only),
        ("ldr_chain", protog3_ldr_chain),
    ];
    for (n, f) in ks {
        let mut g = c.benchmark_group(format!("protog3_{n}"));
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
