//! A prototype that only measures speed (the `benchmarking` skill): P-521's
//! 58-bit-limb steps on AArch64, as dependent chains, against a calibration
//! chain of additions. Unproven code, written by a script; never merged.

use criterion::Criterion;

pub const USES: &[&str] = &["ecdh_p521"];

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
.p2align 4
.global protow_calib
protow_calib:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_dbl_a
protow_dbl_a:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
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
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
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
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	ldr x16, [x0, #432]
	add x1, x1, x16
	ldr x16, [x0, #440]
	add x2, x2, x16
	ldr x16, [x0, #448]
	add x3, x3, x16
	ldr x16, [x0, #456]
	add x4, x4, x16
	ldr x16, [x0, #464]
	add x5, x5, x16
	ldr x16, [x0, #472]
	add x6, x6, x16
	ldr x16, [x0, #480]
	add x7, x7, x16
	ldr x16, [x0, #488]
	add x8, x8, x16
	ldr x16, [x0, #496]
	add x9, x9, x16
	add x27, x0, #432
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
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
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
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #504]
	add x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x16
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #504]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #512]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #520]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #528]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #536]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #544]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #552]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #560]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #568]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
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
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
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
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #792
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
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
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
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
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
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #360
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_madd_a
protow_madd_a:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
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
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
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
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #936
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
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
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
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
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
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
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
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
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #504
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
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
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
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
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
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
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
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
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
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
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #360
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_sqr_ind_a
protow_sqr_ind_a:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_mul_ind_a
protow_mul_ind_a:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_dbl_b
protow_dbl_b:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	ldr x16, [x0, #432]
	add x1, x1, x16
	ldr x16, [x0, #440]
	add x2, x2, x16
	ldr x16, [x0, #448]
	add x3, x3, x16
	ldr x16, [x0, #456]
	add x4, x4, x16
	ldr x16, [x0, #464]
	add x5, x5, x16
	ldr x16, [x0, #472]
	add x6, x6, x16
	ldr x16, [x0, #480]
	add x7, x7, x16
	ldr x16, [x0, #488]
	add x8, x8, x16
	ldr x16, [x0, #496]
	add x9, x9, x16
	add x27, x0, #432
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
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #504]
	add x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x16
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #504]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #512]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #520]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #528]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #536]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #544]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #552]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #560]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #568]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #792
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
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
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #360
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_madd_b
protow_madd_b:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #936
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #504
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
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
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #360
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_sqr_ind_b
protow_sqr_ind_b:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_mul_ind_b
protow_mul_ind_b:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_dbl_c
protow_dbl_c:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x27, x0, #432
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #504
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #360
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #576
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #504
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #360
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	ldr x16, [x0, #432]
	add x1, x1, x16
	ldr x16, [x0, #440]
	add x2, x2, x16
	ldr x16, [x0, #448]
	add x3, x3, x16
	ldr x16, [x0, #456]
	add x4, x4, x16
	ldr x16, [x0, #464]
	add x5, x5, x16
	ldr x16, [x0, #472]
	add x6, x6, x16
	ldr x16, [x0, #480]
	add x7, x7, x16
	ldr x16, [x0, #488]
	add x8, x8, x16
	ldr x16, [x0, #496]
	add x9, x9, x16
	add x27, x0, #432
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
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #288
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	ldr x16, [x0, #504]
	add x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x16
	add x27, x0, #288
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #504]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #512]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #520]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #528]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #536]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #544]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #552]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #560]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #568]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #288
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #720
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #792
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #720
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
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
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #792
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #720
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #648
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #360
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_madd_c
protow_madd_c:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x27, x0, #432
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #504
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #576
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	add x27, x0, #936
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #504
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #576
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #432
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #648
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	add x27, x0, #504
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #504
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #648
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #648
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #648
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #576
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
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
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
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
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #504
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #576
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #360
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_sqr_ind_c
protow_sqr_ind_c:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x27, x0, #360
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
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
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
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
	add sp, sp, #128
	ret
.p2align 4
.global protow_mul_ind_c
protow_mul_ind_c:
	sub sp, sp, #128
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	add x27, x0, #432
	ldr x10, [x27, #0]
	ldr x11, [x27, #8]
	ldr x12, [x27, #16]
	ldr x13, [x27, #24]
	ldr x14, [x27, #32]
	ldr x15, [x27, #40]
	ldr x19, [x27, #48]
	ldr x20, [x27, #56]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldr x1, [x27, #0]
	ldr x2, [x27, #8]
	ldr x3, [x27, #16]
	ldr x4, [x27, #24]
	ldr x5, [x27, #32]
	ldr x6, [x27, #40]
	ldr x7, [x27, #48]
	ldr x8, [x27, #56]
	ldr x9, [x27, #64]
	add x27, x0, #288
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldr x16, [x27, #0]
	ldr x17, [x27, #8]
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
	add sp, sp, #128
	ret
"#
);

#[cfg(target_arch = "aarch64")]
unsafe extern "C" {
    fn protow_calib(buf: *mut u64, iters: u64);
    fn protow_dbl_a(buf: *mut u64, iters: u64);
    fn protow_madd_a(buf: *mut u64, iters: u64);
    fn protow_sqr_ind_a(buf: *mut u64, iters: u64);
    fn protow_mul_ind_a(buf: *mut u64, iters: u64);
    fn protow_dbl_b(buf: *mut u64, iters: u64);
    fn protow_madd_b(buf: *mut u64, iters: u64);
    fn protow_sqr_ind_b(buf: *mut u64, iters: u64);
    fn protow_mul_ind_b(buf: *mut u64, iters: u64);
    fn protow_dbl_c(buf: *mut u64, iters: u64);
    fn protow_madd_c(buf: *mut u64, iters: u64);
    fn protow_sqr_ind_c(buf: *mut u64, iters: u64);
    fn protow_mul_ind_c(buf: *mut u64, iters: u64);
}

#[cfg(target_arch = "aarch64")]
pub fn bench(c: &mut Criterion) {
    let mut buf = vec![0u64; 1024];
    let mut s = 0x1234_5678_9abc_def0u64;
    for w in buf.iter_mut() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        *w = s >> 6;
    }
    for (i, w) in buf.iter_mut().enumerate() {
        if (108..117).contains(&i) {
            *w = 0;
        }
    }
    let base = buf.clone();
    let ks: &[(&str, unsafe extern "C" fn(*mut u64, u64))] = &[
        ("calib", protow_calib),
        ("dbl_a", protow_dbl_a),
        ("madd_a", protow_madd_a),
        ("sqr_ind_a", protow_sqr_ind_a),
        ("mul_ind_a", protow_mul_ind_a),
        ("dbl_b", protow_dbl_b),
        ("madd_b", protow_madd_b),
        ("sqr_ind_b", protow_sqr_ind_b),
        ("mul_ind_b", protow_mul_ind_b),
        ("dbl_c", protow_dbl_c),
        ("madd_c", protow_madd_c),
        ("sqr_ind_c", protow_sqr_ind_c),
        ("mul_ind_c", protow_mul_ind_c),
    ];
    for (name, f) in ks {
        let mut g = c.benchmark_group(format!("protow_{name}"));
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
