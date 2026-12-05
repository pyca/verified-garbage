//! A prototype that only measures speed (the `benchmarking` skill): P-521's
//! 58-bit-limb steps on AArch64, as dependent chains, against a calibration
//! chain of additions. Unproven code, written by a script; never merged.

use criterion::Criterion;

pub const USES: &[&str] = &["ecdh_p521"];

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
.p2align 4
.global protot_calib
protot_calib:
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
.global protot_t_mul
protot_t_mul:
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
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
	mul x1, x9, x10
	mul x2, x9, x10
	mul x3, x9, x10
	mul x4, x9, x10
	mul x5, x9, x10
	mul x6, x9, x10
	mul x7, x9, x10
	mul x8, x9, x10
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
.global protot_t_umulh
protot_t_umulh:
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
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
	umulh x1, x9, x10
	umulh x2, x9, x10
	umulh x3, x9, x10
	umulh x4, x9, x10
	umulh x5, x9, x10
	umulh x6, x9, x10
	umulh x7, x9, x10
	umulh x8, x9, x10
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
.global protot_t_mulmix
protot_t_mulmix:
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
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
	umulh x1, x9, x10
	mul x2, x9, x10
	umulh x3, x9, x10
	mul x4, x9, x10
	umulh x5, x9, x10
	mul x6, x9, x10
	umulh x7, x9, x10
	mul x8, x9, x10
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
.global protot_t_extr
protot_t_extr:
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
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
	extr x1, x9, x10, #58
	extr x2, x9, x10, #58
	extr x3, x9, x10, #58
	extr x4, x9, x10, #58
	extr x5, x9, x10, #58
	extr x6, x9, x10, #58
	extr x7, x9, x10, #58
	extr x8, x9, x10, #58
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
.global protot_t_add
protot_t_add:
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
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
	add x1, x9, x10
	add x2, x9, x10
	add x3, x9, x10
	add x4, x9, x10
	add x5, x9, x10
	add x6, x9, x10
	add x7, x9, x10
	add x8, x9, x10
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
.global protot_t_adds_adc
protot_t_adds_adc:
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
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
	adds x1, x9, x10
	adc x2, x11, x12
	adds x3, x9, x10
	adc x4, x11, x12
	adds x5, x9, x10
	adc x6, x11, x12
	adds x7, x9, x10
	adc x8, x11, x12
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
.global protot_t_mac4
protot_t_mac4:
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
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x5, x5, x13
	adc x6, x6, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x7, x7, x13
	adc x8, x8, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x1, x1, x13
	adc x2, x2, x14
	mul x13, x9, x10
	umulh x14, x9, x10
	adds x3, x3, x13
	adc x4, x4, x14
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
.global protot_t_mul_add
protot_t_mul_add:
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
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
	mul x1, x9, x10
	add x5, x11, x12
	mul x2, x9, x10
	add x6, x11, x12
	mul x3, x9, x10
	add x7, x11, x12
	mul x4, x9, x10
	add x8, x11, x12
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
.global protot_t_madd
protot_t_madd:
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
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x3, x9, x10
	add x7, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x4, x9, x10
	add x8, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x1, x9, x10
	add x5, x11, x12
	add x15, x11, x12
	add x13, x11, x12
	umulh x2, x9, x10
	add x6, x11, x12
	add x15, x11, x12
	add x13, x11, x12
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
.global protot_p384dbl
protot_p384dbl:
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
	add x28, x0, #144
	add x26, x0, #96
	add x27, x0, #0
	movz x7, #0, lsl #0
	ldp x8, x9, [x26, #0]
	ldp x10, x16, [x26, #16]
	ldp x24, x25, [x26, #32]
	mul x22, x8, x9
	mul x23, x8, x10
	mul x11, x8, x16
	mul x12, x8, x24
	mul x13, x8, x25
	umulh x2, x8, x9
	adds x23, x23, x2
	umulh x2, x8, x10
	adcs x11, x11, x2
	umulh x2, x8, x16
	adcs x12, x12, x2
	umulh x2, x8, x24
	adcs x13, x13, x2
	umulh x2, x8, x25
	adc x14, x2, x7
	mul x2, x9, x10
	adds x11, x11, x2
	mul x2, x9, x16
	adcs x12, x12, x2
	mul x2, x9, x24
	adcs x13, x13, x2
	mul x2, x9, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x9, x10
	adds x12, x12, x2
	umulh x2, x9, x16
	adcs x13, x13, x2
	umulh x2, x9, x24
	adcs x14, x14, x2
	umulh x2, x9, x25
	adc x15, x15, x2
	mul x2, x10, x16
	adds x13, x13, x2
	mul x2, x10, x24
	adcs x14, x14, x2
	mul x2, x10, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x10, x16
	adds x14, x14, x2
	umulh x2, x10, x24
	adcs x15, x15, x2
	umulh x2, x10, x25
	adc x21, x21, x2
	mul x2, x16, x24
	adds x15, x15, x2
	mul x2, x16, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x16, x24
	adds x21, x21, x2
	umulh x2, x16, x25
	adc x4, x4, x2
	mul x2, x24, x25
	adds x4, x4, x2
	umulh x2, x24, x25
	adc x5, x2, x7
	adds x22, x22, x22
	adcs x23, x23, x23
	adcs x11, x11, x11
	adcs x12, x12, x12
	adcs x13, x13, x13
	adcs x14, x14, x14
	adcs x15, x15, x15
	adcs x21, x21, x21
	adcs x4, x4, x4
	adcs x5, x5, x5
	adc x6, x7, x7
	mul x17, x8, x8
	umulh x2, x8, x8
	adds x22, x22, x2
	mul x2, x9, x9
	adcs x23, x23, x2
	umulh x2, x9, x9
	adcs x11, x11, x2
	mul x2, x10, x10
	adcs x12, x12, x2
	umulh x2, x10, x10
	adcs x13, x13, x2
	mul x2, x16, x16
	adcs x14, x14, x2
	umulh x2, x16, x16
	adcs x15, x15, x2
	mul x2, x24, x24
	adcs x21, x21, x2
	umulh x2, x24, x24
	adcs x4, x4, x2
	mul x2, x25, x25
	adcs x5, x5, x2
	umulh x2, x25, x25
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
	add x28, x0, #192
	add x26, x0, #48
	add x27, x0, #0
	movz x7, #0, lsl #0
	ldp x8, x9, [x26, #0]
	ldp x10, x16, [x26, #16]
	ldp x24, x25, [x26, #32]
	mul x22, x8, x9
	mul x23, x8, x10
	mul x11, x8, x16
	mul x12, x8, x24
	mul x13, x8, x25
	umulh x2, x8, x9
	adds x23, x23, x2
	umulh x2, x8, x10
	adcs x11, x11, x2
	umulh x2, x8, x16
	adcs x12, x12, x2
	umulh x2, x8, x24
	adcs x13, x13, x2
	umulh x2, x8, x25
	adc x14, x2, x7
	mul x2, x9, x10
	adds x11, x11, x2
	mul x2, x9, x16
	adcs x12, x12, x2
	mul x2, x9, x24
	adcs x13, x13, x2
	mul x2, x9, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x9, x10
	adds x12, x12, x2
	umulh x2, x9, x16
	adcs x13, x13, x2
	umulh x2, x9, x24
	adcs x14, x14, x2
	umulh x2, x9, x25
	adc x15, x15, x2
	mul x2, x10, x16
	adds x13, x13, x2
	mul x2, x10, x24
	adcs x14, x14, x2
	mul x2, x10, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x10, x16
	adds x14, x14, x2
	umulh x2, x10, x24
	adcs x15, x15, x2
	umulh x2, x10, x25
	adc x21, x21, x2
	mul x2, x16, x24
	adds x15, x15, x2
	mul x2, x16, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x16, x24
	adds x21, x21, x2
	umulh x2, x16, x25
	adc x4, x4, x2
	mul x2, x24, x25
	adds x4, x4, x2
	umulh x2, x24, x25
	adc x5, x2, x7
	adds x22, x22, x22
	adcs x23, x23, x23
	adcs x11, x11, x11
	adcs x12, x12, x12
	adcs x13, x13, x13
	adcs x14, x14, x14
	adcs x15, x15, x15
	adcs x21, x21, x21
	adcs x4, x4, x4
	adcs x5, x5, x5
	adc x6, x7, x7
	mul x17, x8, x8
	umulh x2, x8, x8
	adds x22, x22, x2
	mul x2, x9, x9
	adcs x23, x23, x2
	umulh x2, x9, x9
	adcs x11, x11, x2
	mul x2, x10, x10
	adcs x12, x12, x2
	umulh x2, x10, x10
	adcs x13, x13, x2
	mul x2, x16, x16
	adcs x14, x14, x2
	umulh x2, x16, x16
	adcs x15, x15, x2
	mul x2, x24, x24
	adcs x21, x21, x2
	umulh x2, x24, x24
	adcs x4, x4, x2
	mul x2, x25, x25
	adcs x5, x5, x2
	umulh x2, x25, x25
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
	add x28, x0, #240
	add x26, x0, #0
	add x27, x0, #192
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
	subs x17, x14, x17
	sbcs x22, x15, x22
	sbcs x23, x21, x23
	sbcs x11, x24, x11
	sbcs x12, x24, x12
	sbcs x13, x24, x13
	sbc x24, x7, x6
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x24
	adcs x12, x12, x24
	adcs x13, x13, x24
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	add x28, x0, #288
	add x26, x0, #0
	add x27, x0, #144
	movz x7, #0, lsl #0
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	ldp x1, x2, [x27, #0]
	ldp x8, x9, [x27, #16]
	ldp x10, x16, [x27, #32]
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbc x24, x7, x7
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x24
	adcs x12, x12, x24
	adcs x13, x13, x24
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	add x28, x0, #336
	add x26, x0, #0
	add x27, x0, #144
	movz x7, #0, lsl #0
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	ldp x1, x2, [x27, #0]
	ldp x8, x9, [x27, #16]
	ldp x10, x16, [x27, #32]
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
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
	add x28, x0, #288
	add x26, x0, #288
	add x27, x0, #336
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
	movz x5, #1, lsl #0
	and x24, x17, x5
	sub x24, x7, x24
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	adds x1, x17, x14
	adcs x2, x22, x15
	adcs x8, x23, x21
	adcs x9, x11, x24
	adcs x10, x12, x24
	adcs x16, x13, x24
	adc x3, x6, x7
	extr x1, x2, x1, #1
	extr x2, x8, x2, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x16, x10, #1
	extr x16, x3, x16, #1
	lsr x3, x3, #1
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
	adc x6, x6, x3
	lsl x1, x6, #32
	sub x2, x1, x6
	subs x8, x7, x2
	sbc x9, x1, x7
	adds x17, x17, x8
	adcs x22, x22, x9
	adcs x23, x23, x6
	adcs x11, x11, x7
	adcs x12, x12, x7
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
	add x28, x0, #96
	add x26, x0, #48
	add x27, x0, #96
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
	subs x17, x14, x17
	sbcs x22, x15, x22
	sbcs x23, x21, x23
	sbcs x11, x24, x11
	sbcs x12, x24, x12
	sbcs x13, x24, x13
	sbc x24, x7, x6
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x24
	adcs x12, x12, x24
	adcs x13, x13, x24
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	add x28, x0, #0
	add x26, x0, #288
	add x27, x0, #240
	movz x7, #0, lsl #0
	ldp x8, x9, [x26, #0]
	ldp x10, x16, [x26, #16]
	ldp x24, x25, [x26, #32]
	mul x22, x8, x9
	mul x23, x8, x10
	mul x11, x8, x16
	mul x12, x8, x24
	mul x13, x8, x25
	umulh x2, x8, x9
	adds x23, x23, x2
	umulh x2, x8, x10
	adcs x11, x11, x2
	umulh x2, x8, x16
	adcs x12, x12, x2
	umulh x2, x8, x24
	adcs x13, x13, x2
	umulh x2, x8, x25
	adc x14, x2, x7
	mul x2, x9, x10
	adds x11, x11, x2
	mul x2, x9, x16
	adcs x12, x12, x2
	mul x2, x9, x24
	adcs x13, x13, x2
	mul x2, x9, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x9, x10
	adds x12, x12, x2
	umulh x2, x9, x16
	adcs x13, x13, x2
	umulh x2, x9, x24
	adcs x14, x14, x2
	umulh x2, x9, x25
	adc x15, x15, x2
	mul x2, x10, x16
	adds x13, x13, x2
	mul x2, x10, x24
	adcs x14, x14, x2
	mul x2, x10, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x10, x16
	adds x14, x14, x2
	umulh x2, x10, x24
	adcs x15, x15, x2
	umulh x2, x10, x25
	adc x21, x21, x2
	mul x2, x16, x24
	adds x15, x15, x2
	mul x2, x16, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x16, x24
	adds x21, x21, x2
	umulh x2, x16, x25
	adc x4, x4, x2
	mul x2, x24, x25
	adds x4, x4, x2
	umulh x2, x24, x25
	adc x5, x2, x7
	adds x22, x22, x22
	adcs x23, x23, x23
	adcs x11, x11, x11
	adcs x12, x12, x12
	adcs x13, x13, x13
	adcs x14, x14, x14
	adcs x15, x15, x15
	adcs x21, x21, x21
	adcs x4, x4, x4
	adcs x5, x5, x5
	adc x6, x7, x7
	mul x17, x8, x8
	umulh x2, x8, x8
	adds x22, x22, x2
	mul x2, x9, x9
	adcs x23, x23, x2
	umulh x2, x9, x9
	adcs x11, x11, x2
	mul x2, x10, x10
	adcs x12, x12, x2
	umulh x2, x10, x10
	adcs x13, x13, x2
	mul x2, x16, x16
	adcs x14, x14, x2
	umulh x2, x16, x16
	adcs x15, x15, x2
	mul x2, x24, x24
	adcs x21, x21, x2
	umulh x2, x24, x24
	adcs x4, x4, x2
	mul x2, x25, x25
	adcs x5, x5, x2
	umulh x2, x25, x25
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
	ldp x1, x2, [x27, #0]
	ldp x8, x9, [x27, #16]
	ldp x10, x16, [x27, #32]
	adds x1, x1, x1
	adcs x2, x2, x2
	adcs x8, x8, x8
	adcs x9, x9, x9
	adcs x10, x10, x10
	adcs x16, x16, x16
	adc x24, x7, x7
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
	adcs x25, x25, x24
	adcs x6, x6, x7
	adcs x3, x3, x7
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
	add x28, x0, #336
	add x26, x0, #0
	add x27, x0, #240
	movz x7, #0, lsl #0
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	ldp x1, x2, [x27, #0]
	ldp x8, x9, [x27, #16]
	ldp x10, x16, [x27, #32]
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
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
	add x28, x0, #384
	add x26, x0, #192
	add x27, x0, #0
	movz x7, #0, lsl #0
	ldp x8, x9, [x26, #0]
	ldp x10, x16, [x26, #16]
	ldp x24, x25, [x26, #32]
	mul x22, x8, x9
	mul x23, x8, x10
	mul x11, x8, x16
	mul x12, x8, x24
	mul x13, x8, x25
	umulh x2, x8, x9
	adds x23, x23, x2
	umulh x2, x8, x10
	adcs x11, x11, x2
	umulh x2, x8, x16
	adcs x12, x12, x2
	umulh x2, x8, x24
	adcs x13, x13, x2
	umulh x2, x8, x25
	adc x14, x2, x7
	mul x2, x9, x10
	adds x11, x11, x2
	mul x2, x9, x16
	adcs x12, x12, x2
	mul x2, x9, x24
	adcs x13, x13, x2
	mul x2, x9, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x9, x10
	adds x12, x12, x2
	umulh x2, x9, x16
	adcs x13, x13, x2
	umulh x2, x9, x24
	adcs x14, x14, x2
	umulh x2, x9, x25
	adc x15, x15, x2
	mul x2, x10, x16
	adds x13, x13, x2
	mul x2, x10, x24
	adcs x14, x14, x2
	mul x2, x10, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x10, x16
	adds x14, x14, x2
	umulh x2, x10, x24
	adcs x15, x15, x2
	umulh x2, x10, x25
	adc x21, x21, x2
	mul x2, x16, x24
	adds x15, x15, x2
	mul x2, x16, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x16, x24
	adds x21, x21, x2
	umulh x2, x16, x25
	adc x4, x4, x2
	mul x2, x24, x25
	adds x4, x4, x2
	umulh x2, x24, x25
	adc x5, x2, x7
	adds x22, x22, x22
	adcs x23, x23, x23
	adcs x11, x11, x11
	adcs x12, x12, x12
	adcs x13, x13, x13
	adcs x14, x14, x14
	adcs x15, x15, x15
	adcs x21, x21, x21
	adcs x4, x4, x4
	adcs x5, x5, x5
	adc x6, x7, x7
	mul x17, x8, x8
	umulh x2, x8, x8
	adds x22, x22, x2
	mul x2, x9, x9
	adcs x23, x23, x2
	umulh x2, x9, x9
	adcs x11, x11, x2
	mul x2, x10, x10
	adcs x12, x12, x2
	umulh x2, x10, x10
	adcs x13, x13, x2
	mul x2, x16, x16
	adcs x14, x14, x2
	umulh x2, x16, x16
	adcs x15, x15, x2
	mul x2, x24, x24
	adcs x21, x21, x2
	umulh x2, x24, x24
	adcs x4, x4, x2
	mul x2, x25, x25
	adcs x5, x5, x2
	umulh x2, x25, x25
	adc x6, x6, x2
	stp x17, x22, [x0, #384]
	stp x23, x11, [x0, #400]
	stp x12, x13, [x0, #416]
	stp x14, x15, [x0, #432]
	stp x21, x4, [x0, #448]
	stp x5, x6, [x0, #464]
	add x28, x0, #48
	add x26, x0, #288
	add x27, x0, #336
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
	ldp x1, x2, [x0, #384]
	ldp x8, x9, [x0, #400]
	ldp x10, x16, [x0, #416]
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
	ldp x1, x2, [x0, #432]
	ldp x8, x9, [x0, #448]
	ldp x10, x16, [x0, #464]
	adcs x14, x14, x1
	adcs x15, x15, x2
	adcs x21, x21, x8
	adcs x4, x4, x9
	adcs x5, x5, x10
	adcs x6, x6, x16
	adc x20, x7, x7
	extr x24, x20, x6, #32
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
	adc x25, x20, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x20, x7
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
	add sp, sp, #128
	ret
.p2align 4
.global protot_lat_mul
protot_lat_mul:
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
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
	mul x1, x1, x9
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
.global protot_lat_umulh
protot_lat_umulh:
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
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
	umulh x1, x1, x9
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
.global protot_lat_extr
protot_lat_extr:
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
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
	extr x1, x1, x9, #58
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
    fn protot_calib(buf: *mut u64, iters: u64);
    fn protot_t_mul(buf: *mut u64, iters: u64);
    fn protot_t_umulh(buf: *mut u64, iters: u64);
    fn protot_t_mulmix(buf: *mut u64, iters: u64);
    fn protot_t_extr(buf: *mut u64, iters: u64);
    fn protot_t_add(buf: *mut u64, iters: u64);
    fn protot_t_adds_adc(buf: *mut u64, iters: u64);
    fn protot_t_mac4(buf: *mut u64, iters: u64);
    fn protot_t_mul_add(buf: *mut u64, iters: u64);
    fn protot_t_madd(buf: *mut u64, iters: u64);
    fn protot_p384dbl(buf: *mut u64, iters: u64);
    fn protot_lat_mul(buf: *mut u64, iters: u64);
    fn protot_lat_umulh(buf: *mut u64, iters: u64);
    fn protot_lat_extr(buf: *mut u64, iters: u64);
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
        ("calib", protot_calib),
        ("t_mul", protot_t_mul),
        ("t_umulh", protot_t_umulh),
        ("t_mulmix", protot_t_mulmix),
        ("t_extr", protot_t_extr),
        ("t_add", protot_t_add),
        ("t_adds_adc", protot_t_adds_adc),
        ("t_mac4", protot_t_mac4),
        ("t_mul_add", protot_t_mul_add),
        ("t_madd", protot_t_madd),
        ("p384dbl", protot_p384dbl),
        ("lat_mul", protot_lat_mul),
        ("lat_umulh", protot_lat_umulh),
        ("lat_extr", protot_lat_extr),
    ];
    for (name, f) in ks {
        let mut g = c.benchmark_group(format!("protot_{name}"));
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
