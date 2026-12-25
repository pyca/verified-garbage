# Prototype only (unverified, never a PR): AArch64 NEON inversion from crypto-notes note 000002

`harness4.c` checks main's `vg_inv6` (`vg_inv.S`), the scalar rewrite (`scalar_new.S`, from
claude/project-thread-gyihgw), and the NEON half-delta (`divide_neon.S`) and period-three (`divide3_*.S`,
from `gen3.py`) inversions against OpenSSL's BN on P-384 and brainpoolP384r1, then times them interleaved.
