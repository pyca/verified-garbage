# Scratch: emitted code of option (A) (temporary, not for the PR)

Printed from the Lean code at 706a1f31 with the emitter's own printers
(`VG.X86_64.printer.function`, `VG.Rust.assemblyLine`, `VG.Rust.template`):

- `<fn>.s`: the GAS text, as `assembly/*.s` has it.
- `<fn>.rs.txt`: the `naked_asm!` body (machine code as `.byte`), as the crate has it;
  `sym` operands name the callee/static bare.

Functions: `vg_p384_mul_base` (p384b.mulBaseFn), `vg_p384_mul2`, `vg_p384_sqr2`.
The table static is `VG_P384_HCOMB4T` = `tcombWordsCols 6 Impl.P384.hcomb64`
(the same words and name as base_pairs_t.s).
