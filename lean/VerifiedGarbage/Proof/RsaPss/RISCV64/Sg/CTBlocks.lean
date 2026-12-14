module

-- separate module: its taint checks evaluate the code, so it imports what it uses for `meta` too, which
-- the other proofs need not.

public import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.Two
public import VerifiedGarbage.Proof.RsaOaep.RISCV64.CTBlocks
public import VerifiedGarbage.Impl.RsaPss.RISCV64.Sign
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.Two
meta import VerifiedGarbage.Proof.RsaOaep.RISCV64.CTBlocks
meta import VerifiedGarbage.Impl.RsaPss.RISCV64.Sign

/-!
# RSASSA-PSS signing on RISC-V: the taint checks

Untrusted: everything here is checked by Lean. As on PPC64LE
(`Proof/RsaPss/PPC64LE/Verified.lean`): the code between the calls,
checked by the taint analysis from the stack pointer and the registers that
hold public values (`two_taint`): `a2` (`n`, on entry), `s0` (`scratch`),
`s1` (`k`), `s3` (`lo`) and `s4` (`salt_len`); the blocks that use the hash
function's length after its load (`dLen`), which `Fn.lean` relates in both
runs (`dl_then`), from `t1` or `a0` too. Every address and branch depends only
on the pointers, the lengths and `n₀`: the digest, the salt, `H`, `EM`, the
saved arguments and the mask `c` are only loaded, stored and masked.
-/

@[expose] public section

namespace VG.Proof.RsaPss.RISCV64.Sg

open VG VG.RISCV64 VG.Impl.RsaPss.RISCV64.Sign VG.Proof.RsaPkcs1Sig.RISCV64
open VG.Impl.RsaOaep.RISCV64 (save argBase clearEm oEm oDig)
open VG.Impl.RsaPss.RISCV64 (yBase clearY)
open VG.Impl.RsaPkcs1Sig.RISCV64 (copyLoop)
open VG.Impl.Hmac.Stream.RISCV64 (Hash mov)

section
variable {α : Type} {Φ : α → State → Prop}

theorem entry_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block (save ++ prologue)) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem spill_taint (h : Pins Φ [.s0, .a2]) : RelCT isa (Two Φ) (.block spill) fun _ _ => True :=
  two_taint [.s0, .a2] h (by taint_decide)

/-- `chkEm` after its load of `hLen` into `a0`. -/
theorem chkEm_taint (h : Pins Φ []) : RelCT isa (Two Φ)
    (.block [.sub .a0 .s1 .a0, .sub .a0 .a0 .s3, .addi .a0 .a0 (-2), .shift .srl .d .a0 .a0 63]) fun _ _ => True :=
  two_taint [] h (by taint_decide)

/-- `chkSalt` after its load of `hLen` into `a0`. -/
theorem chkSalt_taint (h : Pins Φ []) : RelCT isa (Two Φ)
    (.block [.sub .a0 .s1 .a0, .sub .a0 .a0 .s3, .addi .a0 .a0 (-2), .sub .a0 .a0 .s4,
      .shift .srl .d .a0 .a0 63, .shift .srl .d .a2 .s4 63, .logic .or .a0 .a0 .a2]) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem zeros8_taint (h : Pins Φ [.s0]) : RelCT isa (Two Φ) (clearY [.li .t5 8]) fun _ _ => True :=
  two_taint [.s0] h (by taint_decide)

/-- The digest's arguments, after the load of `hLen` into `t1`. -/
theorem digArgs_taint (h : Pins Φ [.s0]) : RelCT isa (Two Φ)
    (.block (([argBase, .load .d .a4 .t6 64] : List Instr) ++ yBase .a1 ++
      ([.addi .a1 .a1 8, mov .a5 .t1] : List Instr))) fun _ _ => True :=
  two_taint [.s0] h (by taint_decide)

theorem copy_taint (h : Pins Φ [.a4, .a1, .a5]) : RelCT isa (Two Φ) copyLoop fun _ _ => True :=
  two_taint [.a4, .a1, .a5] h (by taint_decide)

/-- Where the salt goes, after the load of `hLen` into `t1`. -/
theorem saltDst_taint (h : Pins Φ [.s0]) : RelCT isa (Two Φ)
    (.block (yBase .a1 ++ ([.add .a1 .a1 .t1, .addi .a1 .a1 8] : List Instr))) fun _ _ => True :=
  two_taint [.s0] h (by taint_decide)

theorem saltArgs_taint (h : Pins Φ []) : RelCT isa (Two Φ)
    (.block [argBase, .load .d .a4 .t6 80, mov .a5 .s4]) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem skip_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block []) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem hashArg_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block [mov .s6 .s4]) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem clearEm_taint (h : Pins Φ [.s0]) : RelCT isa (Two Φ) clearEm fun _ _ => True :=
  two_taint [.s0] h (by taint_decide)

/-- `0x01` before the salt, after the load of `hLen` into `t1`. -/
theorem saltHead_taint (h : Pins Φ [.t1, .s0, .s1, .s4]) : RelCT isa (Two Φ)
    (.block [.add .a1 .s0 .s1, .sub .a1 .a1 .s4, .sub .a1 .a1 .t1, .addi .a1 .a1 (-2), .li .t1 1,
      .store .b .t1 .a1 0, .addi .a1 .a1 1]) fun _ _ => True :=
  two_taint [.t1, .s0, .s1, .s4] h (by taint_decide)

/-- `putH` after the load of `hLen` into `t1`. -/
theorem putH_taint (h : Pins Φ [.t1, .s0, .s1]) : RelCT isa (Two Φ)
    (.seq (.block [.addi .a4 .s0 oDig, .add .a1 .s0 .s1, .sub .a1 .a1 .t1, .addi .a1 .a1 (-1), mov .a5 .t1])
      (.seq copyLoop (.block [.add .a1 .s0 .s1, .addi .a1 .a1 (-1), .li .t1 0xbc, .store .b .t1 .a1 0])))
    fun _ _ => True :=
  two_taint [.t1, .s0, .s1] h (by taint_decide)

/-- MGF1's registers, after the load of `hLen` into `t1`. -/
theorem dbArgs_taint (h : Pins Φ []) : RelCT isa (Two Φ)
    (.block [mov .s7 .t1, .add .s6 .s0 .s1, .sub .s6 .s6 .s7, .addi .s6 .s6 (-1), .add .s8 .s0 .s3, .sub .s9 .s1 .s3,
      .sub .s9 .s9 .s7, .addi .s9 .s9 (-1)]) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem clearTop_taint (h : Pins Φ [.s0, .s3]) : RelCT isa (Two Φ) (.block clearTop) fun _ _ => True :=
  two_taint [.s0, .s3] h (by taint_decide)

theorem privArgs_taint (pc : Bool) (h : Pins Φ [.s0]) : RelCT isa (Two Φ) (.block (privArgs pc)) fun _ _ => True := by
  cases pc
  · exact two_taint [.s0] h (by taint_decide)
  · exact two_taint [.s0] h (by taint_decide)

end

end VG.Proof.RsaPss.RISCV64.Sg
