module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.Pow
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
public import VerifiedGarbage.Proof.Weierstrass.Rcb0
public import VerifiedGarbage.Proof.Weierstrass.Layout
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Taint

/-!
# Short Weierstrass curves on AArch64: the ladder

An iteration of `ladder L` computes `D = R + R` and `T = D + G` with the
complete addition (`ofN_ok`; for `a0`, the doubling and the addition of an
affine point for `a = 0`, `ladDbl` and `ladAdd`), and selects `T` into `R` if the scalar's bit
is set, else `D` (`ladderBody_ok`), for the scalar `k` whose bits are the
table at `L.bits`. `ladder_ok` takes the loop's invariant `Q j` on what `R`
holds, and that an iteration keeps it (`Step`): the callers' invariant is
that `R` represents `[k >>> j]P`, and only they
need the group law and the algebra it is proven with.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-- What a slot holding `x` stands for, modulo `C.p`. -/
abbrev tmv (C : Curve) (n : Nat) (base : Addr) (s : State) (x : Nat) : Fe C :=
  toM C.p (2 ^ (64 * n)) (wordsVal s.mem base x n)

/-- The ladder's slots, modulus and table at offsets that loads and stores
can encode. -/
structure LadA (L : LadderCfg) : Prop where
  sl : ∀ x ∈ ladSlots L, x % 8 = 0
  mod : ModA L.M
  bits : L.bits < 4096
  call : ∀ f m', Mont.callOf L.M = some (f, m') → Mont.ModOk L.M.n m' ∧
    ∀ x ∈ ladSlots L, x + 8 * L.M.n ≤ Mont.own L.M.n

theorem LadA.al {L : LadderCfg} (h : LadA L) : Aligned L.M (· ∈ ladSlots L) :=
  ⟨h.sl, h.mod, fun f m' h' => (h.call f m' h').1⟩

end VG.Proof.Weierstrass.AArch64
