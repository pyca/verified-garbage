module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Chain
public import VerifiedGarbage.Proof.Weierstrass.Step5r4
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

/-!
# P-384 on x86-64 with AVX512_IFMA: the six-base comb's column computes `2 R + T`

The column's products (`chO`, with the biases' values zero) are the step's (`Step5r4.Prods`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open Fin.CommRing Fin.NatCast

variable {m : Nat} [NeZero m]

theorem ofNat_lit (c : Nat) : Fin.ofNat m c = (c : Fin m) := Fin.ofNat_eq_cast m c

theorem ch_prods (env : Nat → Fin m) (hok : ∀ q ∈ chO, env q.1 = evF env q.2.1 * evF env q.2.2)
    (h12 : env 12 = 0) (h13 : env 13 = 0) :
    VG.Proof.Weierstrass.Step5r4.Prods (env 4) (env 5) (env 7) (2 * env 8) (env 9) (env 10) (env 11) (env 0) (env 1) (env 2)
      (env 16) (env 17) (env 18) (env 20) (env 21) (env 22) (env 24) (env 25) (env 26) (env 28) (env 29)
      (env 30) (env 31) (env 32) (env 33) (env 34) (env 35) := by
  simp only [chO, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false,
    Bool.cond_true, ofNat_lit, h12, h13, Nat.cast_one, Nat.cast_ofNat] at hok
  obtain ⟨h16, h17, h18, -, h20, h21, h22, -, h24, h25, h26, -, h28, h29, h30, h31, h32, h33, h34, h35⟩ := hok
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h16]; ring
  · rw [h17]; ring
  · rw [h18]; ring
  · rw [h20, h17, h18]; ring
  · rw [h21]; ring
  · rw [h22, h18]; ring
  · rw [h24, h20, h21, h17, h18]; ring
  · rw [h25, h20, h21]; ring
  · rw [h26]; ring
  · rw [h28, h24, h26, h20, h21, h17, h18]; ring
  · rw [h29, h24, h26, h20, h21, h17, h18]; ring
  · rw [h30, h20, h21]; ring
  · rw [h31]; ring
  · rw [h32, h24, h26, h29, h20, h21, h17, h18]; ring
  · rw [h33]; ring
  · rw [h34]; ring
  · rw [h35]; ring

end VG.Proof.Fe48.X86_64.P384C6
