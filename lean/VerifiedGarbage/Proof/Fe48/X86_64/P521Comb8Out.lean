module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Mid
public import VerifiedGarbage.Proof.Fe48.X86_64.P521TailRun
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Syms

/-!
# The P-521 comb of eight lanes: from the halves to the tail

The halves' results and half 0's constants copied to the tail's places (`out8_ok`), where the tail's elements hold
them (`tiT`), as atoms `Et` of the halves' atoms.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Comb8

open VG VG.X86_64 VG.Impl.Fe48.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64.Wide
open VG.Proof.Fe48.X86_64.Halves (At Fr hview hmem hs)
open VG.Proof.Fe48.X86_64.P521.HComb (kwN cwN cB)
open VG.Proof.Fe48.X86_64.P521W (UW)
open VG.Impl.Fe48.X86_64.P521Comb8 (mv fromHalf out CS4 KT4)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Spec.P521 (p)

section Out
variable {base : Addr}

/-- The copies `fromHalf h n v a` makes. -/
def cpF (h n v a : Nat) : List (Nat × Nat) := (List.range n).map fun j => (2 * v + 64 * j + 32 * h, a + 32 * j)

theorem fromHalf_eq (h n v a : Nat) : fromHalf h n v a = (cpF h n v a).flatMap fun x => mv x.1 x.2 := by
  simp only [fromHalf, cpF, List.flatMap_map]

def cpOut : List (Nat × Nat) :=
  cpF 0 11 P521Half.CS CS4 ++ cpF 0 15 P521Half.KT KT4 ++
    (List.range 6).flatMap fun e => cpF (e / 3) 11 (P521Half.resAt.getD (e % 3) 0) (P521Tail.inAt.getD e 0)

theorem out_eq : out = cpOut.flatMap fun x => mv x.1 x.2 := by
  simp only [out, cpOut, fromHalf_eq, List.flatMap_append, List.flatMap_assoc]

/-- What the copies write. -/
def outW : List (Nat × Nat) := [(3328, 1408), (6848, 704), (8192, 352), (24096, 480)]

theorem cpOut_ok : (∀ x ∈ cpOut, x.1 + 32 ≤ 24576 ∧ x.2 + 32 ≤ 24576) ∧
    cpOut.Pairwise (fun x y => (x.2 + 32 ≤ y.2 ∨ y.2 + 32 ≤ x.2) ∧ (x.2 + 32 ≤ y.1 ∨ y.1 + 32 ≤ x.2)) ∧
    ∀ w ∈ cpOut.map (fun x => (x.2, 32)), ∃ w' ∈ outW, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  decide +kernel

theorem cpF_mem {h n v a j : Nat} (hj : j < n) : (2 * v + 64 * j + 32 * h, a + 32 * j) ∈ cpF h n v a :=
  List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

theorem cpOut_res {e j : Nat} (he : e < 6) (hj : j < 11) :
    (2 * P521Half.resAt.getD (e % 3) 0 + 64 * j + 32 * (e / 3), P521Tail.inAt.getD e 0 + 32 * j) ∈ cpOut :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨e, List.mem_range.2 he, cpF_mem hj⟩)

theorem out8_ok {f : State} (hS : Scr f base 24576) :
    WP isa (.block (out ++ P521Tree.setR10 KT4 ++ VG.Impl.Fe48.X86_64.LanesK.kInit)) f fun g =>
      g.gpr .r10 = base + BitVec.ofNat 64 KT4 ∧ KeepRegs [.r10, .rax] f g ∧ KOk kFix g ∧ g.syms = f.syms ∧
      Unch base outW f.mem g.mem ∧
      ∀ x ∈ cpOut, ∀ k < 4, word g.mem base (x.2 + 8 * k) = word f.mem base (x.1 + 8 * k) := by
  obtain ⟨o1, o2, o3⟩ := cpOut_ok
  rw [List.append_assoc, WP.block_append_iff, out_eq]
  refine WP.mono_syms (mvs_ok cpOut f hS o1 o2) fun e ⟨⟨eg, erd, ewr, _, _⟩, Ue, We⟩ se => ?_
  have ke : KeepRegs [] f e := ⟨fun r _ => by rw [eg], erd, ewr⟩
  refine WP.mono (P521.HComb.kblk_ok e KT4 (by decide) (by decide)) fun g ⟨g10, gm, kg, kk, sg, _⟩ => ?_
  refine ⟨by rw [g10, ke.gpr .rdi (by decide), hS.rdi], (ke.mono (by decide)).trans kg, kk, sg.trans se,
    by rw [gm]; exact Ue.cover o3, fun x hx k hk => by rw [gm]; exact We x hx k hk⟩

/-- Places of the tail copied from places of a half. -/
theorem pl_cp {g f : State} (gdi : g.gpr .rdi = base) (fdi : f.gpr .rdi = base) {h q q' l : Nat} (hq : 32 ≤ q)
    (hq' : 32 ≤ q') (hl : l < 4) (hb : 32 * (q' - 32) + 352 ≤ W8)
    (hw : ∀ j < 11, word g.mem base (32 * (q - 32) + 32 * j + 8 * l) =
      word f.mem base (2 * (32 * (q' - 32)) + 64 * j + 32 * h + 8 * l)) :
    ∀ j < 11, pl 0 g (q + j) l = pl 0 (hview base W8 h f) (q' + j) l := fun j hj => by
  rw [pl_slot gdi (by omega), pl_slot (s := hview base W8 h f) fdi (by omega)]
  show _ = (word (hmem base W8 h f.mem) base _).toInt
  rw [hmem_word (by omega) (by unfold W8 at hb ⊢; omega) (by decide),
    show 32 * (q + j - 32) + 8 * l = 32 * (q - 32) + 32 * j + 8 * l by omega, hw j hj]
  congr 2
  unfold hs; omega

end Out

end VG.Proof.Fe48.X86_64.P521Comb8
