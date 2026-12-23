module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384N
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Fe48.X86_64.LinLoop
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.X25519.X86_64.Iter
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega

/-!
# P-384 on x86-64 with AVX512_IFMA: doublings in the slope plane are programs of checked blocks

`lin1` and `lin2` (`Impl/Fe48/X86_64/P384Plane.lean`) with `mulNI` between and after them are a program of
`FldS.lean`'s blocks that leaves the point's four elements where it found them, in `[0, U]`, with the bias's
slot unchanged (`dbl_run`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Plane

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N

/-- The parts of the working space the doubling writes: the point's copy and the products' slot. -/
def zP : List (Nat × Nat) := [(896, 256), (1664, 256), (3264, 32)]

def parP : Par := { parC with zs := zP }

theorem parP_sub : SubZ parP.zs zN := by decide

theorem prodsP : ProdsS parP Spec.P384.p 8 8 U 7 14 0 zN sqrNI mulNI := prodsC parP_sub

/-- The bias in all four lanes of its slot. -/
def bK : List EntS := (List.range 4).map fun k => ⟨pB, k, 8, -7⟩

/-- The point `[s, η, t, H]` in `ymm0`–`ymm7`, and the bias. -/
def ptK : List EntS := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩] ++ bK

/-- The doubling's two linear blocks. -/
def out1 : List Out := [⟨0, 0, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨0, 3, [⟨2, 1, false⟩, ⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩, ⟨8, 2, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨8, 3, [⟨2, 1, false⟩, ⟨7, 1, false⟩]⟩, ⟨60, 0, [⟨0, 1, false⟩]⟩, ⟨60, 1, [⟨1, 1, false⟩]⟩, ⟨60, 2, [⟨2, 1, false⟩]⟩, ⟨60, 3, [⟨3, 1, false⟩]⟩, ⟨52, 0, [⟨4, 1, false⟩]⟩, ⟨52, 1, [⟨5, 1, false⟩]⟩, ⟨52, 2, [⟨6, 1, false⟩]⟩, ⟨52, 3, [⟨7, 1, false⟩]⟩]
def out2 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨9, 1, false⟩]⟩, ⟨8, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨8, 3, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨11, 1, false⟩]⟩, ⟨52, 0, [⟨8, 1, false⟩]⟩, ⟨52, 1, [⟨9, 1, false⟩]⟩, ⟨52, 2, [⟨10, 1, false⟩]⟩, ⟨52, 3, [⟨11, 1, false⟩]⟩]

def dblB : List Blk := [.lin out1 (lin1 pS pB), .mul, .lin out2 (lin2 pS pB), .mul]

theorem dbl_run : RunS parP 8 8 7 14 0 16 zN ptK dblB ptK := by decide +kernel

/-- A point in the slope plane: `(s, η, t, H)`. -/
structure PS (m : Nat) where
  s : Fin m
  eta : Fin m
  t : Fin m
  H : Fin m

/-- Its doubling (crypto-notes' `dbl`). -/
def PS.dbl {m : Nat} [NeZero m] (S : PS m) : PS m :=
  let w := S.H - S.s
  let e := w - S.t
  let F := S.s * e - w * w
  ⟨e * e * (S.s * e), S.eta * F, F * F, S.t * S.t * F⟩

/-- The program's values: the point's, then the bias's (zero). -/
def psV {m : Nat} [NeZero m] (S : PS m) (i : Nat) : Fin m :=
  match i with
  | 0 => S.s
  | 1 => S.eta
  | 2 => S.t
  | 3 => S.H
  | _ => 0

/-- A doubling's values. -/
theorem dblX {m : Nat} [NeZero m] (S : PS m) : ∀ i < 8, seqX (psV S) dblB i = psV S.dbl i := by
  intro i hi
  obtain ⟨s, eta, t, H⟩ := S
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [dblB, seqX, Blk.val, outX, out1, out2,
      evF, ml4, List.getD_cons_zero, List.getD_cons_succ, psV, PS.dbl, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false,
      Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-! ## Entry into the plane -/

/-- The entry's inputs: `x R`, `y R`, `R⁻¹` and 1 in the lanes of the slot at `pC`, and the bias. -/
def entK : List EntS := [⟨pC, 0, 1, 0⟩, ⟨pC, 1, 1, 0⟩, ⟨pC, 2, 1, 0⟩, ⟨pC, 3, 1, 0⟩] ++ bK

/-- The entry's linear blocks. -/
def eo0 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, []⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨2, 1, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩]⟩, ⟨8, 2, []⟩, ⟨8, 3, []⟩, ⟨68, 0, [⟨0, 1, false⟩]⟩, ⟨68, 1, [⟨1, 1, false⟩]⟩, ⟨68, 2, [⟨2, 1, false⟩]⟩, ⟨68, 3, [⟨3, 1, false⟩]⟩, ⟨52, 0, [⟨4, 1, false⟩]⟩, ⟨52, 1, [⟨5, 1, false⟩]⟩, ⟨52, 2, [⟨6, 1, false⟩]⟩, ⟨52, 3, [⟨7, 1, false⟩]⟩]

def eo1 : List Out := [⟨0, 0, [⟨1, 2, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨7, 1, true⟩, ⟨9, 1, false⟩]⟩, ⟨0, 2, []⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨1, 2, false⟩]⟩, ⟨8, 1, [⟨0, 3, false⟩, ⟨7, 3, false⟩]⟩, ⟨8, 2, []⟩, ⟨8, 3, []⟩, ⟨84, 0, [⟨0, 1, false⟩]⟩, ⟨84, 1, [⟨1, 1, false⟩]⟩, ⟨52, 0, [⟨8, 1, false⟩]⟩, ⟨52, 1, [⟨9, 1, false⟩]⟩, ⟨52, 2, [⟨10, 1, false⟩]⟩, ⟨52, 3, [⟨11, 1, false⟩]⟩]

def eo2 : List Out := [⟨0, 0, [⟨4, 3, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨0, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩]⟩, ⟨8, 3, []⟩, ⟨84, 1, [⟨5, 1, false⟩]⟩, ⟨84, 2, [⟨1, 1, false⟩]⟩, ⟨52, 0, [⟨6, 1, false⟩]⟩, ⟨52, 1, [⟨7, 1, false⟩]⟩, ⟨52, 2, [⟨8, 1, false⟩]⟩, ⟨52, 3, [⟨9, 1, false⟩]⟩]

def eo3 : List Out := [⟨0, 0, [⟨5, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨7, 1, false⟩]⟩, ⟨0, 2, []⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨7, 1, false⟩]⟩, ⟨8, 2, []⟩, ⟨8, 3, []⟩, ⟨84, 0, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨84, 1, [⟨4, 1, false⟩]⟩, ⟨84, 3, [⟨2, 1, false⟩]⟩, ⟨52, 0, [⟨6, 1, false⟩]⟩, ⟨52, 1, [⟨7, 1, false⟩]⟩, ⟨52, 2, [⟨8, 1, false⟩]⟩, ⟨52, 3, [⟨9, 1, false⟩]⟩]

def eo4 : List Out := [⟨0, 0, [⟨1, 1, false⟩]⟩, ⟨0, 1, [⟨5, 2, false⟩]⟩, ⟨0, 2, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨9, 1, false⟩]⟩, ⟨0, 3, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨8, 0, [⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨8, 1, false⟩]⟩, ⟨8, 2, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨9, 1, false⟩]⟩, ⟨8, 3, [⟨6, 1, false⟩]⟩, ⟨52, 0, [⟨7, 1, false⟩]⟩, ⟨52, 1, [⟨8, 1, false⟩]⟩, ⟨52, 2, [⟨9, 1, false⟩]⟩, ⟨52, 3, [⟨10, 1, false⟩]⟩]

def entB : List Blk := [.lin eo0 (VG.Impl.Fe48.X86_64.Lanes.genLin mb entIn0 entOut0), .mul, .lin eo1 (VG.Impl.Fe48.X86_64.Lanes.genLin mb entIn1 entOut1), .mul,
  .lin eo2 (VG.Impl.Fe48.X86_64.Lanes.genLin mb entIn2 entOut2), .mul, .lin eo3 (VG.Impl.Fe48.X86_64.Lanes.genLin mb entIn3 entOut3), .mul,
  .lin eo4 (VG.Impl.Fe48.X86_64.Lanes.genLin mb entIn4 entOut4), .mul]

theorem ent_run : RunS parP 8 8 7 14 0 16 zN entK entB ptK := by decide +kernel

/-- The entry's values: crypto-notes' tangent coordinates, with `H = N q² = 2 m N - N²`. -/
def entPS {m : Nat} [NeZero m] (x y : Fin m) : PS m :=
  let q := (Fin.ofNat m 2 * y) * (Fin.ofNat m 2 * y)
  let M := (x - 1) * (Fin.ofNat m 3 * x + Fin.ofNat m 3)
  let D := Fin.ofNat m 3 * x * q - M * M
  let mm := M * D
  let N := Fin.ofNat m 2 * mm - q * q
  ⟨D * D * D, Fin.ofNat m 2 * y * N, N * N, N * (q * q)⟩

/-- The inputs' values. -/
def entV {m : Nat} [NeZero m] (X Y Ri : Fin m) (i : Nat) : Fin m :=
  match i with
  | 0 => X
  | 1 => Y
  | 2 => Ri
  | 3 => 1
  | _ => 0

theorem entX {m : Nat} [NeZero m] (X Y Ri : Fin m) : ∀ i < 8, seqX (entV X Y Ri) entB i = psV (entPS (X * Ri) (Y * Ri)) i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [entB, seqX, Blk.val, outX, eo0, eo1, eo2, eo3, eo4,
      evF, ml4, List.getD_cons_zero, List.getD_cons_succ, psV, entPS, entV, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false,
      Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-- The entry's code is the blocks'. -/
theorem entCode_eq : entCode.inlineAll = seqC sqrNI mulNI entB := rfl

/-! ## The loop of doublings -/

section Loop
open VG.Proof.Weierstrass (Unch)
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono movRbx_ok)
open VG.Proof.Weierstrass.X86_64 (countLoop_ok decRbx_ok testRbx_ok)

/-- Elements, in states with the same vectors, memory and `rdi`. -/
theorem holdsS_vk {m n U : Nat} [NeZero m] {s t : State} (hv : ∀ r k, (envOf t).v r k = (envOf s).v r k) (hm : t.mem = s.mem)
    (hd : t.gpr .rdi = s.gpr .rdi) {K : List EntS} {x : Nat → Fin m} (h : HoldsS U 0 n s K x) : HoldsS U 0 n t K x := by
  have e (q k : Nat) : pl 0 t q k = pl 0 s q k := by
    by_cases hq : q < 32
    · rw [pl_reg 0 t hq, pl_reg 0 s hq, hv]
    · rw [pl_slot rfl (by omega), pl_slot rfl (by omega), hm, hd]
  intro i hi
  have h' := h i hi
  exact ⟨fun j hj => by rw [e]; exact h'.bd j hj, by simp only [e]; exact h'.val⟩

/-- Scalar code that keeps all but `rbx` keeps the context. -/
theorem ctx_keeps {s t : State} (hc : Ctx parP s) (k : Keeps [.rbx] s t) : Ctx parP t :=
  ctx_of_cst (fun _ => rfl) hc (k.1 _ (by decide)) (k.1 _ (by decide)) k.2.2.1 k.2.2.2 fun _ _ => by rw [k.2.1]

/-- `k` doublings. -/
def PS.dbls {m : Nat} [NeZero m] (S : PS m) : Nat → PS m
  | 0 => S
  | k + 1 => (S.dbls k).dbl

/-- One doubling. -/
theorem dbl_ok {S : PS Spec.P384.p} {s₀ : State} (hc : Ctx parP s₀) (hH : HoldsS U 0 8 s₀ ptK (psV S)) :
    WP isa dblP.inlineAll s₀ fun s => Vs parP s₀ s ∧ Ctx parP s ∧ HoldsS U 0 8 s ptK (psV S.dbl) :=
  run_okS prodsP (by decide) (by decide) dbl_run hc hH fun i hi => dblX S i hi

/-- What the loop keeps: the context, the memory outside `zP`, and every general register but `rbx`. -/
structure LoopK (s₀ s : State) : Prop where
  ctx : Ctx parP s
  mem : Unch (s₀.gpr .rdi) zP s₀.mem s.mem
  gpr : ∀ r, r ≠ .rbx → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- The count of the loop. -/
theorem decTest_ok (s : State) {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 32) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)]) s fun t =>
      (t.gpr .rbx = BitVec.ofNat 64 (j - 1) ∧ t.zf = some (decide (j - 1 = 0)) ∧ Keeps [.rbx] s t) ∧
        ∀ r k, (envOf t).v r k = (envOf s).v r k := by
  refine vk rfl ?_
  rw [show ([.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)] : List Instr) =
    [.alu .sub .rbx (.imm 1)] ++ [.alu .test .rbx (.reg .rbx)] from rfl, WP.block_append_iff]
  refine WP.mono (decRbx_ok s hj (by omega) hb) fun t₁ ⟨hb₁, k₁⟩ => ?_
  refine WP.mono (testRbx_ok t₁ (j := j - 1) (by omega) hb₁) fun t ⟨hz, k⟩ => ?_
  exact ⟨by rw [k.1 _ (by simp)]; exact hb₁, hz, k₁.trans (k.mono (by simp))⟩

/-- `n` doublings. -/
theorem dblLoop_ok {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 31) {S : PS Spec.P384.p} {s₀ : State} (hc : Ctx parP s₀)
    (hH : HoldsS U 0 8 s₀ ptK (psV S)) :
    WP isa (dblLoop n).inlineAll s₀ fun s => LoopK s₀ s ∧ HoldsS U 0 8 s ptK (psV (S.dbls n)) := by
  show WP isa (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))])
    (.loop (.seq dblP.inlineAll (.block [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)])) .ne)) s₀ _
  refine WP.seq (WP.mono (vk rfl (movRbx_ok s₀ _)) fun s₁ ⟨⟨hb₁, k₁⟩, v₁⟩ => ?_)
  let Inv (j : Nat) (s : State) : Prop :=
    LoopK s₀ s ∧ HoldsS U 0 8 s ptK (psV (S.dbls (n - j))) ∧ s.gpr .rbx = BitVec.ofNat 64 j
  refine countLoop_ok (Inv := Inv) (fun j s hj hjn ⟨L, H, hb⟩ => ?_) (fun s ⟨L, H, _⟩ => ⟨L, H⟩) hn ?_
  · refine WP.seq (WP.mono (dbl_ok L.ctx H) fun s' ⟨v', c', H'⟩ => ?_)
    have hb' : s'.gpr .rbx = BitVec.ofNat 64 j := by rw [v'.gpr]; exact hb
    refine WP.mono (decTest_ok s' hj (by omega) hb') fun t ⟨⟨hbt, hz, k⟩, vt⟩ => ⟨⟨⟨ctx_keeps c' k, ?_, ?_, ?_, ?_⟩, ?_, hbt⟩, hz⟩
    · intro x hx
      rw [k.2.1, v'.mem x (by rw [L.gpr _ (by decide)]; exact hx)]
      exact L.mem x hx
    · intro r hr; rw [k.1 r (by simpa using hr), v'.gpr, L.gpr r hr]
    · rw [k.2.2.1, v'.rd, L.rd]
    · rw [k.2.2.2, v'.wr, L.wr]
    · rw [show n - (j - 1) = (n - j) + 1 by omega]
      exact holdsS_vk vt k.2.1 (k.1 _ (by decide)) H'
  · refine ⟨⟨ctx_keeps hc k₁, fun x _ => by rw [k₁.2.1], fun r hr => k₁.1 r (by simpa using hr), k₁.2.2.1, k₁.2.2.2⟩, ?_, ?_⟩
    · rw [Nat.sub_self]; exact holdsS_vk v₁ k₁.2.1 (k₁.1 _ (by decide)) hH
    · rw [hb₁]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

end Loop

end VG.Proof.Fe48.X86_64.P384Plane
