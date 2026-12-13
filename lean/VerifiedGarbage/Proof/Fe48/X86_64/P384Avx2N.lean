module

-- separate module: the products' kernel checks, which take seconds, apart from the comb's proof that uses them

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Loop
public import VerifiedGarbage.Proof.Fe48.X86_64.FldA
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Avx2N
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.PowLit
import all Init.Data.Nat.Bitwise.Basic

/-!
# P-384 on x86-64 with AVX2: products of four field elements of small limbs

`mul4n` and `sqr4n` (`Impl/Fe48/X86_64/P384Avx2N.lean`), checked as `P384Loop.lean`'s products are, for factors whose
limbs are within `±7 U` and results whose limbs are in `[0, U]`, for `U = 2^48 + 2^14`.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Avx2N

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Proof.Fe48.X86_64
open VG.Spec.P384 (p)

/-- The bound on the limbs of the products' results. -/
def U : Nat := 2 ^ 48 + 2 ^ 14

/-- The constants at `r10`: `P384Loop.lean`'s for AVX2, four zero words, and `nb`'s. -/
def cstN : List Nat := kwLit2 ++ [0, 0, 0, 0, 4503668346847216, 4503668346847216, 4503668346847216, 4503668346847216, 4503599627370480,
  4503599627370480, 4503599627370480, 4503599627370480, 4503530907893728, 4503530907893728, 4503530907893728, 4503530907893728]

def parN : Par := { par .avx2 with cst := cstN }

theorem mulN_chk : checkM (hd 8) { parN with zs := Avx2.zones } p (bd 8 (-(7 * U)) (-2 ^ 63)) (bd 8 (7 * U) (2 ^ 63 - 1)) (7 * U) 992 8
    (linR (p - 1) (wds 8) (rg 0 8)) xp (linM (p - 1) (wds 8) 8) yp (wds 8) (rg 0 8) ivO (ivO + U) Avx2.mulSplitN (Avx2.mulTiles ++ Avx2.carN) = some () := by
  decide +kernel

theorem sqrN_chk : checkM (hd 8) { parN with zs := Avx2.zones } p (bd 8 (-(7 * U)) (-2 ^ 63)) (bd 8 (7 * U) (2 ^ 63 - 1)) (7 * U) 992 0
    (linR (p - 1) (wds 8) (rg 0 8)) xp (linR (p - 1) (wds 8) (rg 0 8)) xp (wds 8) (rg 0 8) ivO (ivO + U) Avx2.sqrSplitN (Avx2.sqrTiles ++ Avx2.carN) = some () := by
  decide +kernel

/-- The code of the products. -/
def sqN : List Instr := Avx2.sqrSplitN ++ Avx2.sqrTiles ++ Avx2.carN
def mlN : List Instr := Avx2.mulSplitN ++ Avx2.mulTiles ++ Avx2.carN

theorem bd_args {s : State} {K : List EntN} {x : Nat → Fin p} {c : Nat} (hA : ArgsA 0 8 63 7 Avx2.zones c K) (hH : HoldsA U 0 8 s K x)
    {i : Nat} (hi : i < c) : HdA U 0 8 s ⟨if i < 4 then 0 else 63, i % 4, (K.getD i .zero).hi, (K.getD i .zero).lo⟩ (x i) ∧
      (K.getD i .zero).hi ≤ 7 ∧ (K.getD i .zero).lo ≤ 7 := by
  have h1 := hH i (by have := hA.len; omega)
  obtain ⟨e1, e2, e3, e4⟩ := hA.reg i hi
  generalize K.getD i .zero = a at *
  obtain ⟨b, k, u, v⟩ := a
  obtain rfl : b = _ := e1
  obtain rfl : k = _ := e2
  exact ⟨h1, e3, e4⟩

theorem within7 {a b : Nat} {z : Int} (ha : a ≤ 7) (hb : b ≤ 7) (h : -((b * U : Nat) : Int) ≤ z ∧ z ≤ (a * U : Nat)) :
    -((7 * U : Nat) : Int) ≤ z ∧ z ≤ (7 * U : Nat) := by
  have := Nat.mul_le_mul_right U ha
  have := Nat.mul_le_mul_right U hb
  omega

/-- `mul4n` and `sqr4n` (but for the `call`), for any parts of the working space with the blocks' slots that the products' own are in. -/
theorem prodsN {zs0 : List (Nat × Nat)} (hs : SubZ zs0 Avx2.zones) : ProdsA { parN with zs := zs0 } p 8 63 U 7 Avx2.zones sqN mlN := by
  have hm : 1 ≤ p := by unfold VG.Spec.P384.p; decide
  have hw : ∀ z ∈ Avx2.zones, z.1 + z.2 < 2 ^ 62 := by decide
  have hy : ∀ i < 8, 992 + 32 * i + 32 ≤ ({ parN with zs := Avx2.zones } : Par).win ∧ inZ Avx2.zones (992 + 32 * i) = true := by decide
  refine ⟨show 4 ≤ cstN.length by decide, fun {s₀} hc {K x} hA hH => ?_, fun {s₀} hc {K x} hA hH => ?_⟩
  · have hc' := hc.zs hs hw
    have hX (k : Nat) (hk : k < 4) := (hdA_reg (al := 0) (o := 0) (n := 8) (s := s₀) (k := k) (x := x k) (by omega)).1 (by
      have := (bd_args hA hH hk).1; rwa [ite_eq_left hk, Nat.mod_eq_of_lt hk] at this)
    have hwi : Within 8 (-(7 * U : Nat)) (7 * U) s₀ := fun r hr k hk => by
      have := (hX k hk).1 r hr
      rw [Nat.zero_add] at this
      exact within7 (bd_args hA hH hk).2.1 (bd_args hA hH hk).2.2 this
    rw [sqN, List.append_assoc]
    refine WP.mono (checkM_wp hm hc' (hwi.envM (u := 7 * U) (o := 992) (n := 0) fun i hi => absurd hi (Nat.not_lt_zero i)) (rg_lt (by decide))
      (fun i hi => absurd hi (Nat.not_lt_zero i)) (by unfold ivO; omega) (by unfold ivO U; omega) sqrN_chk) fun s ⟨σ, hs', H⟩ => ?_
    have v := hs'.vs hc'.small
    refine ⟨v.mono hs, holds_prodA v hA hH fun k hk => (hdA_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (H k hk).2 (0 + j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
      unfold ivO at this; omega
    · obtain ⟨⟨V, X, Y, -, hX', hY, hR⟩, -⟩ := H k hk
      rw [linR_ok _ (rg_lt (by decide)), sumL_rg] at hX' hY
      rw [sumL_rg] at hR
      have e1 : ofI p X = x k := (ofI_dvd hX').trans (hX k hk).2
      have e2 : ofI p Y = x k := (ofI_dvd hY).trans (hX k hk).2
      exact (ofI_dvd hR).trans ((ofI_mul X Y).trans (by rw [e1, e2]))
  · have hc' := hc.zs hs hw
    have hX (k : Nat) (hk : k < 4) := (hdA_reg (al := 0) (o := 0) (n := 8) (s := s₀) (k := k) (x := x k) (by omega)).1 (by
      have := (bd_args hA hH (show k < 8 by omega)).1; rwa [ite_eq_left hk, Nat.mod_eq_of_lt hk] at this)
    have hY0 (k : Nat) (hk : k < 4) : HdA U 0 8 s₀ ⟨63, k, (K.getD (4 + k) .zero).hi, (K.getD (4 + k) .zero).lo⟩ (x (4 + k)) := by
      have := (bd_args hA hH (show 4 + k < 8 by omega)).1
      rwa [ite_eq_right (by omega), show (4 + k) % 4 = k by omega] at this
    have hwi : Within 8 (-(7 * U : Nat)) (7 * U) s₀ := fun r hr k hk => by
      have := (hX k hk).1 r hr
      rw [Nat.zero_add] at this
      exact within7 (bd_args hA hH (show k < 8 by omega)).2.1 (bd_args hA hH (show k < 8 by omega)).2.2 this
    rw [mlN, List.append_assoc]
    refine WP.mono (checkM_wp hm hc' (hwi.envM (u := 7 * U) (o := 992) (n := 8) fun i hi k hk => ?_) (rg_lt (by decide))
      (fun i hi => ⟨by show _ = 0; omega, hy i hi⟩) (by unfold ivO; omega) (by unfold ivO U; omega) mulN_chk) fun s ⟨σ, hs', H⟩ => ?_
    · have := (hY0 k hk).bd i hi
      dsimp only at this
      rw [pl_mem (o := 992) (by decide)] at this
      exact within7 (bd_args hA hH (show 4 + k < 8 by omega)).2.1 (bd_args hA hH (show 4 + k < 8 by omega)).2.2 this
    have v := hs'.vs hc'.small
    refine ⟨v.mono hs, holds_prodA v hA hH fun k hk => (hdA_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (H k hk).2 (0 + j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
      unfold ivO at this; omega
    · obtain ⟨⟨V, X, Y, hV, hX', hY, hR⟩, -⟩ := H k hk
      rw [linR_ok _ (rg_lt (by decide)), sumL_rg] at hX'
      rw [linM, linM_ok] at hY
      rw [sumL_rg] at hR
      have e1 : ofI p X = x k := (ofI_dvd hX').trans (hX k hk).2
      have e2 : ofI p Y = x (4 + k) := by
        refine (ofI_dvd hY).trans (Eq.trans (congrArg (ofI p) ?_) (hY0 k hk).val)
        exact sumL_congr fun j hj => (hV j (List.mem_range.1 hj)).trans (pl_mem (by decide)).symm
      exact (ofI_dvd hR).trans ((ofI_mul X Y).trans (by rw [e1, e2]))

/-- `sqr4n`, its tiles called, does what the block `sqN` does. -/
theorem sqN_P (s : State) (Q : State → Prop) (h : WP isa (.block sqN) s Q) : WP isa Impl.Fe48.X86_64.P384.sqr4n.inlineAll s Q := by
  show WP isa (.seq (.block Avx2.sqrSplitN) (.seq (.block Avx2.sqrTiles) (.block Avx2.carN))) s Q
  rw [sqN, List.append_assoc, WP.block_append_iff] at h
  exact WP.seq (WP.mono h fun t ht => WP.seq ((WP.block_append_iff).1 ht))

/-- `mul4n`, its tiles called, does what the block `mlN` does. -/
theorem mlN_P (s : State) (Q : State → Prop) (h : WP isa (.block mlN) s Q) : WP isa Impl.Fe48.X86_64.P384.mul4n.inlineAll s Q := by
  show WP isa (.seq (.block Avx2.mulSplitN) (.seq (.block Avx2.mulTiles) (.block Avx2.carN))) s Q
  rw [mlN, List.append_assoc, WP.block_append_iff] at h
  exact WP.seq (WP.mono h fun t ht => WP.seq ((WP.block_append_iff).1 ht))

end VG.Proof.Fe48.X86_64.P384.Avx2N
