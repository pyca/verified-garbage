module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldS
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Plane
public import VerifiedGarbage.Spec.P384

/-!
# P-384 on x86-64 with AVX512_IFMA: the products with no carries first are right

`mulNI` gives a number congruent to the product of its operands modulo `p`,
from limbs in `[0, 2^52)`, and `sqrNI` the square, from limbs in `[0,
2^51)`; both give limbs in `[0, 2^49)`. The checks are the kernel's
(`check`, `Fld.lean`).
-/

@[expose] public section

-- The interpreter looks up each constant extracted from a literal at every evaluation of it.
set_option compiler.extract_closed false

namespace VG.Proof.Fe48.X86_64.P384N

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.P384N
open VG.Spec.P384 (p)

/-- The constants at `r10`. -/
def kwLitN : List Nat := [21474770420889, 21474770420889, 21474770420889, 21474770420889, 15045402493565, 15045402493565, 15045402493565, 15045402493565, 13086696144269, 13086696144269, 13086696144269, 13086696144269, 21805481853209, 21805481853209, 21805481853209, 21805481853209, 22011640283685, 22011640283685, 22011640283685, 22011640283685, 30532855398847, 30532855398847, 30532855398847, 30532855398847, 13198367392419, 13198367392419, 13198367392419, 13198367392419, 56589733177851924, 56589733177851924, 56589733177851924, 56589733177851924, 42236030053515280, 42236030053515280, 42236030053515280, 42236030053515280, 76005884188098528, 76005884188098528, 76005884188098528, 76005884188098528, 61651957726576614, 61651957726576614, 61651957726576614, 61651957726576614, 94870330010501079, 94870330010501079, 94870330010501079, 94870330010501079, 75730104608620512, 75730104608620512, 75730104608620512, 75730104608620512, 104163402288463872, 104163402288463872, 104163402288463872, 104163402288463872, 80238102282502144, 80238102282502144, 80238102282502144, 80238102282502144, 21865611658278, 21865611658278, 21865611658278, 21865611658278, 13692489367708, 13692489367708, 13692489367708, 13692489367708, 13176892030050, 13176892030050, 13176892030050, 13176892030050, 21947215773754, 21947215773754, 21947215773754, 21947215773754, 22003050348679, 22003050348679, 22003050348679, 22003050348679, 30678884286573, 30678884286573, 30678884286573, 30678884286573, 13164007653551, 13164007653551, 13164007653551, 13164007653551, 15212860061777930, 15212860061777930, 15212860061777930, 15212860061777930, 10991147996676104, 10991147996676104, 10991147996676104, 10991147996676104, 20556164181196784, 20556164181196784, 20556164181196784, 20556164181196784, 16334383396945907, 16334383396945907, 16334383396945907, 16334383396945907, 25627434200072172, 25627434200072172, 25627434200072172, 25627434200072172, 19997956140695536, 19997956140695536, 19997956140695536, 19997956140695536, 28165107036979200, 28165107036979200, 28165107036979200, 28165107036979200, 21128254094049280, 21128254094049280, 21128254094049280, 21128254094049280, 32567663272289, 32567663272289, 32567663272289, 32567663272289, 60742648727681, 60742648727681, 60742648727681, 60742648727681, 4294967296, 4294967296, 4294967296, 4294967296, 4294967295, 4294967295, 4294967295, 4294967295, 9259401935541272704, 9259410765994033280, 9259401935541272704, 9259410765994033280]

theorem kwLitN_eq : kwLitN = kwordsN := by decide +kernel

/-- The constants at `r10` with the masks of lanes (`P384Plane.kwordsP`). -/
def kwLitP : List Nat := kwLitN ++ [0, 0, 0, 0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 0,
  18446744073709551615, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0,
  18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615,
  18446744073709551615, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 18446744073709551615, 0, 0,
  18446744073709551615, 0, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615,
  0, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0,
  18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615,
  18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615]

theorem kwLitP_eq : kwLitP = VG.Impl.Fe48.X86_64.P384Plane.kwordsP := by decide +kernel

/-- The bound on the limbs of the products' results. -/
def U : Nat := 2 ^ 48 + 2 ^ 45

/-- The products' own part of the working space: their slot, at `3264`. -/
def zN : List (Nat × Nat) := [(3264, 32)]

/-- The working space is 8 KB, and the constants are at `r10`. -/
def parC : Par := ⟨.r10, kwLitP, fun _ => 0, 8192, zN, 0⟩

theorem mulN_chk : check { parC with zs := zN } p (bd 16 0 (-2 ^ 63)) (bd 16 (2 ^ 52 - 1) (2 ^ 63 - 1))
    (mulR (p - 1) (wds 8) (wds 8) (rg 0 8) (rg 8 8)) (wds 8) (rg 0 8) ivO (ivO + U) mulNI = some () := by
  decide +kernel

theorem sqrN_chk : check { parC with zs := zN } p (bd 8 0 (-2 ^ 63)) (bd 8 (2 ^ 51 - 1) (2 ^ 63 - 1))
    (mulR (p - 1) (wds 8) (wds 8) (rg 0 8) (rg 0 8)) (wds 8) (rg 0 8) ivO (ivO + U) sqrNI = some () := by
  decide +kernel

/-- A factor's limbs, from its bounds in units. -/
theorem fac_bd {s : State} {K : List EntS} {x : Nat → Fin p} {Y : Int} {c i o B : Nat} {zs : List (Nat × Nat)} (hA : ArgsS 0 8 8 Y 0 zs c K)
    (hH : HoldsS U 0 8 s K x) (hi : i < c) (ho : o = if i < 4 then 0 else 8) (hY : Y * U ≤ B) :
    (∀ j < 8, 0 ≤ (envOf s).v (o + j) (i % 4) ∧ (envOf s).v (o + j) (i % 4) ≤ B) ∧ ofI p (nR 8 s o (i % 4)) = x i := by
  have h1 := hH i (by have := hA.len; omega)
  obtain ⟨e1, e2, e3, e4⟩ := hA.reg i hi
  generalize K.getD i .zero = a at *
  obtain ⟨b, k, u, v⟩ := a
  obtain rfl : b = _ := e1
  obtain rfl : k = _ := e2
  rw [← ho] at h1
  obtain ⟨h2, h3⟩ := (hdS_reg (by split at ho <;> omega)).1 h1
  refine ⟨fun j hj => ?_, h3⟩
  obtain ⟨a1, a2⟩ := h2 j hj
  have e3 : u ≤ Y := e3
  have e4 : v ≤ 0 := e4
  have := Int.mul_le_mul_of_nonneg_right e3 (Int.natCast_nonneg U)
  have := Int.mul_le_mul_of_nonneg_right e4 (Int.natCast_nonneg U)
  rw [Int.zero_mul] at this
  constructor <;> omega

/-- `mulNI` and `sqrNI`, for any parts of the working space with the blocks' slots that the products' own slot is in: factors
within `7 U` (a square's) or `14 U` (a product's) and not negative, and results in `[0, U]`. -/
theorem prodsC {zs0 : List (Nat × Nat)} (hs : SubZ zs0 zN) : ProdsS { parC with zs := zs0 } p 8 8 U 7 14 0 zN sqrNI mulNI := by
  have hm : 1 ≤ p := by unfold VG.Spec.P384.p; decide
  have hw : ∀ z ∈ zN, z.1 + z.2 < 2 ^ 62 := by decide
  have hcst : 4 ≤ kwLitP.length := by decide +kernel
  refine ⟨hcst, fun {s₀} hc {K x} hA hH => ?_, fun {s₀} hc {K x} hA hH => ?_⟩
  · have hc' := hc.zs hs hw
    have hX (k : Nat) (hk : k < 4) := fac_bd (o := 0) (B := 2 ^ 51 - 1) hA hH hk (by rw [ite_eq_left hk]) (by unfold U; omega)
    have w1 : Within 8 0 (2 ^ 51 - 1) s₀ := fun r hr k hk => by
      have := (hX k hk).1 r hr
      rw [Nat.zero_add, Nat.mod_eq_of_lt hk] at this
      exact this
    refine WP.mono (prod_ok (hc'.vs hcst (Vs.refl _ _)) w1 (by omega) (by unfold ivO; omega) (by unfold ivO U; omega) sqrN_chk)
      fun s ⟨v, h2⟩ => ?_
    refine ⟨v.mono hs, holds_prodS v hA hH fun k hk => (hdS_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (h2 k hk).2 j hj
      unfold ivO at this
      rw [Int.one_mul, Int.zero_mul]
      constructor <;> omega
    · have e := (hX k hk).2
      rw [Nat.mod_eq_of_lt hk] at e
      rw [(h2 k hk).1, e]
  · have hc' := hc.zs hs hw
    have hX (i : Nat) (hi : i < 8) := fac_bd (o := if i < 4 then 0 else 8) (B := 2 ^ 52 - 1) hA hH hi rfl (by unfold U; omega)
    have w1 : Within 16 0 (2 ^ 52 - 1) s₀ := fun r hr k hk => by
      by_cases h8 : r < 8
      · have := (hX k (by omega)).1 r h8
        rw [ite_eq_left hk, Nat.zero_add, Nat.mod_eq_of_lt hk] at this
        exact this
      · have := (hX (4 + k) (by omega)).1 (r - 8) (by omega)
        rw [ite_eq_right (by omega), show (4 + k) % 4 = k by omega, show 8 + (r - 8) = r by omega] at this
        exact this
    refine WP.mono (prod_ok (hc'.vs hcst (Vs.refl _ _)) w1 (by omega) (by unfold ivO; omega) (by unfold ivO U; omega) mulN_chk)
      fun s ⟨v, h2⟩ => ?_
    refine ⟨v.mono hs, holds_prodS v hA hH fun k hk => (hdS_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (h2 k hk).2 j hj
      unfold ivO at this
      rw [Int.one_mul, Int.zero_mul]
      constructor <;> omega
    · have e := (hX k (by omega)).2
      rw [ite_eq_left hk, Nat.mod_eq_of_lt hk] at e
      have e' := (hX (4 + k) (by omega)).2
      rw [ite_eq_right (by omega), show (4 + k) % 4 = k by omega] at e'
      rw [(h2 k hk).1, e, e']

end VG.Proof.Fe48.X86_64.P384N
