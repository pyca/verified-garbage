module

public import VerifiedGarbage.Impl.P384.AArch64.Field
public import VerifiedGarbage.Proof.Mont.AArch64.P384Field.Product
public import VerifiedGarbage.Proof.Mont.AArch64.P384Field.Reduce
public import VerifiedGarbage.Proof.Fe58.AArch64.Model
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
import VerifiedGarbage.Proof.Mont.AArch64.Csub
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore

/-!
# P-384's field on AArch64, not in Montgomery's form, and steps of its operations
-/

-- separate module: the field code's proofs, which a change to the multiplication's does not rebuild

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64

open VG VG.AArch64 VG.Impl.P384.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Mont.AArch64.P384Field
open VG.Impl.Mont.AArch64.P384Field (adds subs shl rows square bs tl th)
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-! ## Reduction -/

/-- The registers that the field's code changes. -/
abbrev fR : List Reg := [.x1, .x2, .x3, .x4, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x21, .x22, .x23, .x24, .x25]

theorem kt {W : List Reg} {s t u : State} (h : Keeps fR s t) (k : Keeps W t u) (hW : ∀ r ∈ W, r ∈ fR := by decide) : Keeps fR s u :=
  h.trans (k.mono hW)

theorem th_lt (s : State) : regsVal s th < 2 ^ 384 := regsVal_lt s th
theorem tl_lt (s : State) : regsVal s tl < 2 ^ 384 := regsVal_lt s tl

theorem rlt (k : Nat) (s : State) (rs : List Reg) (h : 64 * rs.length = k := by decide) : regsVal s rs < 2 ^ k := h ▸ regsVal_lt s rs

/-- A sum of numbers in registers. -/
theorem adn (k : Nat) (ds ns ms : List Reg) {s : State} (h : ds ≠ [] ∧ ns.length = ds.length ∧ ms.length = ds.length ∧ ChainOk ds ns ms ∧ 64 * ds.length = k := by decide) :
    WP isa (.block (adds true ds ns ms)) s fun t => regsVal t ds + 2 ^ k * t.c.toNat = regsVal s ns + regsVal s ms ∧ Keeps ds s t := by
  obtain ⟨h1, h2, h3, h4, rfl⟩ := h
  exact adds_ok true ds ns ms (.inr h1) h2 h3 h4

/-- A difference. -/
theorem sbn (k : Nat) (ds ns ms : List Reg) {s : State} (h : ds ≠ [] ∧ ns.length = ds.length ∧ ms.length = ds.length ∧ ChainOk ds ns ms ∧ 64 * ds.length = k := by decide) :
    WP isa (.block (subs true ds ns ms)) s fun t => regsVal t ds + regsVal s ms = regsVal s ns + 2 ^ k * (!t.c).toNat ∧ Keeps ds s t := by
  obtain ⟨h1, h2, h3, h4, rfl⟩ := h
  exact subs_ok true ds ns ms (.inr h1) h2 h3 h4

theorem adcz_ok {s : State} (z : s.gpr .x7 = 0) {d u : Reg} (hu : (s.gpr u).toNat ≤ 1) :
    WP isa (.block [.adc .x d u .x7]) s fun t => (t.gpr d).toNat = (s.gpr u).toNat + s.c.toNat ∧ Keeps [d] s t := by
  refine WP.mono (adc_ok s d u .x7) fun t ⟨e, k, _⟩ => ⟨?_, k⟩
  have hc := Bool.toNat_le s.c
  rw [z] at e
  simp only [show (0 : BitVec 64).toNat = 0 from rfl] at e
  omega_using [e, hc, hu]

/-- The registers of the two uses of `timesC` in `fold`, the first of them with the word `u` above the product. -/
inductive Tc where
  | hi7 | hi20 | lo

namespace Tc
def l₀ : Tc → Reg | lo => .x17 | _ => .x11
def l₁ : Tc → Reg | lo => .x22 | _ => .x12
def l₂ : Tc → Reg | lo => .x23 | _ => .x13
def l₃ : Tc → Reg | lo => .x11 | _ => .x14
def l₄ : Tc → Reg | lo => .x12 | _ => .x15
def l₅ : Tc → Reg | lo => .x13 | _ => .x21
def x₀ : Tc → Reg | lo => .x14 | _ => .x4
def x₁ : Tc → Reg | lo => .x15 | _ => .x5
def x₂ : Tc → Reg | lo => .x21 | _ => .x6
def x₃ : Tc → Reg | hi7 => .x7 | hi20 => .x20 | lo => .x4
def e : Tc → Reg | lo => .x4 | _ => .x10
abbrev ls (i : Tc) : List Reg := [i.l₀, i.l₁, i.l₂, i.l₃, i.l₄, i.l₅]
abbrev xs (i : Tc) : List Reg := [i.x₀, i.x₁, i.x₂, i.x₃]
end Tc

theorem timesC_arith {X₀ X₁ X₂ X₃ E e a₈ L l₀ l₅ c₁ x₉ m₀ F f₈ b₂ F' c₃ g₈ R c₄ L₀ : Nat}
    (h1 : E + 2 ^ 192 * a₈ = 2 ^ 32 * (X₀ + 2 ^ 64 * (X₁ + 2 ^ 64 * (X₂ + 2 ^ 64 * X₃))))
    (h2 : l₀ + 2 ^ 64 * L + 2 ^ 320 * c₁ = L₀ + (X₀ + 2 ^ 64 * (X₁ + 2 ^ 64 * (X₂ + 2 ^ 64 * (X₁ + 2 ^ 64 * X₂))))) (h3 : x₉ = X₃ + c₁)
    (h4 : m₀ + 2 ^ 64 * F + (E + 2 ^ 192 * a₈) = l₀ + 2 ^ 64 * E + 2 ^ 256 * b₂) (h5 : f₈ = (2 ^ 64 + a₈ - 0 - b₂) % 2 ^ 64)
    (h6 : F' + 2 ^ 192 * c₃ = F + 2 ^ 64 * (X₀ + 2 ^ 64 * e)) (h7 : g₈ = (f₈ + 0 + c₃) % 2 ^ 64)
    (h8 : R + 2 ^ 320 * c₄ = L + 2 ^ 256 * l₅ + (F' + 2 ^ 192 * (g₈ + 2 ^ 64 * x₉)))
    (x0 : X₀ < 2 ^ 64) (x1 : X₁ < 2 ^ 64) (x2 : X₂ < 2 ^ 64) (x3 : X₃ < 2 ^ 16) (hE : E < 2 ^ 192) (hF : F < 2 ^ 192) (hc : c₃ ≤ 1) (hb : b₂ ≤ 1) (hl : l₀ < 2 ^ 64) (hm : m₀ < 2 ^ 64) :
    m₀ + 2 ^ 64 * R + 2 ^ 384 * c₄ + 2 ^ 32 * (X₀ + 2 ^ 64 * (X₁ + 2 ^ 64 * (X₂ + 2 ^ 64 * X₃))) + 2 ^ 192 * X₃ =
      L₀ + 2 ^ 320 * l₅ + (1 + 2 ^ 96 + 2 ^ 128) * (X₀ + 2 ^ 64 * (X₁ + 2 ^ 64 * (X₂ + 2 ^ 64 * X₃))) + 2 ^ 192 * e := by
  have a : a₈ < 2 ^ 48 := by omega
  obtain h5' : f₈ + b₂ = a₈ := by omega
  obtain h7' : g₈ = f₈ + c₃ := by omega
  clear h5 h7
  omega

theorem rv4 (s : State) (a b c d : Reg) : regsVal s [a, b, c, d] = (s.gpr a).toNat + 2 ^ 64 * ((s.gpr b).toNat + 2 ^ 64 * ((s.gpr c).toNat + 2 ^ 64 * (s.gpr d).toNat)) := rfl

theorem timesC_ok (i : Tc) {s : State} (z : s.gpr .x7 = 0) (h3 : (s.gpr i.x₃).toNat < 2 ^ 16) :
    WP isa (.block (timesC i.ls i.x₀ i.x₁ i.x₂ i.x₃ i.e)) s fun t =>
      regsVal t i.ls + 2 ^ 384 * t.c.toNat + 2 ^ 32 * regsVal s i.xs + 2 ^ 192 * (s.gpr i.x₃).toNat =
        regsVal s i.ls + (1 + 2 ^ 96 + 2 ^ 128) * regsVal s i.xs + 2 ^ 192 * (s.gpr i.e).toNat ∧ Keeps (([.x1, .x2, .x3, .x8, .x9] : List Reg) ++ i.ls) s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  have x0 := (s.gpr i.x₀).isLt
  have x1 := (s.gpr i.x₁).isLt
  have x2 := (s.gpr i.x₂).isLt
  simp only [timesC, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (shl_ok (k := 32) (d := .x1) (ds := [.x2, .x3, .x8]) (r := i.x₀) (ss := [i.x₁, i.x₂, i.x₃]) (s := s) (by decide) (by decide)
    (by cases i <;> decide) (.inl rfl) ?_) fun s1 ⟨e1, k1⟩ => ?_
  · rw [rv4]
    show _ < 2 ^ 256
    omega_using [x0, x1, x2, h3]
  rw [WP.block_append_iff]
  refine WP.mono (adn 320 [i.l₀, i.l₁, i.l₂, i.l₃, i.l₄] [i.l₀, i.l₁, i.l₂, i.l₃, i.l₄] [i.x₀, i.x₁, i.x₂, i.x₁, i.x₂] (by cases i <;> decide)) fun s2 ⟨e2, k2⟩ => ?_
  have z2 : s2.gpr .x7 = 0 := by rw [k2.gpr _ (by cases i <;> decide), k1.gpr _ (by decide), z]
  rw [WP.block_append_iff]
  refine WP.mono (adc_ok s2 .x9 i.x₃ .x7) fun s3 ⟨e3, k3, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sbn 256 [i.l₀, .x1, .x2, .x3] [i.l₀, .x1, .x2, .x3] [.x1, .x2, .x3, .x8] (by cases i <;> decide)) fun s4 ⟨e4, k4⟩ => ?_
  have z4 : s4.gpr .x7 = 0 := by rw [k4.gpr _ (by cases i <;> decide), k3.gpr _ (by decide), z2]
  rw [WP.block_append_iff]
  refine WP.mono (sbc_ok s4 .x8 .x8 .x7) fun s5 ⟨e5, k5, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (adn 128 [.x2, .x3] [.x2, .x3] [i.x₀, i.e] (by cases i <;> decide)) fun s6 ⟨e6, k6⟩ => ?_
  have z6 : s6.gpr .x7 = 0 := by rw [k6.gpr _ (by decide), k5.gpr _ (by decide), z4]
  rw [WP.block_append_iff]
  refine WP.mono (adc_ok s6 .x8 .x8 .x7) fun s7 ⟨e7, k7, _⟩ => ?_
  refine WP.mono (adn 320 [i.l₁, i.l₂, i.l₃, i.l₄, i.l₅] [i.l₁, i.l₂, i.l₃, i.l₄, i.l₅] [.x1, .x2, .x3, .x8, .x9] (by cases i <;> decide)) fun t ⟨e8, k8⟩ => ?_
  have K : Keeps ([.x1, .x2, .x3, .x8, .x9] ++ i.ls) s t :=
    (((((((k1.mono (by cases i <;> decide)).trans (k2.mono (by cases i <;> decide))).trans (k3.mono (by cases i <;> decide))).trans (k4.mono (by cases i <;> decide))).trans
      (k5.mono (by cases i <;> decide))).trans (k6.mono (by cases i <;> decide))).trans (k7.mono (by cases i <;> decide))).trans (k8.mono (by cases i <;> decide))
  refine ⟨?_, K⟩
  -- The inputs in the later states.
  have x3' : s2.gpr i.x₃ = s.gpr i.x₃ := by rw [k2.gpr _ (by cases i <;> decide), k1.gpr _ (by cases i <;> decide)]
  have x0' : s5.gpr i.x₀ = s.gpr i.x₀ := by
    rw [k5.gpr _ (by cases i <;> decide), k4.gpr _ (by cases i <;> decide), k3.gpr _ (by cases i <;> decide), k2.gpr _ (by cases i <;> decide), k1.gpr _ (by cases i <;> decide)]
  have e' : s5.gpr i.e = s.gpr i.e := by
    rw [k5.gpr _ (by cases i <;> decide), k4.gpr _ (by cases i <;> decide), k3.gpr _ (by cases i <;> decide), k2.gpr _ (by cases i <;> decide), k1.gpr _ (by cases i <;> decide)]
  have l5' : s7.gpr i.l₅ = s.gpr i.l₅ := by
    rw [k7.gpr _ (by cases i <;> decide), k6.gpr _ (by cases i <;> decide), k5.gpr _ (by cases i <;> decide), k4.gpr _ (by cases i <;> decide), k3.gpr _ (by cases i <;> decide),
      k2.gpr _ (by cases i <;> decide), k1.gpr _ (by cases i <;> decide)]
  have L4 : regsVal s7 [i.l₁, i.l₂, i.l₃, i.l₄] = regsVal s2 [i.l₁, i.l₂, i.l₃, i.l₄] := by
    rw [regsVal_keep k7 (by cases i <;> decide), regsVal_keep k6 (by cases i <;> decide), regsVal_keep k5 (by cases i <;> decide), regsVal_keep k4 (by cases i <;> decide),
      regsVal_keep k3 (by cases i <;> decide)]
  have x9' : s7.gpr .x9 = s3.gpr .x9 := by rw [k7.gpr _ (by decide), k6.gpr _ (by decide), k5.gpr _ (by decide), k4.gpr _ (by cases i <;> decide)]
  have l0' : t.gpr i.l₀ = s4.gpr i.l₀ := by
    rw [k8.gpr _ (by cases i <;> decide), k7.gpr _ (by cases i <;> decide), k6.gpr _ (by cases i <;> decide), k5.gpr _ (by cases i <;> decide)]
  have l0'' : s3.gpr i.l₀ = s2.gpr i.l₀ := k3.gpr _ (by cases i <;> decide)
  have E3 : regsVal s3 [.x1, .x2, .x3, .x8] = regsVal s1 [.x1, .x2, .x3, .x8] := by rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by cases i <;> decide)]
  have s123 (s : State) (r : Reg) : regsVal s [r, .x1, .x2, .x3] = (s.gpr r).toNat + 2 ^ 64 * regsVal s [.x1, .x2, .x3] := rfl
  have s1238 (s : State) : regsVal s [.x1, .x2, .x3, .x8] = regsVal s [.x1, .x2, .x3] + 2 ^ 192 * (s.gpr .x8).toNat := by simp only [regsVal]; omega_using []
  have E3' : regsVal s3 [.x1, .x2, .x3] = regsVal s1 [.x1, .x2, .x3] := by rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by cases i <;> decide)]
  have E8 : s4.gpr .x8 = s1.gpr .x8 := by rw [k4.gpr _ (by cases i <;> decide), k3.gpr _ (by decide), k2.gpr _ (by cases i <;> decide)]
  rw [s1238, rv4] at e1
  rw [regsVal_keep k1 (by cases i <;> decide), regsVal_keep k1 (by cases i <;> decide)] at e2
  have d2 : regsVal s2 [i.l₀, i.l₁, i.l₂, i.l₃, i.l₄] = (s2.gpr i.l₀).toNat + 2 ^ 64 * regsVal s2 [i.l₁, i.l₂, i.l₃, i.l₄] := rfl
  have d2' : regsVal s [i.x₀, i.x₁, i.x₂, i.x₁, i.x₂] = (s.gpr i.x₀).toNat + 2 ^ 64 * ((s.gpr i.x₁).toNat + 2 ^ 64 * ((s.gpr i.x₂).toNat + 2 ^ 64 * ((s.gpr i.x₁).toNat + 2 ^ 64 * (s.gpr i.x₂).toNat))) := rfl
  rw [d2, d2'] at e2
  rw [z2, z0, x3', Nat.add_zero] at e3
  have hc2 := Bool.toNat_le s2.c
  rw [Nat.mod_eq_of_lt (by omega_using [hc2, h3])] at e3
  rw [E3, s1238 s1, s123, s123, E3', l0''] at e4
  rw [z4, z0, E8] at e5
  have d6 : regsVal s6 [.x1, .x2, .x3] = (s4.gpr .x1).toNat + 2 ^ 64 * regsVal s6 [.x2, .x3] := by
    rw [← k5.gpr .x1 (by decide), ← k6.gpr .x1 (by decide)]; rfl
  have d4 : regsVal s4 [.x1, .x2, .x3] = (s4.gpr .x1).toNat + 2 ^ 64 * regsVal s5 [.x2, .x3] := by rw [regsVal_keep k5 (by decide)]; rfl
  have d6' : regsVal s5 [i.x₀, i.e] = (s.gpr i.x₀).toNat + 2 ^ 64 * (s.gpr i.e).toNat := by rw [← x0', ← e']; rfl
  rw [d6'] at e6
  have e6 : regsVal s6 [.x1, .x2, .x3] + 2 ^ 192 * s6.c.toNat = regsVal s4 [.x1, .x2, .x3] + 2 ^ 64 * ((s.gpr i.x₀).toNat + 2 ^ 64 * (s.gpr i.e).toNat) := by
    rw [d6, d4]; omega_using [e6]
  rw [z6, z0, k6.gpr .x8 (by decide)] at e7
  have d8 : regsVal s7 [i.l₁, i.l₂, i.l₃, i.l₄, i.l₅] = regsVal s2 [i.l₁, i.l₂, i.l₃, i.l₄] + 2 ^ 256 * (s.gpr i.l₅).toNat := by
    rw [← L4, ← l5', show [i.l₁, i.l₂, i.l₃, i.l₄, i.l₅] = [i.l₁, i.l₂, i.l₃, i.l₄] ++ [i.l₅] from rfl, regsVal_append, regsVal_single]; rfl
  have d8' : regsVal s7 [.x1, .x2, .x3, .x8, .x9] = regsVal s6 [.x1, .x2, .x3] + 2 ^ 192 * ((s7.gpr .x8).toNat + 2 ^ 64 * (s3.gpr .x9).toNat) := by
    rw [← x9', ← regsVal_keep k7 (by decide), show ([.x1, .x2, .x3, .x8, .x9] : List Reg) = [.x1, .x2, .x3] ++ [.x8, .x9] from rfl, regsVal_append]; rfl
  rw [d8, d8'] at e8
  have r1 : regsVal t i.ls = (s4.gpr i.l₀).toNat + 2 ^ 64 * regsVal t [i.l₁, i.l₂, i.l₃, i.l₄, i.l₅] := by rw [← l0']; rfl
  have r2 : regsVal s i.ls = regsVal s [i.l₀, i.l₁, i.l₂, i.l₃, i.l₄] + 2 ^ 320 * (s.gpr i.l₅).toNat := by
    rw [show i.ls = [i.l₀, i.l₁, i.l₂, i.l₃, i.l₄] ++ [i.l₅] from rfl, regsVal_append, regsVal_single]; rfl
  rw [r1, r2, rv4]
  exact timesC_arith e1 e2 e3 e4 e5 e6 e7 e8 x0 x1 x2 h3 (rlt 192 s1 _) (rlt 192 s4 _) (Bool.toNat_le _) (Bool.toNat_le _) (s2.gpr i.l₀).isLt (s4.gpr i.l₀).isLt

/-- `2^384` modulo `p`. -/
abbrev cP : Nat := 2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1

theorem fold_arith {l A u k X₀ X₁ X₂ W H₀ H₁ H₂ c R c₂ B : Nat} (hB : B = W + 2 ^ 192 * (H₀ + 2 ^ 64 * (H₁ + 2 ^ 64 * H₂)))
    (h1 : B + 2 ^ 384 * c + 2 ^ 32 * (X₀ + 2 ^ 64 * (X₁ + 2 ^ 64 * (X₂ + 2 ^ 64 * u))) + 2 ^ 192 * u =
      A + (1 + 2 ^ 96 + 2 ^ 128) * (X₀ + 2 ^ 64 * (X₁ + 2 ^ 64 * (X₂ + 2 ^ 64 * u))) + 2 ^ 192 * (1 + u + k))
    (h2 : R + 2 ^ 384 * c₂ + 2 ^ 32 * (H₀ + 2 ^ 64 * (H₁ + 2 ^ 64 * (H₂ + 2 ^ 64 * c))) + 2 ^ 192 * c =
      l + 2 ^ 192 * W + (1 + 2 ^ 96 + 2 ^ 128) * (H₀ + 2 ^ 64 * (H₁ + 2 ^ 64 * (H₂ + 2 ^ 64 * c))) + 2 ^ 192 * c)
    (hl : l < 2 ^ 192) (hW : W < 2 ^ 192) (x0 : H₀ < 2 ^ 64) (x1 : H₁ < 2 ^ 64) (x2 : H₂ < 2 ^ 64) (hc : c ≤ 1) :
    ∃ v K, l + 2 ^ 192 * A + 2 ^ 576 * (X₀ + 2 ^ 64 * (X₁ + 2 ^ 64 * X₂)) + 2 ^ 768 * u + 2 ^ 384 * k = v + p * K ∧ v + cP = R + 2 ^ 384 * c₂ ∧ v < 2 * p := by
  obtain ⟨H, eH⟩ : ∃ H, H = H₀ + 2 ^ 64 * (H₁ + 2 ^ 64 * (H₂ + 2 ^ 64 * c)) := ⟨_, rfl⟩
  obtain ⟨X, eX⟩ : ∃ X, X = X₀ + 2 ^ 64 * (X₁ + 2 ^ 64 * (X₂ + 2 ^ 64 * u)) := ⟨_, rfl⟩
  rw [← eX] at h1
  rw [← eH] at h2
  have g1 : W + 2 ^ 192 * H + 2 ^ 32 * X = A + (1 + 2 ^ 96 + 2 ^ 128) * X + 2 ^ 192 * (1 + k) := by omega_using [h1, hB, eH]
  have g2 : l + 2 ^ 192 * A + 2 ^ 576 * (X₀ + 2 ^ 64 * (X₁ + 2 ^ 64 * X₂)) + 2 ^ 768 * u = l + 2 ^ 192 * A + 2 ^ 576 * X := by omega_using [eX]
  have g3 : 1 ≤ H := by omega_using [g1, hW]
  have g4 : H < 2 ^ 193 := by omega_using [eH, x0, x1, x2, hc]
  have ec : cP = 2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1 := rfl
  rw [g2]
  refine ⟨R + 2 ^ 384 * c₂ - cP, H + 2 ^ 192 * X - 1, ?_, ?_, ?_⟩
  · show _ = _ + (2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) * _
    omega_using [g1, h2, g3, ec]
  · omega_using [h2, g3, ec]
  · show _ < 2 * (2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1)
    omega_using [h2, g4, hl, hW, ec]

/-- The number in the twelve words, with `u` above it and `k` more in `x10`, reduced to less than `2 p`, and `cP` more. -/
theorem fold_ok {s : State} (z : s.gpr .x7 = 0) {u : Reg} (hu : u = .x7 ∨ u = .x20) (hl : (s.gpr u).toNat ≤ 2) {k : Nat} (hk : (s.gpr .x10).toNat = 1 + (s.gpr u).toNat + k) :
    WP isa (.block (fold u)) s fun t => (∃ v K, regsVal s (tl ++ th) + 2 ^ 768 * (s.gpr u).toNat + 2 ^ 384 * k = v + p * K ∧ v + cP = regsVal t tl + 2 ^ 384 * t.c.toNat ∧ v < 2 * p) ∧
      t.gpr .x7 = 0 ∧ Keeps fR s t := by
  obtain ⟨i, h3, hi⟩ : ∃ i : Tc, i.x₃ = u ∧ fold u = timesC i.ls i.x₀ i.x₁ i.x₂ i.x₃ i.e ++ (([.adc .x .x4 .x7 .x7] : List Instr) ++ timesC Tc.lo.ls .x14 .x15 .x21 .x4 .x4) ∧
      i.ls = [.x11, .x12, .x13, .x14, .x15, .x21] ∧ i.xs = [.x4, .x5, .x6, u] ∧ i.e = .x10 := by
    rcases hu with rfl | rfl
    · exact ⟨.hi7, rfl, by simp only [fold, List.append_assoc]; rfl, rfl, rfl, rfl⟩
    · exact ⟨.hi20, rfl, by simp only [fold, List.append_assoc]; rfl, rfl, rfl, rfl⟩
  obtain ⟨hi, a1, a2, a3⟩ := hi
  rw [hi, WP.block_append_iff]
  refine WP.mono (timesC_ok i z (by rw [h3]; omega_using [hl])) fun s1 ⟨e1, k1⟩ => ?_
  rw [a1] at k1
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  have z1 := (K1.gpr .x7 (by decide)).trans z
  rw [WP.block_append_iff]
  refine WP.mono (adc_ok s1 .x4 .x7 .x7) fun s2 ⟨e2, k2, _⟩ => ?_
  have K2 := kt K1 k2
  have hc := Bool.toNat_le s1.c
  rw [z1, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add, Nat.mod_eq_of_lt (by omega_using [hc])] at e2
  refine WP.mono (timesC_ok .lo ((K2.gpr .x7 (by decide)).trans z) (by show (s2.gpr .x4).toNat < _; rw [e2]; omega_using [hc])) fun t ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  refine ⟨?_, (K3.gpr .x7 (by decide)).trans z, K3⟩
  rw [a1, a2, a3, h3, hk, rv4] at e1
  change regsVal t tl + _ + 2 ^ 32 * regsVal s2 [.x14, .x15, .x21, .x4] + 2 ^ 192 * (s2.gpr .x4).toNat = regsVal s2 tl + _ * regsVal s2 [.x14, .x15, .x21, .x4] + 2 ^ 192 * (s2.gpr .x4).toNat at e3
  have b1 : regsVal s2 tl = regsVal s [.x17, .x22, .x23] + 2 ^ 192 * regsVal s1 [.x11, .x12, .x13] := by
    rw [← regsVal_keep k1 (by decide), ← regsVal_keep k2 (by decide), ← regsVal_keep k2 (by decide), show tl = [.x17, .x22, .x23] ++ [.x11, .x12, .x13] from rfl, regsVal_append]; rfl
  rw [b1, rv4, e2, k2.gpr .x14 (by decide), k2.gpr .x15 (by decide), k2.gpr .x21 (by decide)] at e3
  have b2 : regsVal s (tl ++ th) = regsVal s [.x17, .x22, .x23] + 2 ^ 192 * regsVal s [.x11, .x12, .x13, .x14, .x15, .x21] +
      2 ^ 576 * ((s.gpr .x4).toNat + 2 ^ 64 * ((s.gpr .x5).toNat + 2 ^ 64 * (s.gpr .x6).toNat)) := by
    rw [show tl ++ th = [.x17, .x22, .x23] ++ ([.x11, .x12, .x13, .x14, .x15, .x21] ++ [.x4, .x5, .x6]) from rfl, regsVal_append, regsVal_append, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]; rfl
  have b3 : regsVal s1 [.x11, .x12, .x13, .x14, .x15, .x21] = regsVal s1 [.x11, .x12, .x13] + 2 ^ 192 * ((s1.gpr .x14).toNat + 2 ^ 64 * ((s1.gpr .x15).toNat + 2 ^ 64 * (s1.gpr .x21).toNat)) := by
    rw [show ([.x11, .x12, .x13, .x14, .x15, .x21] : List Reg) = [.x11, .x12, .x13] ++ [.x14, .x15, .x21] from rfl, regsVal_append]; rfl
  rw [b2]
  exact fold_arith b3 e1 e3 (rlt 192 s _) (rlt 192 s1 _) (s1.gpr .x14).isLt (s1.gpr .x15).isLt (s1.gpr .x21).isLt hc

theorem fold1_arith {T f e w₀ w₁ b L V d : Nat} (ht : T < 2 ^ 16) (hf : f = T * 2 ^ 32 % 2 ^ 64) (he : e = (2 ^ 64 + f - T) % 2 ^ 64)
    (h0 : w₀ + e = 2 ^ 64 * b) (hw : w₀ < 2 ^ 64) (h1 : w₁ = (2 ^ 64 + f - b) % 2 ^ 64) (hs : V + 2 ^ 384 * d = L + (w₀ + 2 ^ 64 * (w₁ + 2 ^ 64 * T))) :
    V + 2 ^ 384 * d + 2 ^ 32 * T = L + (1 + 2 ^ 96 + 2 ^ 128) * T := by
  obtain rfl : f = T * 2 ^ 32 := by omega
  obtain h2 : e + T = T * 2 ^ 32 := by omega
  obtain h3 : w₁ + b = T * 2 ^ 32 := by omega
  clear hf he h1
  omega

/-- A small top word folded, up to a carry. -/
theorem foldC_ok {s : State} (z : s.gpr .x7 = 0) (hT : (s.gpr .x6).toNat < 2 ^ 16) :
    WP isa (.block foldC) s fun t =>
      regsVal t tl + 2 ^ 384 * t.c.toNat + 2 ^ 32 * (s.gpr .x6).toNat = regsVal s tl + (1 + 2 ^ 96 + 2 ^ 128) * (s.gpr .x6).toNat ∧ Keeps fR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [foldC, List.cons_append, List.nil_append]
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (lslk_ok s .x1 .x6 (by decide)) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (subz_ok s1 .x2 .x1 .x6) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  rw [show ∀ is : List Instr, Instr.subs .x .x8 .x7 .x2 :: is = subs true [.x8] [.x7] [.x2] ++ is from fun _ => rfl, WP.block_append_iff]
  refine WP.mono (sbn 64 [.x8] [.x7] [.x2]) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (sbc_ok s3 .x9 .x1 .x7) fun s4 ⟨e4, k4, _⟩ => ?_
  have K4 := kt K3 k4
  refine WP.mono (adn 384 tl tl [.x8, .x9, .x6, .x7, .x7, .x7]) fun s5 ⟨e5, k5⟩ => ?_
  refine ⟨?_, kt K4 k5⟩
  have z2 := (K2.gpr .x7 (by decide)).trans z
  have z3 := (K3.gpr .x7 (by decide)).trans z
  have z4 := (K4.gpr .x7 (by decide)).trans z
  rw [k1.gpr .x6 (by decide)] at e2
  rw [regsVal_single, regsVal_single, regsVal_single, z2, z0, Nat.zero_add] at e3
  rw [z3, z0, Nat.sub_zero, k3.gpr .x1 (by decide), k2.gpr .x1 (by decide)] at e4
  have a5 : regsVal s4 tl = regsVal s tl := by
    rw [regsVal_keep k4 (by decide), regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
  have a6 : regsVal s4 [.x8, .x9, .x6, .x7, .x7, .x7] = (s3.gpr .x8).toNat + 2 ^ 64 * ((s4.gpr .x9).toNat + 2 ^ 64 * (s.gpr .x6).toNat) := by
    rw [← k1.gpr .x6 (by decide), ← k2.gpr .x6 (by decide), ← k3.gpr .x6 (by decide), ← k4.gpr .x6 (by decide), ← k4.gpr .x8 (by decide)]
    simp only [regsVal, z4, z0, Nat.mul_zero, Nat.add_zero]
  rw [a5, a6] at e5
  exact fold1_arith hT e1 e2 e3 (s3.gpr .x8).isLt e4 e5

/-! ## The prime -/

/-- `p` where `x24` is `-1`, and zero where it is zero. -/
theorem prime_ok {s : State} {b : Bool} (h : s.gpr .x24 = if b then -1 else 0) :
    WP isa (.block prime) s fun t => regsVal t ps = (if b then p else 0) ∧ Keeps [.x14, .x15, .x21] s t := by
  apply WP.of_runBlock
  simp only [prime, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Size.bits, Nat.reduceLT, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [regsVal, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, BitVec.setWidth_eq, h]
    cases b <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

theorem m1_ok (s : State) : WP isa (.block [.movn .x .x24 0 0]) s fun t => t.gpr .x24 = -1 ∧ Keeps [.x24] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩⟩
  rw [RegUpd.gpr_write_self]; decide

theorem csel_ok (s : State) (d n m : Reg) : WP isa (.block [.csel .x d n m]) s fun t =>
    t.gpr d = (if s.c then s.gpr n else s.gpr m) ∧ Keeps [d] s t ∧ t.c = s.c := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [RegUpd.gpr_write_self]; simp only [BitVec.setWidth_eq]

theorem sel_ok : ∀ (ts ds : List Reg) {s : State}, ds.length = ts.length → ChainOk ts ds ts →
    WP isa (.block (List.zipWith (fun t d => Instr.csel .x t d t) ts ds)) s fun t =>
      regsVal t ts = (if s.c then regsVal s ds else regsVal s ts) ∧ Keeps ts s t
  | [], [], s, _, _ => WP.block_nil ⟨by simp [regsVal], Keeps.refl s⟩
  | [], _ :: _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, h, _ => absurd h (by simp)
  | r :: ts, d :: ds, s, hl, h => by
    obtain ⟨o1, o2, o3, o4⟩ := h
    rw [List.zipWith_cons_cons, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (csel_ok s r d r) fun u ⟨e1, k1, c1⟩ => ?_
    refine WP.mono (sel_ok ts ds (by simpa using hl) o4) fun t ⟨e2, k2⟩ => ⟨?_, (k1.mono (by simp)).trans (k2.mono fun q h => List.mem_cons_of_mem _ h)⟩
    rw [regsVal, regsVal, regsVal, e2, c1, k2.gpr r o1, e1, regsVal_keep k1 (by intro q hq h; exact o2 (List.mem_singleton.mp h ▸ hq)),
      regsVal_keep k1 (by intro q hq h; exact o1 (List.mem_singleton.mp h ▸ hq))]
    cases s.c <;> rfl

/-! ## The last reduction -/

theorem finMask_ok {s : State} (z : s.gpr .x7 = 0) :
    WP isa (.block [.sbc .x .x24 .x7 .x7, .lsr .x .x14 .x24 32, .sub .x .x15 .x7 .x14, .lsr .x .x21 .x24 63]) s fun t =>
      regsVal t [.x15, .x14, .x21, .x7, .x7, .x7] = (if s.c then 0 else cP) ∧ Keeps [.x24, .x14, .x15, .x21] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Size.bits, Nat.reduceLT, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [regsVal, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, BitVec.setWidth_eq, z]
    cases s.c <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

theorem fin_arith {v L R C P : Nat} {b c : Bool} (hC : C = 2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1) (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) (hv : v + C = L + 2 ^ 384 * c.toNat) (h2 : v < 2 * P)
    (h : R + (if c then 0 else C) = L + 2 ^ 384 * b.toNat) (hL : L < 2 ^ 384) (hR : R < 2 ^ 384) : R < P ∧ v = R + P * c.toNat := by
  cases c
  · simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at *
    have := Bool.toNat_le b
    omega
  · simp only [Bool.toNat_true, ite_true] at *
    have := Bool.toNat_le b
    omega

theorem fin_ok {s : State} (z : s.gpr .x7 = 0) {v : Nat} (hv : v + cP = regsVal s tl + 2 ^ 384 * s.c.toNat) (h2 : v < 2 * p) :
    WP isa (.block fin) s fun t => regsVal t tl < p ∧ (∃ J, v = regsVal t tl + p * J) ∧ Keeps fR s t := by
  rw [fin, WP.block_append_iff]
  refine WP.mono (finMask_ok z) fun s1 ⟨e1, k1⟩ => ?_
  refine WP.mono (sbn 384 tl tl [.x15, .x14, .x21, .x7, .x7, .x7]) fun t ⟨e2, k2⟩ => ?_
  rw [e1, regsVal_keep k1 (by decide)] at e2
  obtain ⟨h3, h4⟩ := fin_arith rfl rfl hv h2 e2 (tl_lt s) (tl_lt t)
  exact ⟨h3, ⟨_, h4⟩, kt (k1.mono (by decide)) k2⟩

theorem carryMask_ok {s : State} (z : s.gpr .x7 = 0) :
    WP isa (.block [.adc .x .x24 .x7 .x7, .sub .x .x24 .x7 .x24]) s fun t => t.gpr .x24 = (if s.c then -1 else 0) ∧ Keeps [.x24] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, BitVec.setWidth_eq, z]
    cases s.c <;> decide
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

theorem finN_arith {v L R C P : Nat} {b c : Bool} (hC : C = 2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1) (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) (hv : v + C = L + 2 ^ 384 * c.toNat) (h2 : v < 2 * P)
    (h : R + L = (if c then P else 0) + 2 ^ 384 * b.toNat) (hL : L < 2 ^ 384) (hR : R < 2 ^ 384) : R ≤ P ∧ R + v = P * (1 + c.toNat) := by
  cases c
  · simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at *
    have := Bool.toNat_le b
    omega
  · simp only [Bool.toNat_true, ite_true] at *
    have := Bool.toNat_le b
    omega

theorem finN_ok {s : State} (z : s.gpr .x7 = 0) {v : Nat} (hv : v + cP = regsVal s tl + 2 ^ 384 * s.c.toNat) (h2 : v < 2 * p) :
    WP isa (.block finN) s fun t => regsVal t tl ≤ p ∧ (∃ J, regsVal t tl + v = p * J) ∧ Keeps fR s t := by
  rw [finN, List.append_assoc, WP.block_append_iff]
  refine WP.mono (carryMask_ok z) fun s1 ⟨e1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok e1) fun s2 ⟨e2, k2⟩ => ?_
  refine WP.mono (sbn 384 tl ps tl) fun t ⟨e3, k3⟩ => ?_
  rw [e2, regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)] at e3
  obtain ⟨h3, h4⟩ := finN_arith rfl rfl hv h2 e3 (tl_lt s) (tl_lt t)
  exact ⟨h3, ⟨_, h4⟩, kt (kt (k1.mono (by decide)) k2) k3⟩

/-- The number in `tl` and `x6`. -/
abbrev val7 (s : State) : Nat := regsVal s tl + 2 ^ 384 * (s.gpr .x6).toNat

theorem csub_arith {D L T x P : Nat} {b c : Bool} (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) (h1 : D + P = L + 2 ^ 384 * b.toNat) (h2 : x + 0 + b.toNat = T + 2 ^ 64 * (!c).toNat)
    (hV : L + 2 ^ 384 * T ≤ 2 * P) (hL : L < 2 ^ 384) (hD : D < 2 ^ 384) (hx : x < 2 ^ 64) :
    (if c then D else L) = if P ≤ L + 2 ^ 384 * T then L + 2 ^ 384 * T - P else L + 2 ^ 384 * T := by
  have hb := Bool.toNat_le b
  cases c
  · simp only [Bool.not_false, Bool.toNat_true] at h2
    rw [ite_eq_right (by decide), ite_eq_right (by omega)]; omega
  · simp only [Bool.not_true, Bool.toNat_false] at h2
    rw [ite_eq_left rfl, ite_eq_left (by omega)]; omega

theorem csub_ok {s : State} (z : s.gpr .x7 = 0) (hV : val7 s ≤ 2 * p) :
    WP isa (.block csub) s fun t => regsVal t tl = (if p ≤ val7 s then val7 s - p else val7 s) ∧ Keeps fR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [csub, List.append_assoc, List.cons_append]
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (m1_ok s) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (b := true) e1) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (sbn 384 d6 tl ps) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  rw [show ∀ is : List Instr, Instr.sbcs .x .x6 .x6 .x7 :: is = subs false [.x6] [.x6] [.x7] ++ is from fun _ => rfl, WP.block_append_iff]
  refine WP.mono (subs_ok false [.x6] [.x6] [.x7] (.inl rfl) rfl rfl (by decide)) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  refine WP.mono (sel_ok tl d6 rfl (by decide)) fun t ⟨e5, k5⟩ => ⟨?_, kt K4 k5⟩
  have z3 := (K3.gpr .x7 (by decide)).trans z
  have a2 : regsVal s2 tl = regsVal s tl := by rw [regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
  have a4 : regsVal s4 tl = regsVal s tl := by rw [regsVal_keep k4 (by decide), regsVal_keep k3 (by decide), a2]
  rw [e2, a2] at e3
  rw [regsVal_single, regsVal_single, regsVal_single, z3, z0, k3.gpr .x6 (by decide), k2.gpr .x6 (by decide), k1.gpr .x6 (by decide)] at e4
  rw [a4, regsVal_keep k4 (by decide)] at e5
  rw [e5]
  exact csub_arith rfl e3 e4 hV (tl_lt s) (rlt 384 s3 d6) (s4.gpr .x6).isLt

theorem mask_eq {x : BitVec 64} {b : Bool} (h : x.toNat = if b then 2 ^ 64 - 1 else 0) : x = if b then -1 else 0 := by
  refine BitVec.eq_of_toNat_eq (h.trans ?_)
  cases b <;> decide

/-! ## Halves -/

theorem shr1_ok : ∀ (d : Reg) (ds : List Reg) (x : Reg) {s : State}, (d :: ds).Nodup → x ∉ d :: ds →
    WP isa (.block (List.zipWith (fun d e => Instr.extr .x d e d 1) (d :: ds) (ds ++ [x]))) s fun t =>
      2 * regsVal t (d :: ds) + (s.gpr d).toNat % 2 = regsVal s (d :: ds) + 2 ^ (64 * (ds.length + 1)) * ((s.gpr x).toNat % 2) ∧ Keeps (d :: ds) s t
  | d, [], x, s, _, hx => by
    refine WP.mono (extrk_ok s d x d (k := 63) (by decide)) fun t ⟨e, k⟩ => ⟨?_, k⟩
    have := (s.gpr d).isLt
    rw [regsVal_single, regsVal_single, e]
    show _ = _ + 2 ^ 64 * _
    omega
  | d, d' :: ds, x, s, hd, hx => by
    rw [List.cons_append, List.zipWith_cons_cons, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (extrk_ok s d d' d (k := 63) (by decide)) fun u ⟨e, k⟩ => ?_
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hd
    refine WP.mono (shr1_ok d' ds x h2 fun h => hx (List.mem_cons_of_mem _ h)) fun t ⟨e', k'⟩ => ⟨?_, (k.mono (by simp)).trans (k'.mono fun q h => List.mem_cons_of_mem _ h)⟩
    have hb := (s.gpr d).isLt
    rw [regsVal_keep k (by intro q hq h; exact h1 (List.mem_singleton.mp h ▸ hq)), k.gpr x (by intro h; exact hx (List.mem_singleton.mp h ▸ List.mem_cons_self ..)),
      k.gpr d' (by intro h; exact h1 (List.mem_singleton.mp h ▸ List.mem_cons_self ..))] at e'
    rw [show regsVal t (d :: d' :: ds) = (t.gpr d).toNat + 2 ^ 64 * regsVal t (d' :: ds) from rfl,
      show regsVal s (d :: d' :: ds) = (s.gpr d).toNat + 2 ^ 64 * regsVal s (d' :: ds) from rfl, k'.gpr d h1, e, List.length_cons, pow64_succ (ds.length + 1), Nat.mul_assoc]
    generalize regsVal t (d' :: ds) = V at *
    generalize regsVal s (d' :: ds) = U at *
    generalize 2 ^ (64 * (ds.length + 1)) * ((s.gpr x).toNat % 2) = Y at *
    omega

theorem bit_ok (s : State) : WP isa (.block [.movz .x .x5 1 0, .logic .and .x .x24 .x17 .x5]) s fun t =>
    (t.gpr .x24).toNat = (s.gpr .x17).toNat % 2 ∧ Keeps [.x5, .x24] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left', read_x]
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, BitVec.setWidth_eq, BitVec.toNat_and, Nat.mul_zero, BitVec.shiftLeft_zero]
    exact Nat.and_one_is_mod _
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

theorem lsr1_ok (s : State) (d : Reg) : WP isa (.block [.lsr .x d d 1]) s fun t => (t.gpr d).toNat = (s.gpr d).toNat / 2 ∧ Keeps [d] s t :=
  lsrk_ok s d d (k := 63) (by decide)

theorem odd_mask {x y : Nat} (h : y = (2 ^ 64 + 0 - x % 2) % 2 ^ 64) : y = if decide (x % 2 = 1) then 2 ^ 64 - 1 else 0 := by
  by_cases hx : x % 2 = 1
  · rw [decide_eq_true hx, ite_eq_left rfl]; omega
  · rw [decide_eq_false hx, ite_eq_right (by decide)]; omega

theorem half_arith {D L x l P Q E : Nat} {b : Bool} (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1)
    (h1 : D + 2 ^ 384 * b.toNat = L + if decide (l % 2 = 1) then P else 0) (hl : L % 2 = l % 2) (h2 : x = b.toNat)
    (h3 : 2 * E + Q % 2 = D + 2 ^ 384 * (x % 2)) (hQ : Q % 2 = D % 2) (hL : L ≤ P) : E ≤ P ∧ 2 * E = L + P * (l % 2) := by
  have hb := Bool.toNat_le b
  by_cases hx : l % 2 = 1
  · rw [decide_eq_true hx, ite_eq_left rfl] at h1; rw [hx]; omega
  · rw [decide_eq_false hx, ite_eq_right (by decide)] at h1; rw [show l % 2 = 0 by omega]; omega

theorem low_mod (s : State) (r : Reg) (rs : List Reg) : regsVal s (r :: rs) % 2 = (s.gpr r).toNat % 2 := by rw [regsVal]; omega

theorem halve_ok {s : State} (z : s.gpr .x7 = 0) (hL : regsVal s tl ≤ p) :
    WP isa (.block halve) s fun t => regsVal t tl ≤ p ∧ (∃ J, 2 * regsVal t tl = regsVal s tl + p * J) ∧ Keeps fR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [halve, List.append_assoc]
  rw [show ∀ is : List Instr, ([.movz .x .x5 1 0, .logic .and .x .x24 .x17 .x5, .sub .x .x24 .x7 .x24] : List Instr) ++ is =
    ([.movz .x .x5 1 0, .logic .and .x .x24 .x17 .x5] : List Instr) ++ (([.sub .x .x24 .x7 .x24] : List Instr) ++ is) from fun _ => rfl, WP.block_append_iff]
  refine WP.mono (bit_ok s) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (subz_ok s1 .x24 .x7 .x24) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  have z1 := (K1.gpr .x7 (by decide)).trans z
  rw [z1, z0, e1] at e2
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (b := decide ((s.gpr .x17).toNat % 2 = 1)) (mask_eq (odd_mask e2))) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 tl tl ps) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  have z4 := (K4.gpr .x7 (by decide)).trans z
  rw [WP.block_append_iff]
  refine WP.mono (adcz_ok z4 (by rw [z4]; decide)) fun s5 ⟨e5, k5⟩ => ?_
  have K5 := kt K4 k5
  refine WP.mono (shr1_ok .x17 [.x22, .x23, .x11, .x12, .x13] .x3 (by decide) (by decide)) fun t ⟨e6, k6⟩ => ?_
  have a3 : regsVal s3 tl = regsVal s tl := by rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
  rw [a3, e3] at e4
  rw [z4, z0, Nat.zero_add] at e5
  rw [← low_mod s5 .x17 [.x22, .x23, .x11, .x12, .x13], regsVal_keep k5 (by decide)] at e6
  obtain ⟨h1, h2⟩ := half_arith rfl e4 (low_mod s .x17 _) e5 e6 rfl hL
  exact ⟨h1, ⟨_, h2⟩, kt K5 k6⟩

/-! ## Whole reductions -/

theorem tlh (s : State) : regsVal s (tl ++ th) = regsVal s tl + 2 ^ 384 * regsVal s th := by rw [regsVal_append]; rfl

/-! ## Memory -/

theorem ldp_ok {s : State} {r : Reg} {base : Addr} {size : Nat} (hp : Ptr s r base size) {d : Nat} (hd : d + 16 ≤ size) (ha : d % 8 = 0) (hd' : d ≤ 504) {t t' : Reg} (ht : t ≠ t') :
    WP isa (.block [.ldp t t' r d]) s fun s' => s'.gpr t = word s.mem base d ∧ s'.gpr t' = word s.mem base (d + 8) ∧ Keeps [t, t'] s s' ∧ s'.c = s.c := by
  have h1 := hp.ld d (by omega)
  have h2 := hp.ld (d + 8) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h2
  apply WP.of_runBlock
  simp only [runBlock_cons, VG.Proof.Fe58.AArch64.exec_ldp ht ⟨ha, hd'⟩ (by rw [hp.reg]; exact h1) (by rw [hp.reg]; exact h2), hp.reg, runStep_some, runBlock_nil, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  · rw [RegUpd.gpr_write_of_ne _ _ _ ht, RegUpd.gpr_write_self, BitVec.setWidth_eq]
  · rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, show word s.mem base (d + 8) = s.mem.readW (base + BitVec.ofNat 64 (d + 8)) 64 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [RegUpd.gpr_write_of_ne _ _ _ hq.2, RegUpd.gpr_write_of_ne _ _ _ hq.1]

theorem ld2c_ok {size : Nat} {rn : Reg} : ∀ (ts : List Reg) {s : State} {base : Addr} {a : Nat}, ts.length % 2 = 0 →
    Ptr s rn base size → a + 8 * ts.length ≤ size → a % 8 = 0 → a + 8 * ts.length ≤ 512 → ts.Nodup → rn ∉ ts →
    WP isa (.block (ld2 rn ts a)) s fun s' => regsVal s' ts = wordsVal s.mem base a ts.length ∧ Keeps ts s s' ∧ s'.c = s.c
  | [], s, _, _, _, _, _, _, _, _, _ => WP.block_nil ⟨rfl, Keeps.refl s, rfl⟩
  | [_], _, _, _, h, _, _, _, _, _, _ => absurd h (by simp)
  | t :: t' :: ts, s, base, a, hl, hs, ha, ha8, ha5, hf, hr => by
    simp only [List.length_cons] at ha ha5 hl
    obtain ⟨f1, f2⟩ := List.nodup_cons.mp hf
    obtain ⟨f3, f4⟩ := List.nodup_cons.mp f2
    simp only [List.mem_cons, not_or] at hr f1
    rw [ld2, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (ldp_ok hs (d := a) (by omega) ha8 (by omega) f1.1) fun s₁ ⟨e₁, e₁', k₁, c₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by simp [hr.1, hr.2.1])
    refine WP.mono (ld2c_ok ts (a := a + 16) (by omega) hs₁ (by omega) (by omega) (by omega) f4 hr.2.2) fun s₂ ⟨e₂, k₂, c₂⟩ => ?_
    refine ⟨?_, (k₁.mono (by simp)).trans (k₂.mono fun q h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), c₂.trans c₁⟩
    rw [List.length_cons, List.length_cons, regsVal, regsVal, wordsVal, wordsVal, k₂.gpr t f1.2, k₂.gpr t' f3, e₁, e₁', e₂, k₁.mem]

theorem ld2_ok {size : Nat} {rn : Reg} (ts : List Reg) {s : State} {base : Addr} {a : Nat} (hl : ts.length % 2 = 0)
    (hp : Ptr s rn base size) (ha : a + 8 * ts.length ≤ size) (h8 : a % 8 = 0) (h5 : a + 8 * ts.length ≤ 512) (hn : ts.Nodup) (hr : rn ∉ ts) :
    WP isa (.block (ld2 rn ts a)) s fun s' => regsVal s' ts = wordsVal s.mem base a ts.length ∧ Keeps ts s s' :=
  WP.mono (ld2c_ok ts hl hp ha h8 h5 hn hr) fun _ ⟨e, k, _⟩ => ⟨e, k⟩

/-! ## The functions -/

/-- The registers that the functions change. -/
abbrev oR : List Reg := .x7 :: fR

theorem kz {W : List Reg} {s t u : State} (h : Keeps oR s t) (k : Keeps W t u) (hW : ∀ r ∈ W, r ∈ oR := by decide) : Keeps oR s u :=
  h.trans (k.mono hW)

theorem cg {x y J K : Nat} (h : x + p * J = y + p * K) : x % p = y % p := by
  rw [← Nat.add_mul_mod_self_left x p J, h, Nat.add_mul_mod_self_left]

/-- The number that a pointer is at. -/
abbrev num (s : State) (a : Addr) : Nat := wordsVal s.mem a 0 6

theorem z7_ok (s : State) : WP isa (.block zero7) s fun t => t.gpr .x7 = 0 ∧ Keeps [.x7] s t := by
  apply WP.of_runBlock
  simp only [zero7, runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩⟩
  rw [RegUpd.gpr_write_self]; decide

theorem prodC_ok {s : State} {a b : Addr} (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) :
    WP isa (.block prodC) s fun t => regsVal t (tl ++ th) = num s a * num s b ∧ t.gpr .x7 = 0 ∧ Keeps oR s t := by
  simp only [prodC, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
  have K1 : Keeps oR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok bs rfl (hB.of_keeps k1 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kz K1 k2
  have z2 := (k2.gpr .x7 (by decide)).trans z1
  refine WP.mono (rows_ok (hA.of_keeps K2 (by decide)) (by decide) (by decide) (by decide) z2) fun t ⟨e, k⟩ => ⟨?_, (k.gpr .x7 (by decide)).trans z2, kz K2 k⟩
  rw [e, e2, K2.mem, k1.mem]; rfl

theorem sqrC_ok {s : State} {a : Addr} (hA : Ptr s PA a 48) :
    WP isa (.block sqrC) s fun t => regsVal t (tl ++ th) = num s a * num s a ∧ t.gpr .x7 = 0 ∧ Keeps oR s t := by
  simp only [sqrC, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
  have K1 : Keeps oR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok bs rfl (hA.of_keeps k1 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kz K1 k2
  have z2 := (k2.gpr .x7 (by decide)).trans z1
  refine WP.mono (square_ok z2) fun t ⟨e, k⟩ => ⟨?_, (k.gpr .x7 (by decide)).trans z2, kz K2 k⟩
  rw [e, e2, k1.mem]; rfl

/-- The number at `WIDE`. -/
abbrev wide (s : State) (w : Addr) : Nat := wordsVal s.mem w WIDE 12

/-- What a function leaves in `tl`, from `a`, `b` and the number at `WIDE`. -/
def Op.Rel (a b w r : Nat) : Op → Prop
  | .mul => r < p ∧ r % p = a * b % p
  | .muln => (r + a * b) % p = 0
  | .mulw => r % p = (a * b + w) % p
  | .mul2w => r % p = (2 * (a * b) + w) % p
  | .sqr => r < p ∧ r % p = a * a % p
  | .sqr2 => r % p = (a * a + 2 * b) % p
  | .add => r % p = (a + b) % p
  | .sub => (r + b) % p = a % p
  | .sum2 => r % p = 2 * (a + b) % p
  | .sum4 => r % p = 4 * (a + b) % p
  | .sub2 => (r + 2 * b) % p = 2 * a % p
  | .half => 2 * r % p = a % p
  | .wmul | .wsqr => False

theorem csub_end {s : State} (z : s.gpr .x7 = 0) (hV : val7 s ≤ 2 * p) :
    WP isa (.block csub) s fun t => regsVal t tl ≤ p ∧ (∃ J, val7 s = regsVal t tl + p * J) ∧ Keeps fR s t := by
  refine WP.mono (csub_ok z hV) fun t ⟨e, k⟩ => ?_
  rw [e]
  split
  · exact ⟨by omega, ⟨1, by omega⟩, k⟩
  · exact ⟨by omega, ⟨0, by omega⟩, k⟩

/-- The twelve words, `u` above them and `k` more in `x10`, modulo `p`. -/
theorem redc_ok {s : State} (z : s.gpr .x7 = 0) {u : Reg} (hu : u = .x7 ∨ u = .x20) (hl : (s.gpr u).toNat ≤ 2) {k : Nat} (hk : (s.gpr .x10).toNat = 1 + (s.gpr u).toNat + k) :
    WP isa (.block (fold u ++ fin)) s fun t => regsVal t tl < p ∧ regsVal t tl % p = (regsVal s (tl ++ th) + 2 ^ 768 * (s.gpr u).toNat + 2 ^ 384 * k) % p ∧ Keeps fR s t := by
  rw [WP.block_append_iff]
  refine WP.mono (fold_ok z hu hl hk) fun s1 ⟨⟨v, K, e1, e2, h2⟩, z1, k1⟩ => ?_
  refine WP.mono (fin_ok z1 e2 h2) fun t ⟨h, ⟨J, e3⟩, k2⟩ => ⟨h, ?_, k1.trans k2⟩
  rw [e1, e3]
  exact cg (J := J + K) (K := 0) (by rw [Nat.mul_add]; omega)

theorem one_ok (s : State) : WP isa (.block one10) s fun t => (t.gpr .x10).toNat = 1 ∧ Keeps [.x10] s t ∧ t.c = s.c := by
  apply WP.of_runBlock
  simp only [one10, runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [RegUpd.gpr_write_self]; decide

theorem x7_le {s : State} (z : s.gpr .x7 = 0) : (s.gpr .x7).toNat ≤ 1 := by rw [z]; decide

/-- The twelve words modulo `p`. -/
theorem redF_ok {s : State} (z : s.gpr .x7 = 0) :
    WP isa (.block (one10 ++ (fold .x7 ++ fin))) s fun t => regsVal t tl < p ∧ regsVal t tl % p = regsVal s (tl ++ th) % p ∧ Keeps fR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  rw [WP.block_append_iff]
  refine WP.mono (one_ok s) fun s1 ⟨e1, k1, _⟩ => ?_
  have z1 := (k1.gpr .x7 (by decide)).trans z
  refine WP.mono (redc_ok z1 (.inl rfl) (Nat.le_succ_of_le (x7_le z1)) (k := 0) (by rw [e1, z1]; rfl)) fun t ⟨h, e2, k2⟩ => ⟨h, ?_, kt (k1.mono (by decide)) k2⟩
  rwa [z1, z0, Nat.mul_zero, Nat.add_zero, regsVal_keep k1 (by decide)] at e2

theorem mul_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) :
    WP isa (.block (Op.body .mul)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .mul ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (prodC_ok hA hB) fun s1 ⟨e1, z1, k1⟩ => ?_
  refine WP.mono (redF_ok z1) fun t ⟨h, e2, k2⟩ => ⟨Nat.le_of_lt h, ⟨h, ?_⟩, kz k1 k2⟩
  rwa [e1] at e2

theorem sqrB_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) :
    WP isa (.block (Op.body .sqr)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .sqr ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (sqrC_ok hA) fun s1 ⟨e1, z1, k1⟩ => ?_
  refine WP.mono (redF_ok z1) fun t ⟨h, e2, k2⟩ => ⟨Nat.le_of_lt h, ⟨h, ?_⟩, kz k1 k2⟩
  rwa [e1] at e2

theorem muln_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) :
    WP isa (.block (Op.body .muln)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .muln ∧ Keeps oR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (prodC_ok hA hB) fun s1 ⟨e1, z1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (one_ok s1) fun s2 ⟨e2, k2, _⟩ => ?_
  have K2 := kz k1 k2
  have z2 := (k2.gpr .x7 (by decide)).trans z1
  rw [WP.block_append_iff]
  refine WP.mono (fold_ok z2 (.inl rfl) (Nat.le_succ_of_le (x7_le z2)) (k := 0) (by rw [e2, z2]; rfl)) fun s3 ⟨⟨v, K, e3, e4, h4⟩, z3, k3⟩ => ?_
  rw [z2, z0, Nat.mul_zero, Nat.add_zero, regsVal_keep k2 (by decide), e1] at e3
  refine WP.mono (finN_ok z3 e4 h4) fun t ⟨h, ⟨J, e5⟩, k4⟩ => ⟨h, ?_, kz (kz K2 k3) k4⟩
  simp only [Op.Rel, e3]
  exact (cg (J := 0) (K := J + K) (y := 0) (by rw [Nat.mul_add]; omega)).trans rfl

/-! Sums -/

theorem keep2 {W : List Reg} {s t : State} (k : Keeps W s t) (a : Addr) : num t a = num s a := by rw [num, k.mem]

theorem inc_ok (s : State) (d : Reg) (h : (s.gpr d).toNat + 1 < 2 ^ 64) : WP isa (.block [.addImm .x d d 1]) s fun t =>
    (t.gpr d).toNat = (s.gpr d).toNat + 1 ∧ Keeps [d] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 1 < 4096 by decide, ite_true, read_x, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩⟩
  rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, BitVec.toNat_add, show (BitVec.ofNat 64 1).toNat = 1 from rfl]
  omega

theorem add_x7 {s : State} (z : s.gpr .x7 = 0) {d : Reg} : WP isa (.block [.adc .x d .x7 .x7]) s fun t => (t.gpr d).toNat = s.c.toNat ∧ Keeps [d] s t := by
  refine WP.mono (adcz_ok z (x7_le z)) fun t ⟨e, k⟩ => ⟨?_, k⟩
  rw [e, z]; exact Nat.zero_add _

theorem sumC_ok {s : State} {a b : Addr} (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) :
    WP isa (.block (sumCAt PA 0 PB 0)) s fun t => val7 t = num s a + num s b ∧ t.gpr .x7 = 0 ∧ Keeps oR s t := by
  simp only [sumCAt, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
  have K1 : Keeps oR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok tl rfl (hA.of_keeps K1 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kz K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok d6 rfl (hB.of_keeps K2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kz K2 k3
  have z3 : s3.gpr .x7 = 0 := by rw [k3.gpr _ (by decide), k2.gpr _ (by decide), z1]
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 tl tl d6) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kz K3 k4
  have z4 := (k4.gpr .x7 (by decide)).trans z3
  refine WP.mono (add_x7 z4) fun s5 ⟨e5, k5⟩ => ?_
  have e2 : regsVal s2 tl = num s1 a := e2
  have e3 : regsVal s3 d6 = num s2 b := e3
  rw [regsVal_keep k3 (by decide), e2, e3, keep2 K2, keep2 K1] at e4
  exact ⟨by rw [val7, e5, regsVal_keep k5 (by decide), e4], (k5.gpr .x7 (by decide)).trans z4, kz K4 k5⟩

theorem addB_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) (ha : num s a ≤ p) (hb : num s b ≤ p) :
    WP isa (.block (Op.body .add)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .add ∧ Keeps oR s t := by
  rw [Op.body, WP.block_append_iff]
  refine WP.mono (sumC_ok hA hB) fun s1 ⟨e1, z1, k1⟩ => ?_
  refine WP.mono (csub_end z1 (by omega)) fun t ⟨h, ⟨J, e2⟩, k2⟩ => ⟨h, ?_, kz k1 k2⟩
  exact cg (J := J) (K := 0) (by omega)

theorem sub_arith {x : Nat} {b : Bool} (h2 : x = (2 ^ 64 + 0 - 0 - b.toNat) % 2 ^ 64) : x = if b then 2 ^ 64 - 1 else 0 := by
  subst h2; cases b <;> rfl

theorem sub_end {D A B P R : Nat} {b c : Bool} (hA : A ≤ P) (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) (hB : B ≤ P) (h1 : D + B = A + 2 ^ 384 * b.toNat) (hD : D < 2 ^ 384)
    (h3 : R + 2 ^ 384 * c.toNat = D + if b then P else 0) (hR : R < 2 ^ 384) : R ≤ P ∧ R + B = A + P * b.toNat := by
  have hc := Bool.toNat_le c
  cases b
  · simp only [Bool.toNat_false] at h1 ⊢; rw [ite_eq_right (by decide)] at h3; omega
  · simp only [Bool.toNat_true] at h1 ⊢; rw [ite_eq_left rfl] at h3; omega

theorem subC_ok {s : State} {a b : Addr} (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) (ha : num s a ≤ p) (hb : num s b ≤ p) :
    WP isa (.block (subCAt PA 0 PB 0)) s fun t => regsVal t tl ≤ p ∧ (∃ J, regsVal t tl + num s b = num s a + p * J) ∧ t.gpr .x7 = 0 ∧ Keeps oR s t := by
  simp only [subCAt, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
  have K1 : Keeps oR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok tl rfl (hA.of_keeps K1 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kz K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok d6 rfl (hB.of_keeps K2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kz K2 k3
  have z3 : s3.gpr .x7 = 0 := by rw [k3.gpr _ (by decide), k2.gpr _ (by decide), z1]
  rw [WP.block_append_iff]
  refine WP.mono (sbn 384 tl tl d6) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kz K3 k4
  have z4 := (k4.gpr .x7 (by decide)).trans z3
  rw [WP.block_append_iff]
  refine WP.mono (sbc_ok s4 .x24 .x7 .x7) fun s5 ⟨e5, k5, _⟩ => ?_
  have K5 := kz K4 k5
  have e2 : regsVal s2 tl = num s1 a := e2
  have e3 : regsVal s3 d6 = num s2 b := e3
  rw [e3, regsVal_keep k3 (by decide), e2, keep2 K2, keep2 K1] at e4
  rw [z4] at e5
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (mask_eq (sub_arith e5))) fun s6 ⟨e6, k6⟩ => ?_
  have K6 := kz K5 k6
  refine WP.mono (adn 384 tl tl ps) fun t ⟨e7, k7⟩ => ?_
  rw [e6, regsVal_keep k6 (by decide), regsVal_keep k5 (by decide)] at e7
  obtain ⟨h1, h2⟩ := sub_end ha rfl hb e4 (tl_lt s4) e7 (tl_lt t)
  exact ⟨h1, ⟨_, h2⟩, (k7.gpr .x7 (by decide)).trans ((k6.gpr .x7 (by decide)).trans ((k5.gpr .x7 (by decide)).trans z4)), kz K6 k7⟩

theorem subB_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) (ha : num s a ≤ p) (hb : num s b ≤ p) :
    WP isa (.block (Op.body .sub)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .sub ∧ Keeps oR s t :=
  WP.mono (subC_ok hA hB ha hb) fun _ ⟨h, ⟨J, e⟩, _, k⟩ => ⟨h, cg (J := 0) (K := J) (by rw [Nat.mul_zero, Nat.add_zero, e]), k⟩

theorem red1_arith {L T W R c d P : Nat} {b : Bool} (hP : P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) (hT : 1 ≤ T) (ht : T < 2 ^ 16) (hL : L < 2 ^ 384) (hW : W < 2 ^ 384) (hR : R < 2 ^ 384)
    (hc : c = b.toNat) (h1 : W + 2 ^ 384 * c + 2 ^ 32 * T = L + (1 + 2 ^ 96 + 2 ^ 128) * T) (h2 : R + 2 ^ 384 * d = W + if !b then P else 0) :
    R < P ∧ L + 2 ^ 384 * (T - 1) = R + P * (if b then T else T - 1) := by
  subst hP
  cases b
  · simp only [Bool.toNat_false] at hc
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at h2 ⊢
    omega
  · simp only [Bool.toNat_true] at hc
    simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at h2 ⊢
    omega

/-- A number with a small top word reduced. -/
theorem red1_ok {s : State} (z : s.gpr .x7 = 0) (hT : (s.gpr .x6).toNat < 2 ^ 8) :
    WP isa (.block red1) s fun t => regsVal t tl < p ∧ (∃ J, val7 s = regsVal t tl + p * J) ∧ Keeps fR s t := by
  rw [red1, List.cons_append, List.cons_append, List.cons_append, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (inc_ok s .x6 (by omega)) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  have z1 := (k1.gpr .x7 (by decide)).trans z
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (foldC_ok z1 (by rw [e1]; omega)) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  have z2 := (k2.gpr .x7 (by decide)).trans z1
  rw [WP.block_append_iff]
  refine WP.mono (sbc_ok s2 .x24 .x7 .x7) fun s3 ⟨e3, k3, _⟩ => ?_
  have K3 := kt K2 k3
  rw [z2] at e3
  have e3 : (s3.gpr .x24).toNat = (2 ^ 64 + 0 - 0 - (!s2.c).toNat) % 2 ^ 64 := e3
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (mask_eq (sub_arith e3))) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  refine WP.mono (adn 384 tl tl ps) fun t ⟨e5, k5⟩ => ?_
  rw [e4, regsVal_keep k4 (by decide), regsVal_keep k3 (by decide)] at e5
  have h1 : 1 ≤ (s1.gpr .x6).toNat := by omega
  obtain ⟨r1, r2⟩ := red1_arith rfl h1 (by omega) (tl_lt s1) (tl_lt s2) (tl_lt t) rfl e2 e5
  refine ⟨r1, ⟨if s2.c = true then (s1.gpr .x6).toNat else (s1.gpr .x6).toNat - 1, ?_⟩, kt K4 k5⟩
  refine Eq.trans ?_ r2
  rw [regsVal_keep k1 (by decide), e1, Nat.add_sub_cancel]

theorem sum2k_ok {k : Nat} (hk : 0 < k) (hk' : k < 3) {s : State} {a b : Addr} (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) (ha : num s a ≤ p) (hb : num s b ≤ p) :
    WP isa (.block (sumCAt PA 0 PB 0 ++ shl k (tl ++ ([.x6] : List Reg)) (tl ++ ([.x6] : List Reg)) ++ red1)) s fun t => regsVal t tl ≤ p ∧ regsVal t tl % p = 2 ^ k * (num s a + num s b) % p ∧ Keeps oR s t := by
  have hp : p < 2 ^ 384 := by decide
  have h4 : 2 ^ k ≤ 4 := (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2 by omega) : 2 ^ k ≤ 2 ^ 2)
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (sumC_ok hA hB) fun s1 ⟨e1, z1, k1⟩ => ?_
  have v1 (t : State) : regsVal t (tl ++ [.x6]) = val7 t := by rw [regsVal_append, regsVal_single]; rfl
  have hb4 : 2 ^ k * val7 s1 ≤ 4 * val7 s1 := Nat.mul_le_mul_right _ h4
  rw [WP.block_append_iff]
  refine WP.mono (shl_ok hk (by omega) (d := .x17) (r := .x17) (ds := [.x22, .x23, .x11, .x12, .x13, .x6]) (ss := [.x22, .x23, .x11, .x12, .x13, .x6]) (by decide) (.inl rfl) (by
    rw [show regsVal s1 [.x17, .x22, .x23, .x11, .x12, .x13, .x6] = val7 s1 from v1 s1, show 64 * ([Reg.x22, .x23, .x11, .x12, .x13, .x6].length + 1) = 448 from rfl]; omega)) fun s2 ⟨e2, k2⟩ => ?_
  have e2 : val7 s2 = 2 ^ k * val7 s1 := (v1 s2).symm.trans (e2.trans (congrArg _ (v1 s1)))
  have K2 := kz k1 k2
  refine WP.mono (red1_ok ((k2.gpr .x7 (by decide)).trans z1) (by have : val7 s2 = _ + 2 ^ 384 * _ := rfl; omega)) fun t ⟨h, ⟨J, e3⟩, k3⟩ => ⟨Nat.le_of_lt h, ?_, kz K2 k3⟩
  rw [← e1, ← e2]
  exact cg (J := J) (K := 0) (by omega)

theorem sub2_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) (ha : num s a ≤ p) (hb : num s b ≤ p) :
    WP isa (.block (Op.body .sub2)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .sub2 ∧ Keeps oR s t := by
  have hp : p < 2 ^ 384 := by decide
  rw [Op.body, List.append_assoc, WP.block_append_iff]
  refine WP.mono (subC_ok hA hB ha hb) fun s1 ⟨h1, ⟨I, e1⟩, z1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (shl_ok (k := 1) (by decide) (by decide) (d := .x17) (r := .x17) (ds := [.x22, .x23, .x11, .x12, .x13, .x6]) (ss := [.x22, .x23, .x11, .x12, .x13]) (by decide) (.inr rfl) (by
    rw [show 64 * ([Reg.x22, .x23, .x11, .x12, .x13, .x6].length + 1) = 448 from rfl]
    have : regsVal s1 [.x17, .x22, .x23, .x11, .x12, .x13] ≤ p := h1
    omega)) fun s2 ⟨e2, k2⟩ => ?_
  have e2 : val7 s2 = 2 ^ 1 * regsVal s1 tl := by
    refine Eq.trans ?_ e2
    rw [show ([.x17, .x22, .x23, .x11, .x12, .x13, .x6] : List Reg) = tl ++ [.x6] from rfl, regsVal_append, regsVal_single]; rfl
  have K2 := kz k1 k2
  refine WP.mono (red1_ok ((k2.gpr .x7 (by decide)).trans z1) (by have : val7 s2 = _ + 2 ^ 384 * _ := rfl; omega)) fun t ⟨h, ⟨J, e3⟩, k3⟩ => ⟨Nat.le_of_lt h, ?_, kz K2 k3⟩
  exact cg (J := J) (K := 2 * I) (by rw [Nat.mul_left_comm p 2 I]; omega)

/-! Sums of products -/

theorem more2_ok {s : State} (z : s.gpr .x7 = 0) {b : Addr} (hB : Ptr s PB b 48) :
    WP isa (.block more2) s fun t => (∃ k, (t.gpr .x10).toNat = 1 + (t.gpr .x7).toNat + k ∧ regsVal t (tl ++ th) + 2 ^ 384 * k = regsVal s (tl ++ th) + 2 * num s b) ∧
      t.gpr .x7 = 0 ∧ Keeps fR s t := by
  simp only [more2, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok d6 rfl hB (by decide) (by decide) (by decide) (by decide) (by decide)) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 d6 d6 d6) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (add_x7 ((K2.gpr .x7 (by decide)).trans z)) fun s3 ⟨e3, k3⟩ => ?_
  have K3 := kt K2 k3
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 tl tl d6) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  rw [WP.block_append_iff]
  refine WP.mono (one_ok s4) fun s5 ⟨e5, k5, c5⟩ => ?_
  have K5 := kt K4 k5
  refine WP.mono (adc_ok s5 .x10 .x10 .x24) fun t ⟨e6, k6, _⟩ => ?_
  have K6 := kt K5 k6
  have zt := (K6.gpr .x7 (by decide)).trans z
  refine ⟨⟨s2.c.toNat + s4.c.toNat, ?_, ?_⟩, zt, K6⟩
  · have h2 := Bool.toNat_le s2.c
    have h4 := Bool.toNat_le s4.c
    rw [e5, c5, k5.gpr .x24 (by decide), k4.gpr .x24 (by decide), e3] at e6
    rw [zt, show (0 : BitVec 64).toNat = 0 from rfl, e6]
    omega_using [h2, h4]
  · have e1 : regsVal s1 d6 = num s b := e1
    have a3 : regsVal s3 tl = regsVal s tl := by rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
    have t4 : regsVal t tl = regsVal s4 tl := by rw [regsVal_keep k6 (by decide), regsVal_keep k5 (by decide)]
    have t5 : regsVal t th = regsVal s th := by
      rw [regsVal_keep k6 (by decide), regsVal_keep k5 (by decide), regsVal_keep k4 (by decide), regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide)]
    rw [a3, regsVal_keep k3 (by decide)] at e4
    rw [e1] at e2
    rw [tlh, tlh, t4, t5]
    omega_using [e2, e4]

theorem sqr2_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) :
    WP isa (.block (Op.body .sqr2)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .sqr2 ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (sqrC_ok hA) fun s1 ⟨e1, z1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (more2_ok z1 (hB.of_keeps k1 (by decide))) fun s2 ⟨⟨k, e2, e3⟩, z2, k2⟩ => ?_
  refine WP.mono (redc_ok z2 (.inl rfl) (Nat.le_succ_of_le (x7_le z2)) e2) fun t ⟨h, e4, k3⟩ => ⟨Nat.le_of_lt h, ?_, kz (kz k1 k2) k3⟩
  rwa [z2, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, e3, e1, keep2 k1] at e4

/-- The product doubled. -/
theorem twice_ok {s : State} : WP isa (.block twice) s fun t => regsVal t (tl ++ th) + 2 ^ 768 * (t.gpr .x20).toNat = 2 * regsVal s (tl ++ th) ∧ Keeps (tl ++ th ++ ([.x20] : List Reg)) s t := by
  have h := regsVal_lt s (tl ++ th)
  refine WP.mono (shl_ok (k := 1) (d := .x17) (ds := [.x22, .x23, .x11, .x12, .x13, .x14, .x15, .x21, .x4, .x5, .x6, .x20])
    (r := .x17) (ss := [.x22, .x23, .x11, .x12, .x13, .x14, .x15, .x21, .x4, .x5, .x6]) (s := s) (by decide) (by decide) (by decide) (.inr rfl) ?_) fun t ⟨e, k⟩ => ⟨?_, k⟩
  · show 2 ^ 1 * regsVal s (tl ++ th) < 2 ^ 832
    have h : regsVal s (tl ++ th) < 2 ^ 768 := h
    omega_using [h]
  · refine Eq.trans ?_ e
    have h (L : List Reg) : regsVal t (L ++ [.x20]) = regsVal t L + 2 ^ (64 * L.length) * (t.gpr .x20).toNat := by rw [regsVal_append, regsVal_single]
    exact (h (tl ++ th)).symm

theorem moreW_ok {s : State} (z : s.gpr .x7 = 0) {b : Addr} (hB : Ptr s .x0 b 480) {u : Reg} (hu : u = .x7 ∨ u = .x20) (hl : (s.gpr u).toNat ≤ 1) :
    WP isa (.block (moreW u)) s fun t => regsVal t (tl ++ th) + 2 ^ 768 * (t.gpr .x20).toNat = regsVal s (tl ++ th) + 2 ^ 768 * (s.gpr u).toNat + wide s b ∧
      (t.gpr .x20).toNat ≤ 2 ∧ (t.gpr .x10).toNat = 1 + (t.gpr .x20).toNat + 0 ∧ t.gpr .x7 = 0 ∧ Keeps fR s t := by
  simp only [moreW, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok d6 rfl hB (by decide) (by decide) (by decide) (by decide) (by decide)) fun s1 ⟨e1, k1⟩ => ?_
  have K1 : Keeps fR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (adn 384 tl tl d6) fun s2 ⟨e2, k2⟩ => ?_
  have K2 := kt K1 k2
  rw [WP.block_append_iff]
  refine WP.mono (ld2c_ok d6 rfl (hB.of_keeps K2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s3 ⟨e3, k3, c3⟩ => ?_
  have K3 := kt K2 k3
  rw [WP.block_append_iff]
  refine WP.mono (adds_ok false th th d6 (.inl rfl) rfl rfl (by decide)) fun s4 ⟨e4, k4⟩ => ?_
  have K4 := kt K3 k4
  have u4 : s4.gpr u = s.gpr u := by
    rcases hu with rfl | rfl <;> rw [k4.gpr _ (by decide), k3.gpr _ (by decide), k2.gpr _ (by decide), k1.gpr _ (by decide)]
  rw [WP.block_append_iff]
  refine WP.mono (adcz_ok ((K4.gpr .x7 (by decide)).trans z) (by rw [u4]; exact hl)) fun s5 ⟨e5, k5⟩ => ?_
  have K5 := kt K4 k5
  rw [WP.block_append_iff]
  refine WP.mono (one_ok s5) fun s6 ⟨e6, k6, _⟩ => ?_
  have K6 := kt K5 k6
  refine WP.mono (add_ok s6 .x10 .x10 .x20) fun t ⟨e7, k7, _⟩ => ?_
  have K7 := kt K6 k7
  have hc := Bool.toNat_le s4.c
  have t20 : t.gpr .x20 = s5.gpr .x20 := by rw [k7.gpr _ (by decide), k6.gpr _ (by decide)]
  rw [u4] at e5
  refine ⟨?_, by rw [t20, e5]; omega_using [hc, hl], ?_, (K7.gpr .x7 (by decide)).trans z, K7⟩
  · have e4 : regsVal s4 th + 2 ^ 384 * s4.c.toNat = regsVal s3 th + regsVal s3 d6 + s3.c.toNat := e4
    have hw : wide s b = wordsVal s.mem b WIDE 6 + 2 ^ 384 * wordsVal s.mem b (WIDE + 48) 6 := by
      simp only [wide, wordsVal, Nat.add_assoc, Nat.reduceAdd]; omega_using []
    rw [c3] at e4
    rw [e1, regsVal_keep k1 (by decide)] at e2
    rw [e3, regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), regsVal_keep k1 (by decide), K2.mem] at e4
    have tL : regsVal t tl = regsVal s2 tl := by
      rw [regsVal_keep k7 (by decide), regsVal_keep k6 (by decide), regsVal_keep k5 (by decide), regsVal_keep k4 (by decide), regsVal_keep k3 (by decide)]
    have tH : regsVal t th = regsVal s4 th := by rw [regsVal_keep k7 (by decide), regsVal_keep k6 (by decide), regsVal_keep k5 (by decide)]
    rw [tlh, tlh, hw, t20, e5, tL, tH]
    have e2 : regsVal s2 tl + 2 ^ 384 * s2.c.toNat = regsVal s tl + wordsVal s.mem b WIDE 6 := e2
    have e4 : regsVal s4 th + 2 ^ 384 * s4.c.toNat = regsVal s th + wordsVal s.mem b (WIDE + 48) 6 + s2.c.toNat := e4
    omega_using [e2, e4]
  · rw [e7, e6, t20, k6.gpr .x20 (by decide), e5]
    omega_using [hc, hl]

theorem mulw_ok {s : State} {a b w : Addr} (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) (hW : Ptr s .x0 w 480) :
    WP isa (.block (Op.body .mulw)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) (wide s w) (regsVal t tl) .mulw ∧ Keeps oR s t := by
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (prodC_ok hA hB) fun s1 ⟨e1, z1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (moreW_ok z1 (hW.of_keeps k1 (by decide)) (.inl rfl) (x7_le z1)) fun s2 ⟨e2, h2, x2, z2, k2⟩ => ?_
  refine WP.mono (redc_ok z2 (.inr rfl) h2 x2) fun t ⟨h, e3, k3⟩ => ⟨Nat.le_of_lt h, ?_, kz (kz k1 k2) k3⟩
  rw [Nat.mul_zero, Nat.add_zero, e2, e1, z1, z0, Nat.mul_zero, Nat.add_zero, wide, k1.mem] at e3
  exact e3

theorem mul2w_ok {s : State} {a b w : Addr} (hA : Ptr s PA a 48) (hB : Ptr s PB b 48) (hW : Ptr s .x0 w 480) :
    WP isa (.block (Op.body .mul2w)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) (wide s w) (regsVal t tl) .mul2w ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (prodC_ok hA hB) fun s1 ⟨e1, z1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono twice_ok fun s1' ⟨e1', k1'⟩ => ?_
  have K1 := kz k1 k1'
  have hb := regsVal_lt s1 (tl ++ th)
  rw [WP.block_append_iff]
  refine WP.mono (moreW_ok ((k1'.gpr .x7 (by decide)).trans z1) (hW.of_keeps K1 (by decide)) (.inr rfl) ?_) fun s2 ⟨e2, h2, x2, z2, k2⟩ => ?_
  · have hb : regsVal s1 (tl ++ th) < 2 ^ 768 := hb
    omega_using [e1', hb]
  refine WP.mono (redc_ok z2 (.inr rfl) h2 x2) fun t ⟨h, e3, k3⟩ => ⟨Nat.le_of_lt h, ?_, kz (kz K1 k2) k3⟩
  rw [Nat.mul_zero, Nat.add_zero, e2, e1', e1, wide, K1.mem] at e3
  exact e3

theorem halfB_ok {s : State} {a b : Addr} (w : Nat) (hA : Ptr s PA a 48) (ha : num s a ≤ p) :
    WP isa (.block (Op.body .half)) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s a) (num s b) w (regsVal t tl) .half ∧ Keeps oR s t := by
  simp only [Op.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
  have K1 : Keeps oR s s1 := k1.mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok tl rfl (hA.of_keeps K1 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
  have e2 : regsVal s2 tl = num s a := (show _ = num s1 a from e2).trans (keep2 K1 a)
  refine WP.mono (halve_ok ((k2.gpr .x7 (by decide)).trans z1) (by rw [e2]; exact ha)) fun t ⟨h, ⟨J, e3⟩, k3⟩ => ⟨h, ?_, kz (kz K1 k2) k3⟩
  rw [e2] at e3
  exact cg (J := 0) (K := J) (by omega)

/-! ## Steps -/

/-! ## The area -/

open VG.Proof.Fe58.AArch64 (Area T M Ar Fr look Kp Kv ins_ex ex run ix_atN nW)

/-- A number in registers. -/
def rv (g : Reg → BitVec 64) : List Reg → Nat
  | [] => 0
  | r :: rs => (g r).toNat + 2 ^ 64 * rv g rs

theorem rv_congr {g g' : Reg → BitVec 64} : ∀ {rs : List Reg}, (∀ r ∈ rs, g' r = g r) → rv g' rs = rv g rs
  | [], _ => rfl
  | r :: rs, h => by rw [rv, rv, h r List.mem_cons_self, rv_congr fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem regsVal_rv (s : State) : ∀ rs, regsVal s rs = rv s.gpr rs
  | [] => rfl
  | _ :: rs => congrArg (_ + 2 ^ 64 * ·) (regsVal_rv s rs)

/-- A number in the area's words. -/
def wv (w : Nat → BitVec 64) (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (w u).toNat + 2 ^ 64 * wv w (u + 1) k

theorem wv_congr {w w' : Nat → BitVec 64} : ∀ {k u : Nat}, (∀ i, u ≤ i → i < u + k → w' i = w i) → wv w' u k = wv w u k
  | 0, _, _ => rfl
  | k + 1, u, h => by
    rw [wv, wv, h u (Nat.le_refl _) (by omega), wv_congr fun i h1 h2 => h i (by omega) (by omega)]

theorem words_wv {b : Area} {s : State} {q : Addr} {u : Nat} (hq : q = b.base + BitVec.ofNat 64 (8 * u)) (k d : Nat) (hd : d % 8 = 0) (hk : u + d / 8 + k ≤ b.n) :
    wordsVal s.mem q d k = wv (look b s).w (u + d / 8) k := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    have e : word s.mem q d = word s.mem b (8 * (u + d / 8)) := by
      show s.mem.readW (q + BitVec.ofNat 64 d) 64 = s.mem.readW (b.base + BitVec.ofNat 64 (8 * (u + d / 8))) 64
      rw [hq, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * u + d = 8 * (u + d / 8) by omega]
    rw [wordsVal, wv, ih (d + 8) (by omega) (by omega), VG.Proof.Fe58.AArch64.look_wN (by omega), show u + (d + 8) / 8 = u + d / 8 + 1 by omega, e]

/-- Code on registers that only reads the memory. -/
theorem keep_kp {b : Area} {l : List Instr} {s : State} {W : List Reg} {P : (Reg → BitVec 64) → Prop} (hv : ∀ i ∈ l, (vdstOf i).isNone = true)
    (h : WP isa (.block l) s fun t => P t.gpr ∧ Keeps W s t) : WP isa (.block l) s fun t => (P (look b t).g ∧ Kp W (fun _ => False) (look b s) (look b t)) ∧ Fr b s t := by
  obtain ⟨tr, t, et, q, k⟩ := h
  refine ⟨tr, t, et, ⟨q, k.gpr, funext fun r => Exec.vec (c := .block l) (r := r) (fun i hi => vclobbers_of_isNone (hv i hi) r) et, fun i _ => ?_⟩, k.rd, k.wr, k.sp, k.mem ▸ VG.Proof.Weierstrass.Unch.refl _ _ _⟩
  show (if i < b.n then word t.mem b (8 * i) else 0) = if i < b.n then word s.mem b (8 * i) else 0
  rw [k.mem]

theorem T.keep {b : Area} {l : List Instr} {m : M} {W : List Reg} {P : (Reg → BitVec 64) → Prop} (hv : ∀ i ∈ l, (vdstOf i).isNone = true)
    (h : ∀ s, Ar b s → look b s = m → WP isa (.block l) s fun t => P t.gpr ∧ Keeps W s t) : T b (.block l) m fun m' => P m'.g ∧ Kp W (fun _ => False) m m' :=
  fun s hs hm => hm ▸ keep_kp hv (h s hs hm)

theorem ptr_at {b : Area} {s : State} (h : Ar b s) {r : Reg} {u n : Nat} (hr : s.gpr r = b.base + BitVec.ofNat 64 (8 * u)) (hn : 8 * u + n ≤ 8 * b.n) :
    Ptr s r (b.base + BitVec.ofNat 64 (8 * u)) n := by
  refine ⟨hr, fun d hd => ?_, by have := b.hi; omega⟩
  obtain ⟨R, hR, hc⟩ := h.wrN (8 * u + d) 8 (by omega) (by decide)
  refine ⟨R, List.mem_append_right _ hR, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hc

theorem body_vec : ∀ k : Op, ∀ i ∈ k.body, (vdstOf i).isNone = true := by
  intro k; cases k <;> decide +kernel

section
variable {b : Area}

/-- Whether a function has two operands. -/
def _root_.VG.Impl.P384.AArch64.Op.two : Op → Bool
  | .sqr | .wsqr | .half => false
  | _ => true

/-- A function's registers: where its operands and its result are. -/
structure Args (b : Area) (m : M) (u v : Nat) : Prop where
  pa : m.g PA = b.base + BitVec.ofNat 64 (8 * u)
  pb : m.g PB = b.base + BitVec.ofNat 64 (8 * v)
  x0 : m.g .x0 = b
  hu : u + 6 ≤ b.n
  hv : v + 6 ≤ b.n

theorem body_ok {k : Op} (hk : k.wide = false) {m : M} {u v : Nat} (h : Args b m u v) (ha : wv m.w u 6 ≤ p) (hb : k.two = true → wv m.w v 6 ≤ p) :
    T b (.block k.body) m fun m' => (rv m'.g tl ≤ p ∧ Op.Rel (wv m.w u 6) (wv m.w v 6) (wv m.w 48 12) (rv m'.g tl) k) ∧ Kp oR (fun _ => False) m m' := by
  refine T.keep (P := fun g => rv g tl ≤ p ∧ Op.Rel (wv m.w u 6) (wv m.w v 6) (wv m.w 48 12) (rv g tl) k) (body_vec k) fun s hs hm => ?_
  subst hm
  have pA := ptr_at hs h.pa (n := 48) (by have := h.hu; omega)
  have pB := ptr_at hs h.pb (n := 48) (by have := h.hv; omega)
  have p0 := ptr_at hs (u := 0) (n := 480) (h.x0.trans (BitVec.add_zero _).symm) (by have := b.le; omega)
  have eA : num s _ = _ := words_wv (b := b) (s := s) (u := u) rfl 6 0 rfl (by have := h.hu; omega)
  have eB : num s _ = _ := words_wv (b := b) (s := s) (u := v) rfl 6 0 rfl (by have := h.hv; omega)
  have eW : wide s _ = _ := words_wv (b := b) (s := s) (u := 0) rfl 12 384 rfl (by have := b.le; omega)
  rw [show u + 0 / 8 = u from rfl] at eA
  rw [show v + 0 / 8 = v from rfl] at eB
  rw [← eA] at ha ⊢
  rw [← eB] at hb ⊢
  rw [show 48 = 0 + 384 / 8 from rfl, ← eW]
  generalize b.base + BitVec.ofNat 64 (8 * u) = qA at *
  generalize b.base + BitVec.ofNat 64 (8 * v) = qB at *
  generalize b.base + BitVec.ofNat 64 (8 * 0) = qW at *
  have h : WP isa (.block k.body) s fun t => regsVal t tl ≤ p ∧ Op.Rel (num s qA) (num s qB) (wide s qW) (regsVal t tl) k ∧ Keeps oR s t := by
    cases k
    case mul => exact mul_ok _ pA pB
    case muln => exact muln_ok _ pA pB
    case mulw => exact mulw_ok pA pB p0
    case mul2w => exact mul2w_ok pA pB p0
    case half => exact halfB_ok _ pA ha
    case sqr => exact sqrB_ok _ pA
    case sqr2 => exact sqr2_ok _ pA pB
    case add => exact addB_ok _ pA pB ha (hb rfl)
    case sub => exact subB_ok _ pA pB ha (hb rfl)
    case sum2 => exact sum2k_ok (k := 1) (by decide) (by decide) pA pB ha (hb rfl)
    case sum4 => exact sum2k_ok (k := 2) (by decide) (by decide) pA pB ha (hb rfl)
    case sub2 => exact sub2_ok _ pA pB ha (hb rfl)
    case wmul => cases hk
    case wsqr => cases hk
  refine WP.mono h fun t ⟨h1, h2, h3⟩ => ?_
  rw [regsVal_rv] at h1 h2
  exact ⟨⟨h1, h2⟩, h3⟩

theorem wbody_ok {k : Op} (hk : k.wide = true) {m : M} {u v : Nat} (h : Args b m u v) :
    T b (.block k.body) m fun m' => rv m'.g (tl ++ th) = wv m.w u 6 * wv m.w (if k = .wmul then v else u) 6 ∧ Kp oR (fun _ => False) m m' := by
  refine T.keep (P := fun g => rv g (tl ++ th) = wv m.w u 6 * wv m.w (if k = .wmul then v else u) 6) (body_vec k) fun s hs hm => ?_
  subst hm
  have pA := ptr_at hs h.pa (n := 48) (by have := h.hu; omega)
  have pB := ptr_at hs h.pb (n := 48) (by have := h.hv; omega)
  have eA : num s _ = _ := words_wv (b := b) (s := s) (u := u) rfl 6 0 rfl (by have := h.hu; omega)
  have eB : num s _ = _ := words_wv (b := b) (s := s) (u := v) rfl 6 0 rfl (by have := h.hv; omega)
  rw [show u + 0 / 8 = u from rfl] at eA
  rw [show v + 0 / 8 = v from rfl] at eB
  cases k
  case wmul =>
    rw [ite_eq_left rfl, ← eA, ← eB]
    exact WP.mono (prodC_ok pA pB) fun t ⟨h1, _, h3⟩ => ⟨(regsVal_rv t _).symm.trans h1, h3⟩
  case wsqr =>
    rw [ite_eq_right (by decide), ← eA]
    exact WP.mono (sqrC_ok pA) fun t ⟨h1, _, h3⟩ => ⟨(regsVal_rv t _).symm.trans h1, h3⟩
  all_goals cases hk

theorem st2_ok {n : Reg} {u : Nat} : ∀ (rs : List Reg) {o k : Nat} {m : M}, rs.length % 2 = 0 → m.g n = b.base + BitVec.ofNat 64 (8 * u) → o = 8 * k → u + k + rs.length ≤ b.n → k + rs.length ≤ 64 →
    T b (.block (st2 n rs o)) m fun m' => wv m'.w (u + k) rs.length = rv m.g rs ∧ Kp [] (fun i => u + k ≤ i ∧ i < u + k + rs.length) m m'
  | [], _, _, m, _, _, _, _, _ => T.nil ⟨rfl, Kp.refl _ _ _⟩
  | [_], _, _, _, h, _, _, _, _ => absurd h (by simp)
  | t :: t' :: rs, o, k, m, hl, hn, ho, h1, h2 => by
    simp only [List.length_cons] at hl h1 h2 ⊢
    refine T.cons (m' := (m.put (u + k) (m.g t)).put (u + (k + 1)) (m.g t')) ?_ (T.mono (st2_ok rs (o := o + 16) (k := k + 2) (by omega) hn (by omega) (by omega) (by omega)) fun m' ⟨e, kp⟩ => ⟨?_, fun r hr => kp.g r hr, kp.v, fun i hi => ?_⟩)
    · simp only [ex, ite_eq_left_of_eq_true _ _ (eq_true (show o ≤ 504 by omega)), ix_atN hn k ho (by omega), ix_atN hn (k + 1) (show o + 8 = 8 * (k + 1) by omega) (by omega)]
    · rw [wv, wv, rv, rv, show u + k + 1 + 1 = u + (k + 2) by omega, e, kp.w _ (by omega), kp.w _ (by omega)]
      simp only [M.put, show ¬ u + k = u + (k + 1) by omega, show u + k + 1 = u + (k + 1) by omega, ite_true, ite_false]
    · rw [kp.w i (by omega)]
      simp only [M.put, show ¬ i = u + (k + 1) by omega, show ¬ i = u + k by omega, ite_false]

/-! ## Steps -/

variable {q : Nat} [NeZero q]

/-- The number in slot `n`. -/
def sl (m : M) (n : Nat) : Nat := wv m.w (6 * n) (if n = 8 then 12 else 6)

theorem fa (x y : Nat) : Fin.ofNat q (x + y) = Fin.ofNat q x + Fin.ofNat q y := Fin.ext (Nat.add_mod x y q)
theorem fm (x y : Nat) : Fin.ofNat q (x * y) = Fin.ofNat q x * Fin.ofNat q y := Fin.ext (Nat.mul_mod x y q)

/-- A step's result, for the slots' elements; `h` is a half. -/
def evS (h : Fin q) (E : Nat → Fin q) (s : Step) : Fin q :=
  match s.k with
  | .mul | .wmul => E s.a * E s.b
  | .muln => - (E s.a * E s.b)
  | .mulw => E s.a * E s.b + E 8
  | .mul2w => 2 * (E s.a * E s.b) + E 8
  | .sqr | .wsqr => E s.a * E s.a
  | .sqr2 => E s.a * E s.a + 2 * E s.b
  | .add => E s.a + E s.b
  | .sub => E s.a - E s.b
  | .sum2 => 2 * (E s.a + E s.b)
  | .sum4 => 4 * (E s.a + E s.b)
  | .sub2 => 2 * (E s.a - E s.b)
  | .half => h * E s.a

/-- Whether an operation adds the number at `WIDE`. -/
def _root_.VG.Impl.P384.AArch64.Op.more (k : Op) : Bool := k == .mulw || k == .mul2w

/-- The slots a step reads. -/
def rdS (s : Step) : List Nat := s.a :: (if s.k.two then [s.b] else []) ++ if s.k.more then [8] else []

def okN (n : Nat) : Bool := n < 64 && n != 8 && n != 9
def okS (s : Step) : Bool := (if s.k.wide then s.o == 8 else okN s.o) && okN s.a && okN s.b
/-- Whether the step's slots are among the first `B`. -/
def below (B : Nat) (s : Step) : Bool := s.o < B && s.a < B && s.b < B

/-- An area has 48 slots at least. -/
theorem _root_.VG.Proof.Fe58.AArch64.Area.six48 (b : Area) : 6 * 48 ≤ b.n := Nat.le_trans (by decide) b.le

def upd (E : Nat → Fin q) (o : Nat) (x : Fin q) : Nat → Fin q := fun n => if n = o then x else E n

/-- The slots' elements. -/
structure Sv (E : Nat → Fin q) (V : List Nat) (m : M) : Prop where
  ok : ∀ n ∈ V, n = 8 ∨ okN n = true
  le : ∀ n ∈ V, n ≠ 8 → sl m n ≤ p
  el : ∀ n ∈ V, Fin.ofNat q (sl m n) = E n

/-- The words a step writes. -/
def wrS (o : Nat) : Nat → Prop := fun i => 6 * o ≤ i ∧ i < 6 * o + if o = 8 then 12 else 6

/-- The registers steps change; they also change lane 0 of `OV`, where the result's address goes. Not `x28`,
the goroutine's register under Go's ABI. -/
def stepR : List Reg := [PA, PB, .x30, .x16, .x17] ++ oR
/-- Those that a step's pointers and its call change. -/
abbrev ptR : List Reg := [PA, PB, .x30, .x16, .x17, PO]

theorem Sv.out {E : Nat → Fin q} {V : List Nat} {m m' : M} (h : Sv E V m) {o : Nat} {x : Fin q} (ho : o = 8 ∨ okN o = true) (k : ∀ i, ¬ wrS o i → m'.w i = m.w i)
    (hl : o ≠ 8 → sl m' o ≤ p) (hx : Fin.ofNat q (sl m' o) = x) : Sv (upd E o x) (o :: V) m' := by
  have e : ∀ n ∈ o :: V, n ≠ o → n ∈ V ∧ sl m' n = sl m n := fun n hn hne => by
    have hn := (List.mem_cons.mp hn).resolve_left hne
    refine ⟨hn, wv_congr fun i h1 h2 => k i ?_⟩
    have := h.ok n hn
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at this ho
    simp only [wrS]
    split at h2 <;> split <;> omega
  refine ⟨fun n hn => ?_, fun n hn h8 => ?_, fun n hn => ?_⟩
  · rcases List.mem_cons.mp hn with rfl | hn
    · exact ho
    · exact h.ok n hn
  · by_cases c : n = o
    · subst c; exact hl h8
    · rw [(e n hn c).2]; exact h.le n (e n hn c).1 h8
  · by_cases c : n = o
    · subst c; simp only [upd, ite_true]; exact hx
    · simp only [upd, c, ite_false]; rw [(e n hn c).2]; exact h.el n (e n hn c).1

/-- What a function leaves, in the field. -/
theorem rel_ev (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {s : Step} {a b w r : Nat} (ha : Fin.ofNat q a = E s.a) (hb : s.k.two = true → Fin.ofNat q b = E s.b)
    (hw : s.k.more = true → Fin.ofNat q w = E 8) (hr : Op.Rel a b w r s.k) : Fin.ofNat q r = evS h E s := by
  obtain ⟨k, o, x, y⟩ := s
  have f : ∀ {u v : Nat}, u % p = v % p → Fin.ofNat q u = Fin.ofNat q v := fun {u v} c => Fin.ext (show u % q = v % q by rw [hq]; exact c)
  have o2 : Fin.ofNat q 2 = 2 := rfl
  cases k <;> simp only [Op.Rel, evS] at hr ⊢
  case mul => rw [f hr.2, fm, ha, hb rfl]
  case muln =>
    have e : Fin.ofNat q (r + a * b) = 0 := f (v := 0) hr
    rw [fa, fm, ha, hb rfl] at e
    grind
  case mulw => rw [f hr, fa, fm, ha, hb rfl, hw rfl]
  case mul2w => rw [f hr, fa, fm, fm, ha, hb rfl, hw rfl, o2]
  case half =>
    have e := f hr
    rw [fm, ha, o2] at e
    rw [← e, ← Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm h, hh, Lean.Grind.Semiring.one_mul]
  case sqr => rw [f hr.2, fm, ha]
  case sqr2 => rw [f hr, fa, fm, fm, ha, hb rfl, o2]
  case add => rw [f hr, fa, ha, hb rfl]
  case sub =>
    have e := f hr
    rw [fa, ha, hb rfl] at e
    grind
  case sum2 => rw [f hr, fm, fa, ha, hb rfl, o2]
  case sum4 => rw [f hr, fm, fa, ha, hb rfl, show Fin.ofNat q 4 = 4 from rfl]
  case sub2 =>
    have e := f hr
    rw [fa, fm, fm, ha, hb rfl, o2] at e
    grind

theorem kv_st {X Y : Nat → Prop} {m n m1 m2 : M} (kn : Kv ptR [OV] nW m n) (k1 : Kp stepR nW n m1)
    (k2 : Kp [] X m1 m2) (hX : ∀ i, X i → Y i) : Kv stepR [OV] Y m m2 :=
  (((⟨fun r h => kn.g r fun c => h ((by decide : ∀ r ∈ ptR, r ∈ stepR) r c), kn.v, fun i _ => kn.w i id⟩ : Kv stepR [OV] Y m n).trans
    (k1.kv [OV]) (fun _ h => h) (fun _ h => h) fun _ h => absurd h id).trans (k2.kv [OV]) (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => h) hX)

theorem kp_setR (m : M) (r : Reg) (x : BitVec 64) : Kp [r] nW m (m.set r x) := ⟨fun r' hr => by
  simp only [List.mem_singleton] at hr
  simp only [M.set, hr, ite_false], rfl, fun _ _ => rfl⟩

theorem kp_setPA (m : M) (x : BitVec 64) : Kp [PA] nW m (m.set PA x) := kp_setR m PA x

theorem lin_keep : ∀ k : Op, k.lin = true → ∀ i ∈ k.body, clobbers i PO = false := by
  intro k; cases k <;> decide +kernel

/-- A sum's or a difference's body leaves `PO` as it was. -/
theorem body_lin {k : Op} {m : M} {Q : M → Prop} (h : T b (.block k.body) m Q) : T b (.block k.body) m fun m' => Q m' ∧ (k.lin = true → m'.g PO = m.g PO) :=
  fun s hs hm => by
    obtain ⟨tr, t, et, q, f⟩ := h s hs hm
    exact ⟨tr, t, et, ⟨q, fun hk => by rw [← hm]; exact Exec.gpr (c := .block k.body) (fun i hi => lin_keep k hk i hi) et (.inl rfl)⟩, f⟩

/-- A result's pointer from lane 0 of `OV`, or where `PO` has it. -/
theorem tail_ok {s : Step} (hk : s.k.wide = false) {n : M} (gO : if s.k.lin then n.g PO = b.base + BitVec.ofNat 64 (8 * (6 * s.o)) else (n.v OV).extractLsb' (64 * 0) 64 = b.base + BitVec.ofNat 64 (8 * (6 * s.o))) :
    ∃ is r, s.k.tail = is ++ st2 r tl 0 ∧ ∀ m1 : M, m1.g .x0 = b → (s.k.lin = true → m1.g PO = n.g PO) → Kp oR (fun _ => False) n m1 →
      T b (.block is) m1 fun m2 => m2.g r = b.base + BitVec.ofNat 64 (8 * (6 * s.o)) ∧ Kp [PA] nW m1 m2 := by
  rw [Op.tail, hk]
  by_cases hl : s.k.lin = true
  · rw [hl] at gO ⊢
    exact ⟨[], PO, rfl, fun m1 _ g5 _ => T.nil ⟨(g5 rfl).trans gO, Kp.refl _ _ _⟩⟩
  · rw [Bool.not_eq_true] at hl
    rw [hl] at gO ⊢
    refine ⟨[.umov .x PA OV 0], PA, rfl, fun m1 _ _ k1 => T.run (m' := m1.set PA (b.base + BitVec.ofNat 64 (8 * (6 * s.o)))) ?_ ⟨by simp only [M.set, ite_true], kp_setPA m1 _⟩⟩
    have gO : (n.v OV).extractLsb' (64 * 0) 64 = b.base + BitVec.ofNat 64 (8 * (6 * s.o)) := gO
    simp only [run, ex, show 0 < 2 by decide, ite_true, Option.bind_some, k1.v, gO]

theorem below_n {b : Area} {B : Nat} {s : Step} (h : below B s = true) (hB : 6 * B ≤ b.n) : 6 * s.o + 6 ≤ b.n ∧ 6 * s.a + 6 ≤ b.n ∧ 6 * s.b + 6 ≤ b.n := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem okS_lt {s : Step} (hs : okS s = true) : s.o < 64 ∧ s.a < 64 ∧ s.b < 64 := by
  simp only [okS, Bool.and_eq_true] at hs
  obtain ⟨⟨ho, ha⟩, hb⟩ := hs
  have nN : ∀ {n}, okN n = true → n < 64 := fun {n} h => by
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h; omega
  refine ⟨?_, nN ha, nN hb⟩
  split at ho
  · have := eq_of_beq ho; omega
  · exact nN ho

/-- A step's operation, from where its pointers point: in a function (returning with `x30` as it was) or inline. -/
theorem stepCore (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {V : List Nat} {m n : M}
    (hV : Sv E V m) {s : Step} (hs : okS s = true) (hn : 6 * s.o + 6 ≤ b.n ∧ 6 * s.a + 6 ≤ b.n ∧ 6 * s.b + 6 ≤ b.n) (hr : ∀ n ∈ rdS s, n ∈ V)
    (kn : Kv ptR [OV] nW m n) (gA : Args b n (6 * s.a) (6 * s.b)) (wn : n.w = m.w) {tail : List Instr}
    (tw : s.k.wide = true → tail = st2 .x0 (tl ++ th) WIDE)
    (tn : s.k.wide = false → ∃ is r, tail = is ++ st2 r tl 0 ∧ ∀ m1 : M, m1.g .x0 = b → (s.k.lin = true → m1.g PO = n.g PO) → Kp oR (fun _ => False) n m1 →
      T b (.block is) m1 fun m2 => m2.g r = b.base + BitVec.ofNat 64 (8 * (6 * s.o)) ∧ Kp [PA] nW m1 m2) :
    T b (.block (s.k.body ++ tail)) n fun m' => m'.g .x30 = n.g .x30 ∧
      (Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Kv stepR [OV] (wrS s.o) m m' ∧ (s.k = .mul ∨ s.k = .sqr → sl m' s.o < p)) := by
  simp only [okS, Bool.and_eq_true] at hs
  obtain ⟨⟨ho, ha⟩, hb⟩ := hs
  have nN : ∀ {n}, okN n = true → n < 64 ∧ n ≠ 8 ∧ n ≠ 9 := fun {n} h => by
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h; omega
  have hA := nN ha
  have hB := nN hb
  have hO : s.o < 64 := by
    split at ho
    · have := eq_of_beq ho; omega
    · exact (nN ho).1
  have s6 : ∀ {n}, n ≠ 8 → ∀ m : M, sl m n = wv m.w (6 * n) 6 := fun {n} h m => by rw [sl, ite_eq_right h]
  have ma : s.a ∈ V := hr _ (by simp [rdS])
  have mb : s.k.two = true → s.b ∈ V := fun h => hr _ (by simp [rdS, h])
  have mw : s.k.more = true → 8 ∈ V := fun h => hr _ (by simp [rdS, h])
  refine T.app ?_
  cases hk : s.k.wide
  case false =>
    rw [hk] at ho
    have h8 := nN ho
    refine T.mono (body_lin (body_ok hk gA (by rw [wn, ← s6 hA.2.1]; exact hV.le _ ma hA.2.1) fun h => by rw [wn, ← s6 hB.2.1]; exact hV.le _ (mb h) hB.2.1)) fun m1 ⟨⟨⟨l1, r1⟩, k1⟩, g5⟩ => ?_
    obtain ⟨is, r, rfl, hi0⟩ := tn hk
    refine T.app (T.mono (hi0 m1 ((k1.g _ (by decide)).trans gA.x0) g5 k1) fun m1' ⟨gO1, k0⟩ =>
      T.mono (st2_ok (u := 6 * s.o) tl (k := 0) rfl gO1 rfl (by have : tl.length = 6 := rfl; have := hn.1; omega) (by decide)) fun m2 ⟨e2, k2⟩ => ⟨?_, ?_⟩)
    · rw [k2.g _ (by simp), k0.g _ (by decide), k1.g _ (by decide)]
    have k1' : Kp stepR nW n m1' :=
      (k1.mono (fun r h => List.mem_append_right _ h) fun _ h => h).trans k0 (by decide) fun _ h => h
    have e2 : sl m2 s.o = rv m1.g tl := by
      rw [Nat.add_zero, show tl.length = 6 from rfl] at e2
      rw [s6 h8.2.1 m2, e2]
      exact rv_congr fun r hr => k0.g r fun c => by
        simp only [List.mem_singleton] at c; subst c; exact absurd hr (by decide)
    have K : Kv stepR [OV] (wrS s.o) m m2 := kv_st kn k1' k2 fun i hi => by
      have : tl.length = 6 := rfl
      simp only [wrS, h8.2.1, ite_false]
      omega
    refine ⟨hV.out (.inr ho) K.w (fun _ => e2 ▸ l1) ?_, K, ?_⟩ <;> rw [e2]
    · rw [wn] at r1
      exact rel_ev hq hh ((s6 hA.2.1 m) ▸ hV.el _ ma) (fun h => (s6 hB.2.1 m) ▸ hV.el _ (mb h)) (fun h => hV.el _ (mw h)) r1
    · rintro (e | e) <;> rw [e] at r1 <;> exact r1.1
  case true =>
    rw [hk] at ho
    have ho : s.o = 8 := eq_of_beq ho
    refine T.mono (wbody_ok hk gA) fun m1 ⟨r1, k1⟩ => ?_
    rw [tw hk]
    refine T.mono (st2_ok (u := 0) (tl ++ th) (k := 48) rfl ((k1.g _ (by decide)).trans (gA.x0.trans (BitVec.add_zero _).symm)) rfl (Nat.le_trans (by decide) b.le) (by decide)) fun m2 ⟨e2, k2⟩ => ⟨?_, ?_⟩
    · rw [k2.g _ (by decide), k1.g _ (by decide)]
    have e2 : sl m2 s.o = rv m1.g (tl ++ th) := by rw [ho]; exact e2
    have K : Kv stepR [OV] (wrS s.o) m m2 := kv_st kn (k1.mono (fun r h => List.mem_append_right _ h) fun _ h => h) k2 fun i hi => by
      have : (tl ++ th).length = 12 := rfl
      simp only [wrS, ho, ite_true]
      omega
    refine ⟨hV.out (.inl ho) K.w (fun h => absurd ho h) ?_, K, fun e => by rcases e with e | e <;> rw [e] at hk <;> cases hk⟩
    rw [e2, r1, wn, fm, ← s6 hA.2.1, hV.el _ ma]
    cases k : s.k <;> rw [k] at hk mb <;> first | cases hk | skip
    · rw [ite_eq_left rfl, ← s6 hB.2.1, hV.el _ (mb rfl), evS, k]
    · rw [ite_eq_right (by decide), ← s6 hA.2.1, hV.el _ ma, evS, k]

/-- A step's call, once its pointers are set. -/
theorem step_call (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {V : List Nat} {m m1 n : M} (h0 : m.g .x0 = b)
    (hV : Sv E V m) {s : Step} (hs : okS s = true) (hn : 6 * s.o + 6 ≤ b.n ∧ 6 * s.a + 6 ≤ b.n ∧ 6 * s.b + 6 ≤ b.n) (hr : ∀ n ∈ rdS s, n ∈ V) (k1 : Kv ptR [OV] nW m m1)
    (o1 : if s.k.lin then m1.g PO = b.base + BitVec.ofNat 64 (8 * (6 * s.o)) else (m1.v OV).extractLsb' (64 * 0) 64 = b.base + BitVec.ofNat 64 (8 * (6 * s.o)))
    (g2 : ∀ r, r ≠ .x30 → r ≠ .x16 → r ≠ .x17 → n.g r = ((m1.set PA (b.base + BitVec.ofNat 64 (8 * (6 * s.a)))).set PB (b.base + BitVec.ofNat 64 (8 * (6 * s.b)))).g r)
    (v2 : n.v = m1.v) (w2 : n.w = m1.w) :
    T b (.block s.k.code) n fun m' => m'.g .x30 = n.g .x30 ∧
      (Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Kv stepR [OV] (wrS s.o) m m' ∧ (s.k = .mul ∨ s.k = .sqr → sl m' s.o < p)) := by
  obtain ⟨hO, hA, hB⟩ := okS_lt hs
  have kn : Kv ptR [OV] nW m n := ⟨fun r hr => by
    refine Eq.trans ?_ (k1.g r hr)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1]
    simp only [M.set, hr.1, hr.2.1, ite_false], fun r hr => by rw [v2]; exact k1.v r hr, fun i hi => by rw [w2]; exact k1.w i hi⟩
  have gA : Args b n (6 * s.a) (6 * s.b) := by
    refine ⟨?_, ?_, (kn.g _ (by decide)).trans h0, hn.2.1, hn.2.2⟩
    · rw [g2 _ (by decide) (by decide) (by decide)]; rfl
    · rw [g2 _ (by decide) (by decide) (by decide)]; rfl
  exact stepCore hq hh hV hs hn hr kn gA (funext fun i => kn.w i id) (tail := s.k.tail) (fun hk => by rw [Op.tail, hk]; rfl)
    fun hk => tail_ok hk (by rw [v2, g2 PO (by decide) (by decide) (by decide)]; exact o1)

theorem step_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {V : List Nat} {m : M} (h0 : m.g .x0 = b)
    (hV : Sv E V m) {s : Step} (hs : okS s = true) (hn : 6 * s.o + 6 ≤ b.n ∧ 6 * s.a + 6 ≤ b.n ∧ 6 * s.b + 6 ≤ b.n) (hr : ∀ n ∈ rdS s, n ∈ V) :
    T b (Impl.P384.AArch64.step s) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Kv stepR [OV] (wrS s.o) m m' ∧ (s.k = .mul ∨ s.k = .sqr → sl m' s.o < p) := by
  obtain ⟨hO, hA, hB⟩ := okS_lt hs
  have e48 : ∀ n, b.base + BitVec.ofNat 64 (48 * n) = b.base + BitVec.ofNat 64 (8 * (6 * n)) := fun n => by rw [show 48 * n = 8 * (6 * n) by omega]
  -- The result's pointer.
  refine T.seq (T.app (T.mono (Q := fun n => Kv ptR [OV] nW m n ∧
      if s.k.lin then n.g PO = b.base + BitVec.ofNat 64 (8 * (6 * s.o)) else (n.v OV).extractLsb' (64 * 0) 64 = b.base + BitVec.ofNat 64 (8 * (6 * s.o))) ?_ fun m1 ⟨k1, o1⟩ => ?_))
  · split
    · refine T.cons (m' := m.set PO (b.base + BitVec.ofNat 64 (8 * (6 * s.o)))) (by simp only [ex, show 48 * s.o < 4096 by omega, ite_true, h0, e48]) (T.nil ⟨?_, by simp only [M.set, ite_true]⟩)
      exact (((kp_setR m PO _).kv [OV])).mono' (by decide) fun _ h => h
    · refine T.cons (m' := m.set PA (b.base + BitVec.ofNat 64 (8 * (6 * s.o)))) (by simp only [ex, show 48 * s.o < 4096 by omega, ite_true, h0, e48]) (T.cons (ins_ex (by decide)) (T.nil ⟨?_, ?_⟩))
      · exact (((kp_setPA m _).kv [OV]).mono' (rs' := ptR) (by decide) fun _ h => h).trans (Fe58.AArch64.kv_setV _ _ _) (by simp) (fun _ h => h) fun _ h => h
      · simp only [M.set, M.setV, ite_true]
        rw [extract_setLane64 _ _ (by decide) (by decide), ite_eq_left rfl]
  have h1 := (k1.g .x0 (by decide)).trans h0
  refine T.cons (m' := m1.set PA (b.base + BitVec.ofNat 64 (8 * (6 * s.a)))) (by simp only [ex, show 48 * s.a < 4096 by omega, ite_true, h1, e48]) <|
    T.cons (m' := (m1.set PA (b.base + BitVec.ofNat 64 (8 * (6 * s.a)))).set PB (b.base + BitVec.ofNat 64 (8 * (6 * s.b)))) ?_ <| T.nil <| T.call fun n g2 v2 w2 => ?_
  · have : (m1.set PA (b.base + BitVec.ofNat 64 (8 * (6 * s.a)))).g .x0 = b := h1
    simp only [ex, show 48 * s.b < 4096 by omega, ite_true, this, e48]
  exact step_call hq hh h0 hV hs hn hr k1 o1 g2 v2 w2

/-- A step inline, the reference the doubling's block is checked against (`Double.lean`): its operands'
addresses, its operation, and its result's address from `x0` again. -/
def stepIC (s : Step) : List Instr :=
  [.addImm .x PA .x0 (48 * s.a), .addImm .x PB .x0 (48 * s.b)] ++
    (s.k.body ++ if s.k.wide then st2 .x0 (tl ++ th) WIDE else .addImm .x PA .x0 (48 * s.o) :: st2 PA tl 0)

theorem stepI_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {V : List Nat} {m : M} (h0 : m.g .x0 = b)
    (hV : Sv E V m) {s : Step} (hs : okS s = true) (hn : 6 * s.o + 6 ≤ b.n ∧ 6 * s.a + 6 ≤ b.n ∧ 6 * s.b + 6 ≤ b.n) (hr : ∀ n ∈ rdS s, n ∈ V) :
    T b (.block (stepIC s)) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Kv stepR [OV] (wrS s.o) m m' ∧ (s.k = .mul ∨ s.k = .sqr → sl m' s.o < p) := by
  obtain ⟨hO, hA, hB⟩ := okS_lt hs
  have e48 : ∀ n, b.base + BitVec.ofNat 64 (48 * n) = b.base + BitVec.ofNat 64 (8 * (6 * n)) := fun n => by rw [show 48 * n = 8 * (6 * n) by omega]
  refine T.cons (by simp only [ex, show 48 * s.a < 4096 by omega, ite_true]; rfl) <|
    T.cons (by simp only [ex, show 48 * s.b < 4096 by omega, ite_true]; rfl) ?_
  refine T.mono (stepCore (tail := if s.k.wide then st2 .x0 (tl ++ th) WIDE else .addImm .x PA .x0 (48 * s.o) :: st2 PA tl 0)
    hq hh hV hs hn hr ?_ ?_ ?_ (fun hk => by rw [hk]; rfl) fun hk => ⟨[.addImm .x PA .x0 (48 * s.o)], PA, by rw [hk]; rfl, fun m1 g0 _ _ =>
      T.run (m' := m1.set PA (b.base + BitVec.ofNat 64 (8 * (6 * s.o)))) ?_ ⟨by simp only [M.set, ite_true], kp_setPA m1 _⟩⟩) fun _ q => q.2
  · refine ⟨fun r hr => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2.1, ite_false]
  · refine ⟨?_, ?_, by rw [← h0]; rfl, hn.2.1, hn.2.2⟩ <;> (rw [← e48, ← h0]; rfl)
  · rfl
  · simp only [run, ex, show 48 * s.o < 4096 by omega, ite_true, Option.bind_some, g0, e48]

/-! ## Lists of steps -/

/-- The elements after steps. -/
def evs (h : Fin q) (E : Nat → Fin q) : List Step → Nat → Fin q
  | [] => E
  | s :: ss => evs h (upd E s.o (evS h E s)) ss

/-- The steps work in the first `B` slots, and read only those with an element: those of `V` and their own. -/
def okSs (B : Nat) (V : List Nat) : List Step → Bool
  | [] => true
  | s :: ss => (okS s && below B s) && (rdS s).all V.contains && okSs B (s.o :: V) ss

/-- The slots with an element after steps. -/
def outV (V : List Nat) : List Step → List Nat
  | [] => V
  | s :: ss => outV (s.o :: V) ss

/-- The words that steps write. -/
def wrSs (ss : List Step) : Nat → Prop := fun i => ∃ s ∈ ss, wrS s.o i

/-- The slots whose numbers are below `p`: those last written by a product or a square. -/
def ltV (L : List Nat) : List Step → List Nat
  | [] => L
  | s :: ss => ltV (if s.k = .mul ∨ s.k = .sqr then s.o :: L else L.filter (· ≠ s.o)) ss

def Lt (L : List Nat) (m : M) : Prop := ∀ n ∈ L, okN n = true ∧ sl m n < p

theorem Lt.step {L : List Nat} {m m' : M} {s : Step} (h : Lt L m) (hs : okS s = true) (k : ∀ i, ¬ wrS s.o i → m'.w i = m.w i) (hl : s.k = .mul ∨ s.k = .sqr → sl m' s.o < p) :
    Lt (if s.k = .mul ∨ s.k = .sqr then s.o :: L else L.filter (· ≠ s.o)) m' := by
  have old (n : Nat) (hn : n ∈ L) (ho : n ≠ s.o) : okN n = true ∧ sl m' n < p := by
    obtain ⟨o, l⟩ := h n hn
    have o' := o
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at o'
    refine ⟨o, ?_⟩
    rw [sl, ite_eq_right o'.1.2] at l ⊢
    rwa [wv_congr fun i h1 h2 => k i fun ⟨w1, w2⟩ => by split at w2 <;> omega]
  split
  · rename_i hk
    intro n hn
    by_cases e : n = s.o
    · subst e
      refine ⟨?_, hl hk⟩
      simp only [okS, Bool.and_eq_true] at hs
      have := hs.1.1
      rcases hk with hk | hk <;> rw [hk] at this <;> exact this
    · exact old n ((List.mem_cons.mp hn).resolve_left e) e
  · intro n hn
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hn
    exact old n h1 (of_decide_eq_true h2)

theorem steps_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {B : Nat} (hB : 6 * B ≤ b.n) : ∀ (ss : List Step) {E : Nat → Fin q} {V L : List Nat} {m : M}, m.g .x0 = b → Sv E V m → Lt L m → okSs B V ss = true →
    T b (steps ss) m fun m' => Sv (evs h E ss) (outV V ss) m' ∧ Lt (ltV L ss) m' ∧ Kv stepR [OV] (wrSs ss) m m'
  | [], _, _, _, _, _, hV, hL, _ => T.nil ⟨hV, hL, Kv.refl _ _ _ _⟩
  | s :: ss, E, V, L, m, h0, hV, hL, hs => by
    simp only [okSs, Bool.and_eq_true] at hs
    obtain ⟨⟨h1, h3⟩, h4⟩ := hs
    have one : T b (Impl.P384.AArch64.step s) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Lt (if s.k = .mul ∨ s.k = .sqr then s.o :: L else L.filter (· ≠ s.o)) m' ∧ Kv stepR [OV] (wrSs (s :: ss)) m m' :=
      T.mono (step_ok hq hh h0 hV h1.1 (below_n h1.2 hB) fun n hn => by simpa using List.all_eq_true.mp h3 n hn) fun m' ⟨q, k, l⟩ =>
        ⟨q, hL.step h1.1 k.w l, ⟨k.g, k.v, fun j hj => k.w j fun c => hj ⟨s, List.mem_cons_self, c⟩⟩⟩
    match ss, h4 with
    | [], _ => exact one
    | s' :: ss, h4 =>
      refine T.seq (T.mono one fun m₁ ⟨q, l, k⟩ => T.mono (steps_ok hq hh hB (s' :: ss) ((k.g _ (by decide)).trans h0) q l h4) fun m₂ ⟨q', l', k'⟩ =>
        ⟨q', l', k.trans k' (fun _ h => h) (fun _ h => h) fun j ⟨x, hx, hj⟩ => ⟨x, List.mem_cons_of_mem _ hx, hj⟩⟩)

/-- Steps inline, one after the other. -/
def stepsI (ss : List Step) : List Instr := ss.flatMap stepIC

theorem stepsI_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {B : Nat} (hB : 6 * B ≤ b.n) : ∀ (ss : List Step) {E : Nat → Fin q} {V L : List Nat} {m : M}, m.g .x0 = b → Sv E V m → Lt L m → okSs B V ss = true →
    T b (.block (stepsI ss)) m fun m' => Sv (evs h E ss) (outV V ss) m' ∧ Lt (ltV L ss) m' ∧ Kv stepR [OV] (wrSs ss) m m'
  | [], _, _, _, _, _, hV, hL, _ => T.nil ⟨hV, hL, Kv.refl _ _ _ _⟩
  | s :: ss, E, V, L, m, h0, hV, hL, hs => by
    simp only [okSs, Bool.and_eq_true] at hs
    obtain ⟨⟨h1, h3⟩, h4⟩ := hs
    show T b (.block (stepIC s ++ stepsI ss)) m _
    exact T.app (T.mono (stepI_ok hq hh h0 hV h1.1 (below_n h1.2 hB) fun n hn => by simpa using List.all_eq_true.mp h3 n hn) fun m₁ ⟨q, k, l⟩ =>
      T.mono (stepsI_ok hq hh hB ss ((k.g _ (by decide)).trans h0) q (hL.step h1.1 k.w l) h4) fun m₂ ⟨q', l', k'⟩ =>
        ⟨q', l', (⟨k.g, k.v, fun j hj => k.w j fun c => hj ⟨s, List.mem_cons_self, c⟩⟩ : Kv stepR [OV] (wrSs (s :: ss)) m m₁).trans k'
          (fun _ h => h) (fun _ h => h) fun j ⟨x, hx, hj⟩ => ⟨x, List.mem_cons_of_mem _ hx, hj⟩⟩)

/-- The element in slot `n`. -/
abbrev ev (q : Nat) [NeZero q] (m : M) (n : Nat) : Fin q := Fin.ofNat q (sl m n)

/-- A slot that steps may start from: one of `okN`, or the wide slot 8. -/
def okV (n : Nat) : Bool := n == 8 || okN n

theorem okV_ok {V : List Nat} (h : V.all okV = true) : ∀ n ∈ V, n = 8 ∨ okN n = true := fun n hn => by
  have := List.all_eq_true.mp h n hn
  simp only [okV, Bool.or_eq_true, beq_iff_eq] at this
  exact this

/-- The slots' numbers are in their bounds. -/
def Bd (V : List Nat) (m : M) : Prop := ∀ n ∈ V, n ≠ 8 → sl m n ≤ p

theorem steps_lt (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {B : Nat} (hB : 6 * B ≤ b.n) (ss : List Step) {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hV : Bd V m)
    (hs : (V.all okV && okSs B V ss) = true) :
    T b (steps ss) m fun m' => Bd (outV V ss) m' ∧ (∀ n ∈ outV V ss, ev q m' n = evs h (ev q m) ss n) ∧ (∀ n ∈ ltV [] ss, sl m' n < p) ∧ Kv stepR [OV] (wrSs ss) m m' := by
  rw [Bool.and_eq_true] at hs
  exact T.mono (steps_ok hq hh hB ss h0 ⟨okV_ok hs.1, hV, fun _ _ => rfl⟩ (fun _ h => absurd h (by simp)) hs.2)
    fun m' ⟨q, l, k⟩ => ⟨q.le, q.el, fun n hn => (l n hn).2, k⟩

theorem steps_ev (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {B : Nat} (hB : 6 * B ≤ b.n) (ss : List Step) {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hV : Bd V m)
    (hs : (V.all okV && okSs B V ss) = true) :
    T b (steps ss) m fun m' => Bd (outV V ss) m' ∧ (∀ n ∈ outV V ss, ev q m' n = evs h (ev q m) ss n) ∧ Kv stepR [OV] (wrSs ss) m m' :=
  T.mono (steps_lt hq hh hB ss h0 hV hs) fun _ ⟨q, e, _, k⟩ => ⟨q, e, k⟩

theorem stepsI_ev (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {B : Nat} (hB : 6 * B ≤ b.n) (ss : List Step) {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hV : Bd V m)
    (hs : (V.all okV && okSs B V ss) = true) :
    T b (.block (stepsI ss)) m fun m' => Bd (outV V ss) m' ∧ (∀ n ∈ outV V ss, ev q m' n = evs h (ev q m) ss n) ∧ Kv stepR [OV] (wrSs ss) m m' := by
  rw [Bool.and_eq_true] at hs
  exact T.mono (stepsI_ok hq hh hB ss (L := []) h0 ⟨okV_ok hs.1, hV, fun _ _ => rfl⟩ (fun _ h => absurd h (by simp)) hs.2)
    fun m' ⟨q, _, k⟩ => ⟨q.le, q.el, k⟩

end

end VG.Proof.P384.AArch64
