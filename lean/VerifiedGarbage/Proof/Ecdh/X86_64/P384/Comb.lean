module

public import VerifiedGarbage.Proof.Fe48.X86_64.ScratchR
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOddG
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx

/-!
# P-384's run-time comb as an ECDH multiplication

`mulQC` is the multiplication of `vg_ecdh_p384_ifma`: the odd window method's scalar prep with the constant
`32^J - 1 + 2^384`, then the comb (`combWin_ok`), which reads the static table of constants
(`VG_P384_ECDH_IFMA`, `ConstsG`): `mulQC_ok` is `mulQJEG_with` for it.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384
open VG.Proof.Fe48.X86_64.P384EcdhWin (ConstsAt combV KW combWin_ok)
open VG.Impl.Fe48.X86_64.P384EcdhWin (constsName constsWords)

/-- The static table of the comb's constants: readable, its words, and past the working space. -/
def ConstsG (base : Addr) (s : State) : Prop :=
  InRegions s.rd (s.syms constsName) (8 * constsWords.length) ∧
  (∀ i < constsWords.length, s.mem.readW (s.syms constsName + BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0) ∧
  (s.syms constsName).toNat + 8 * constsWords.length ≤ 2 ^ 64 ∧
  Region.Disjoint ⟨s.syms constsName, 8 * constsWords.length⟩ ⟨base, 8192⟩

theorem ConstsG.at {base : Addr} {s : State} (h : ConstsG base s) : ConstsAt base (s.syms constsName) s := by
  obtain ⟨⟨r, hr, hc⟩, hv, hn, hf⟩ := h
  exact ⟨rfl, ⟨⟨r, List.mem_append_left _ hr, hc⟩, hv⟩, hn, hf⟩

/-- The table's bytes are past the working space. -/
theorem consts_out {base T : Addr} (hn : T.toNat + 8 * constsWords.length ≤ 2 ^ 64)
    (hf : Region.Disjoint ⟨T, 8 * constsWords.length⟩ ⟨base, 8192⟩) :
    ∀ i < constsWords.length, ∀ b < 8, 8192 ≤ Mont.ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
  intro i hi b hb
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc := Offset.contains_base T (d := 8 * i + b) (n := 1) (k := 8 * constsWords.length) (by omega) (by omega)
  have := hf _ hc
  simp only [Region.Contains, Nat.not_le] at this
  simp only [Mont.ofs]
  omega

theorem ConstsG.keep {base : Addr} {s s' : State} (h : ConstsG base s) (hy : s'.syms = s.syms) (hrd : s'.rd = s.rd)
    (hb : Beyond base size s.mem s'.mem) : ConstsG base s' := by
  obtain ⟨hr, hv, hn, hf⟩ := h
  refine ⟨by rw [hrd, hy]; exact hr, fun i hi => ?_, by rw [hy]; exact hn, by rw [hy]; exact hf⟩
  rw [hy, ← hv i hi]
  exact Mem.readW_congr fun b hb' => hb _ (consts_out hn hf i hi b (by omega_using [hb']))

/-- The multiplication with the comb inlined at every depth. -/
def mulQC : Prog isa := .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p384x))
  (.seq (Impl.Ecdh.X86_64.Cfg.jwinPrepO p384x (2 ^ 384))
    (.seq (Impl.Fe48.X86_64.P384EcdhWin.combWin KW).inlineAll (.block (Impl.Ecdh.X86_64.Cfg.fixSign p384x))))

theorem e_lt : 2 ^ (64 * p384x.n) + 2 ^ 384 ≤ 2 * 32 ^ (Impl.Ecdh.X86_64.Cfg.jwinJ p384x - 1) := by
  decide +kernel

theorem pow_even (n : Nat) : 2 ^ (n + 1) % 2 = 0 := by rw [Nat.pow_succ]; exact Nat.mul_mod_left _ _

/-- `combWin_ok` for any curve equal to P-384's, so that its points keep their type. -/
theorem combWin_okC {C : Spec.Weierstrass.Curve} (hCe : C = Spec.P384.curve) {base T : Addr} {s : State}
    {g : Reg → BitVec 64} {P : Spec.Weierstrass.Point C} {k : Nat}
    (hL : Weierstrass.Law C) (hO : Weierstrass.PrimeOrder C) (hA : Weierstrass.AM3 C)
    (hs : Mont.X86_64.Scr s base 8192) (hC : ConstsAt base T s) (hM : Mont.ModOkW KW.M 8192 C.p s.mem base)
    (hF : Weierstrass.X86_64.JacWinFixedO KW C base s P k) (hX : Fixed p384x base g s.mem)
    (hP : Spec.Weierstrass.onCurve C P = true) :
    WP isa (Impl.Fe48.X86_64.P384EcdhWin.combWin KW).inlineAll s fun s' =>
      Mont.X86_64.KeepRegs (Weierstrass.X86_64.powClob KW.M.n) s s' ∧
      Weierstrass.Unch base combV s.mem s'.mem ∧ Mont.ModOkW KW.M 8192 C.p s'.mem base ∧
      (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal s'.mem base x KW.M.n < C.p) ∧
      (k % 2 = 1 ∧ 2 ^ 384 < k ∧ k < 2 ^ 384 + C.n →
        Weierstrass.Rep C (Weierstrass.X86_64.tmv C KW.M.n base s' KW.R.x)
          (Weierstrass.X86_64.tmv C KW.M.n base s' KW.R.y)
          (Weierstrass.X86_64.tmv C KW.M.n base s' KW.R.z) (Spec.Weierstrass.mul (k - 2 ^ 384) P)) := by
  subst hCe
  have hp := VG.Proof.Fe48.X86_64.P384EcdhWin.curve_p
  have h6 : KW.M.n = 6 := rfl
  rw [hp] at hM ⊢
  rw [h6]
  exact combWin_ok hL hO hA hs hC hM hF hX hP

/-- The comb computes `[d]P` on P-384, reading the static table of its constants. -/
theorem mulQC_ok (hI : Weierstrass.X86_64.InvSounds) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    MulOkG p384x mulQC (mulQJW p384x ++ combV) [] ConstsG := by
  unfold mulQC
  refine mulQJEG_with (p384x_ok hI) (Or.inr rfl) hL hK (by decide) e_lt (fun h hy hrd hb => h.keep hy hrd hb)
    (by unfold FixedOk; decide) (by decide) fun {P} hP {k} hkJ {base} {s} hs hM hG {g} hX hF => ?_
  rw [Proof.Fe48.X86_64.P384.inline_inlineAll]
  have hw := combWin_okC (C := p384x.C) rfl hL hO (p384x_ok hI).am3 hs hG.at hM hF hX hP
  refine WP.mono hw fun s' ⟨a, b, c, d, e⟩ => ⟨a, b.mono fun w hw => List.mem_append_right _ hw, c, d, ?_⟩
  intro kO hk h1 h2
  obtain ⟨E, hE⟩ : ∃ E, 2 ^ 384 = E := ⟨_, rfl⟩
  have he : E % 2 = 0 := by have := pow_even 383; rw [show 383 + 1 = 384 from rfl, hE] at this; exact this
  rw [hE] at hk e
  have hk' : k - E = kO := by omega
  have := e ⟨by omega, by omega, by omega⟩
  rw [hk'] at this
  rw [show jwQO p384x = KW from rfl]
  exact this

end VG.Proof.Ecdh.X86_64.P384
