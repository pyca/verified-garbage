module

-- separate module: generic over the curve, for the signed combs (the brainpool curves' signatures and verifications, and P-224's `vg_p224_mul_base`), and not imported by the ECDH proofs
public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
public import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddP
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectPass
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Ecdsa.X86_64.Inv
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
import VerifiedGarbage.Proof.Ecdh.X86_64.Window
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst

/-!
# ECDSA's signature on x86-64 with a comb for any `a`

`HAddAt`: code that computes `D = A + E` at every state a comb reaches (an
entry's `Z` one), as the combs' proofs ask of their addition.

`Cfg.signGW` (`Impl/Ecdsa/X86_64/CombGeneral.lean`) with any `[k]G` from `K` that meets
`GMulSrc` is `Cfg.sign` with that `[k]G` (`signGM_ok`), whose proof is `sign_ok`'s
(`Proof/Ecdsa/X86_64/Main.lean`). The comb with a top comb (`Proof/Ecdsa/X86_64/CombTop.lean`)
meets it.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-! ## The addition -/

/-- What `D = A + E` gives: only the comb's slots changed, `D` reduced and
representing `R`. -/
structure HAddPost (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (R : Point C) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (clob K.M.n) s s'
  unch : Unch base (combW K.toComb) s.mem s'.mem
  mod : ModOkW K.M size C.p s'.mem base
  lt : ∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s'.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s' K.D.x) (tmv C K.M.n base s' K.D.y) (tmv C K.M.n base s' K.D.z) R

/-- `add` computes `D = A + E` at the state `s`, for an `E` whose `Z` is one if
`aff` (a mixed addition may then be `add`). -/
def HAddAt (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (aff : Bool) (add : Prog isa)
    (s : State) : Prop :=
  ∀ {P Q : Point C}, Scr s base size → ModOkW K.M size C.p s.mem base →
    (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p) →
    onCurve C P = true → onCurve C Q = true →
    Rep C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) P →
    Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) Q →
    (aff = true → tmv C K.M.n base s K.E.z = 1) →
    WP isa add.inline s (HAddPost K C base size (Spec.Weierstrass.add P Q) s)

/-- `add`, called. -/
theorem HAddAt.call {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} {aff : Bool} {add : Prog isa}
    {t : State} (f : String) (hnc : add.noCalls = true) (h : HAddAt K C base size aff add t) :
    HAddAt K C base size aff (.call f add) t := by
  intro P Q hs hM hlt hP hQ hRA hRE hz
  show WP isa add t _
  rw [← Code.inline_of_noCalls hnc]
  exact h hs hM hlt hP hQ hRA hRE hz

end VG.Proof.Weierstrass.X86_64

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

/-- The temporary area, for fewer than nine words, is apart from the table of
`k + c₀`'s bits (`64 (n + 1)` bytes from `bitsAt n 0`). -/
theorem tmp_apart_hbits (c : Cfg) (h9 : c.n ≠ 9) :
    c.sl TMP + 8 * c.n ≤ bitsAt c.n 0 ∨ bitsAt c.n 0 + (64 * c.n + 64) ≤ c.sl TMP := by
  rw [bitsAt_eq, sl_eq']
  by_cases h6 : c.n = 6
  · right; rw [ix_tmp6 c h6, h6]; decide
  · left; rw [ix_of_ne c (.inr fun h => h.elim h9 h6)]; unfold TMP; omega_arith

/-- What `[k]G` by the signed comb writes: the comb's slots, `EM`, `k + c₀`
(`n + 1` words at `WK`) and the table of its bits. -/
abbrev hW (c : Cfg) : List (Nat × Nat) :=
  slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] ++
    [(bitsAt c.n 0, 64 * c.n + 64), (c.sl WK, 8 * (c.n + 1))]

theorem fixedOk_hW : FixedOk c (hW c) := by
  refine FixedOk.append (fixedOk_slW (by decide)) fun w hw => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (by decide) 0 _))
  · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (i := 12) (j := WK) (by decide)))

theorem apart_hW4 : ∀ i ∈ [K, D, E, FLAG], ∀ w ∈ hW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  intro i hi w hw
  obtain hi45 : i < 45 ∧ i ≠ TMP ∧ i < WK := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  rcases List.mem_append.mp hw with hw | hw
  · refine apart_slW (fun h => ?_) w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl (sl_below_bits c hi45.1 0 0 (.inl hi45.2.1))
    · exact Or.inl (sl_lt c hi45.2.2 (.inl hi45.2.1))

/-- `[k]G` into `R` by `gm`, for `k` in slot `src`, from the configuration's tables
(`combConsts`, held at `s₀`, unchanged in the working space): what the signature, the public key and the verification
need of their `[k]G`. -/
def GMulSrc (c : Cfg) (gm : Prog isa) (src : Nat) : Prop :=
  ∀ {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State}, Scr s base size → Fixed c base g s.mem →
    TblsHeld c s₀ s₀.wr → Begins s₀.wr base wide →
    (∀ r ∈ Abi.constRegions (fun n => s₀.syms n) c.combConsts, r ∈ s.rd) → s.syms = s₀.syms →
    Unch base [(0, wide)] s₀.mem s.mem →
    WP isa gm.inline s fun s' =>
      KeepRegs (powClob c.n) s s' ∧ Unch base (hW c) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (sv c base s src < c.C.n → Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s src) (G c.C)))

/-- `[k]G` from `K`, for the signature: a `GMul` that makes the table of bits itself. -/
theorem GMulSrc.gMul {gm : Prog isa} (h : GMulSrc c gm K) : GMul c true gm.inline (hW c) :=
  ⟨by decide, fixedOk_hW, apart_hW4, fun hp s hS =>
    WP.mono (h hS.scr hS.fixed hp.tbls (.of_mem (by rw [hp.wr]; simp)) (fun r hr => by rw [hS.rd, hp.rd]; simp [hr])
      hS.syms (hS.unch.cover (by decide)))
      fun s' ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', fun _ h => by
        rw [← hS.k]; exact R' (by rw [hS.k]; exact h)⟩⟩

theorem signG_inline (c : Cfg) (gm : Prog isa) : (c.signGW gm).inline = .seq (c.setupWith (some E)) (.seq (c.kBitsIf true)
    (.seq gm.inline (.seq c.pPow.inline (.seq c.middle.inline (.seq c.nPow.inline c.scalar.inline))))) := by
  show Code.seq _ (Code.seq (c.kBitsIf true).inline (Code.seq _
    (Code.seq c.pPow.inline (Code.seq c.middle.inline (Code.seq c.nPow.inline c.scalar.inline))))) = _
  rw [kBitsIf_inline]
  rfl

/-- `tailX` of the signature with `[k]G` by `gm` is `signTail`'s check. -/
theorem signTail_of_tailX {c : Cfg} {gm : Prog isa} (h : tailX (c.signGW gm).inline = true) :
    keepsXCode .xmm10 (signTail c gm.inline) = true := by
  rw [signG_inline] at h; exact h

/-- `sign_ok` for `signGW gm`, its `[k]G` from `K` by `gm`. -/
theorem signGM_ok (hc : BaseCfgOk c) (hC : Law c.C) {gm : Prog isa} (hgm : GMulSrc c gm K)
    (hx : keepsXCode .xmm10 (signTail c gm.inline) = true) {s₀ : State} (hp : Pre c s₀) :
    WP isa (c.signGW gm).inline s₀ fun s' =>
      (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ SignPost c s₀ s' := by
  rw [signG_inline]
  have h := hx
  rw [signTail_eq] at h
  simp only [keepsXCode, Bool.and_eq_true] at h
  exact stage₁ hc (Or.inr (Or.inr rfl)) hp.setup fun _ S₁ => stage₂ hc hgm.gMul (hgm.gMul.keepsOut h.1) (signRest_x h.2).1 hp rfl S₁
    fun _ S₂ => stage₃ hc S₂ (signRest_x h.2).2.1 fun _ S₃ => stage₄ hc hC (by decide) hp rfl S₃ (signRest_x h.2).2.2

end VG.Proof.Ecdsa.X86_64
