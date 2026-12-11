module

-- separate module: generic over the curve, for every curve whose `a` is not `-3` (the brainpool curves' signatures and verifications), and not imported by the ECDH and public-key proofs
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

## The comb

`TCombCfg.combH` (`Impl/Weierstrass/X86_64/TCombGeneral.lean`) is Hamburg's
signed comb, whose sums `Proof/Weierstrass/Hamburg.lean` gives. A digit
(`hdigit_ok`) is read from the table of bits by Horner's rule over the
teeth `s` bits apart (`hornerStride_ok`), its top tooth the sign
(`hsignMask_ok`); the entry is selected as the unsigned comb's is
(`selectL_ok`) and negated when the top tooth is clear (`hentry_ok`), and the
complete addition for any `a` (`rcb_ok`, `Law.add`), with `a R mod p` in
`S.a` and `3 b R mod p` in the slot of `-y` (`generalS_apart`), adds it
(`genAdd_ok`, `stepH_ok`). A round runs every comb (`roundLoop_ok`), each
after a doubling, the same addition of `A` to itself (`dblH_ok`,
`roundsH_ok`); `combH_ok` gives `A = [hHi 0]P` (`HInv` is the loop's
invariant).

## The signature

`Cfg.signGW` (`Impl/Ecdsa/X86_64/CombGeneral.lean`) with `[k]G` by the bits
of `k + c₀` (`Cfg.hPrep`) and `Cfg.gMulG d s` is `Cfg.sign` with that `[k]G`,
which makes the table of bits itself. Its proof is `sign_ok`'s
(`Proof/Ecdsa/X86_64/Main.lean`) with the comb's: the comb's slots are
numbered slots, apart as `combH_ok` needs (`tcombLayH`), its constants
`hValsG`'s, and its tables, checked for the curve (`HCombOk`), give
`[k]G` from `[hHi 0]P` (`hHi_zero`, `hamb_final`): `gMulH_ok'`, which
verification uses too, and `gMulH_gMul`, `signG_ok`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-- The complete addition of `generalStep` writes apart from what it reads:
`neg`, its `b3`, is one of the comb's slots that the addition does not write. -/
theorem generalS_apart {K : TCombCfg} {size : Nat} (hL : TCombLay K size) :
    RcbApart K.generalS K.A K.E K.D := by
  have h := hL.comb.add
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb, combWs] at hnd h
  refine ⟨h.nodup, fun x hx => ?_⟩
  simp only [rcbR, TCombCfg.generalS, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.apart _ (by simp [rcbR])
  · show K.neg ∉ rcbW K.S K.D
    exact fun hm => (List.nodup_append.mp hnd).2.2 _ (by simp) _ hm rfl
  all_goals exact h.apart _ (by simp [rcbR])

/-- The entry survives `3 b R mod p` stored to `-y`'s slot, which only `rax`
and that slot's bytes change. -/
theorem TEntryPost.setNeg {K : TCombCfg} {C : Curve} {base : Addr} {size k i : Nat} {s s₂ s₃ : State}
    (hL : TCombLay K size) (E : TEntryPost K C base size k i s s₂) (k₃ : KeepRegs [.rax] s₂ s₃)
    (O₃ : Outside base K.neg (8 * K.M.n) s₂.mem s₃.mem) : TEntryPost K C base size k i s s₃ := by
  have hn := E.scr.nowrap
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hw : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₃.mem base x K.M.n = wordsVal s₂.mem base x K.M.n := by
    intro x hx
    obtain hxs : x ∈ combWs K.toComb := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> tcomb_mem
    obtain hne : x ≠ K.neg := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd
    refine O₃.unch.wordsVal (fun w hw => ?_) (by have := hle x (combWs_slots _ x hxs); omega_using [hn, this])
    simp only [List.mem_singleton] at hw; subst hw
    exact hL.comb.apart₂ hxs (by tcomb_mem) hne
  obtain ht : ∀ x ∈ [K.E.x, K.E.y, K.E.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s₂ x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hw x hx]
  refine ⟨E.scr.of_keepRegs k₃ (by decide), E.keep.trans (k₃.mono fun r hr => ?_),
    (E.unch.trans O₃.unch).mono fun w hw => ?_, fun x hx => by rw [hw x hx]; exact E.lt x hx, ?_, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr; simp [clob, acc]
  · rcases List.mem_append.mp hw with h | h
    · exact h
    · simp only [List.mem_singleton] at h; subst h; simp
  · rw [ht _ (by simp), ht _ (by simp), ht _ (by simp)]; exact E.rep
  · rw [ht _ (by simp)]; exact E.z

/-! ## The addition -/

/-- `D = A + E` by `genAdd b3`, the complete addition for any `a`, with `a R mod p`
in `S.a` and `b3 = 3 b R mod p` put in `neg`: only the comb's slots but `A`
and `E` (and `rax` and `clob`) change. -/
theorem genAdd_ok {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} (hL : TCombLay K size) (hC : Law C)
    (hu : UnitMod C.p (2 ^ (64 * K.M.n)))
    (b3 : Nat) (hb : b3 < C.p) (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hro : ∀ x ∈ combRo K.toComb, wordsVal s.mem base x K.M.n < C.p)
    (haS : tmv C K.M.n base s K.S.a = Fin.ofNat C.p C.a)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p)
    {PA PE : Point C} (hPA : onCurve C PA = true) (hPE : onCurve C PE = true)
    (hRA : Rep C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) PA)
    (hRE : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) PE)
    {fn : String} (hf : K.M.fn = none) (hnc : Mont.callOf K.M = none) :
    WP isa (K.genAdd b3 (some fn)).inline s fun s' => Scr s' base size ∧ KeepRegs (clob K.M.n) s s' ∧
      Unch base (combW K.toComb) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z],
        wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n) ∧
      (∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.D.x) (tmv C K.M.n base s' K.D.y) (tmv C K.M.n base s' K.D.z)
        (Spec.Weierstrass.add PA PE) := by
  have hn := hs.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  unfold TCombCfg.genAdd
  simp only [Code.inline]
  rw [← Code.inline_of_noCalls (VG.Proof.Weierstrass.X86_64.fprogB_noCalls hf hnc (rcb K.generalS K.A K.E K.D))]
  refine WP.seq (WP.mono (setConst_ok hs (n := K.M.n) (o := K.neg) (x := b3) (hle K.neg (by tcomb_mem))
    (Nat.lt_trans hb hpn)) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_)
  obtain hs₃ := hs.of_keepRegs k₃ (by decide)
  obtain hnW : ∀ w ∈ [(K.neg, 8 * K.M.n)], w ∈ combW K.toComb := fun w hw => by
    rw [List.mem_singleton.mp hw]; simp [combW, combWs, TCombCfg.toComb]
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := O₃.unch.mono hnW
  obtain hmoW := tcombW_mo hL hM
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hM.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hkeep : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z, K.S.a, K.S.b3, K.zero],
      wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    obtain hxs : x ∈ combSlots K.toComb := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
    have hne : x + 8 * K.M.n ≤ K.neg ∨ K.neg + 8 * K.M.n ≤ x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ap : ∀ {y : Nat}, y ∈ combWs K.toComb → y ≠ K.neg → y + 8 * K.M.n ≤ K.neg ∨ K.neg + 8 * K.M.n ≤ y :=
        fun hy h => hL.comb.apart₂ hy (by tcomb_mem) h
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact combW_ro hL.comb (x := K.S.a) (by simp [combRo, TCombCfg.toComb]) (K.neg, 8 * K.M.n)
          (by simp [combW, combWs, TCombCfg.toComb])
      · exact combW_ro hL.comb (x := K.S.b3) (by simp [combRo, TCombCfg.toComb]) (K.neg, 8 * K.M.n)
          (by simp [combW, combWs, TCombCfg.toComb])
      · exact combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb]) (K.neg, 8 * K.M.n)
          (by simp [combW, combWs, TCombCfg.toComb])
    exact O₃.wordsVal hne (by have := hle x hxs; omega_using [hn, this])
  obtain hSl : ∀ x ∈ rcbR K.generalS K.A K.E, x ∈ combSlots K.toComb := by
    intro x hx
    simp only [rcbR, TCombCfg.generalS, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
  obtain hlt₃ : ∀ x ∈ rcbR K.generalS K.A K.E, wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, TCombCfg.generalS, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hkeep _ (by simp)]; exact hro _ (by simp [combRo, TCombCfg.toComb])
    · rw [e₃]; exact hb
    all_goals rw [hkeep _ (by simp)]; exact hlt _ (by simp)
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.generalS K.A K.E) (tmv C K.M.n base s₃) s₃ :=
    ⟨hs₃, hM₃, hSl, hlt₃, fun _ _ => rfl⟩
  obtain hSl' : ∀ x ∈ rcbW K.generalS K.D ++ rcbR K.generalS K.A K.E, x ∈ combSlots K.toComb := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [combSlots, List.mem_append, TCombCfg.toComb]; exact Or.inr hx
    · exact hSl x hx
  refine WP.mono (rcb_ok hL.comb.lay hu (generalS_apart hL) hSl' I₃ (fun _ h => h)) fun s₄ ⟨P₄, I₄, t₄, _⟩ => ?_
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  obtain tv : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z, K.S.a, K.S.b3, K.zero],
      tmv C K.M.n base s₃ x = tmv C K.M.n base s x := fun x hx => by
    show toM _ _ _ = toM _ _ _; rw [hkeep x hx]
  obtain tb : tmv C K.M.n base s₃ K.neg = Fin.ofNat C.p (3 * C.b) := by
    show toM _ _ _ = _; rw [e₃]; exact hbm
  rw [show K.generalS.a = K.S.a from rfl, show K.generalS.b3 = K.neg from rfl] at t₄
  rw [tv _ (by simp), haS, tb, tv K.A.x (by simp), tv K.A.y (by simp), tv K.A.z (by simp), tv K.E.x (by simp),
    tv K.E.y (by simp), tv K.E.z (by simp)] at t₄
  obtain hR := hC.add hPA hPE hRA hRE t₄.symm
  obtain U₄ : Unch base (combW K.toComb) s₃.mem s₄.mem := P₄.unch.mono fun w hw => by
    simp only [combW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | h
    · exact Or.inl ⟨y, by simp only [combWs, List.mem_append, TCombCfg.toComb]; exact Or.inr hy, rfl⟩
    · exact Or.inr (by rw [h]; rfl)
  obtain hAE₄ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z],
      wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base x K.M.n := hL.comb.wordsVal_add hsz P₄.unch
  obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ rcbW K.generalS K.D ++ rcbR K.generalS K.A K.E :=
    fun _ hx => List.mem_append_left _ (by
      simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h <;> simp [h])
  refine ⟨I₄.scr, (k₃.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp [clob]).trans
      (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄),
    (U₁₃.trans U₄).mono (fun w hw => by rcases List.mem_append.mp hw with h | h <;> exact h), I₄.mod, fun x hx => by rw [hAE₄ x hx, hkeep x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h | h | h | h <;> simp [h])],
    fun x hx => I₄.lt x (hDv x hx), ?_⟩
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp))]
    exact hR


/-! ## The loop -/

/-- The signed comb's invariant: `A` represents `[z]P`, `rbx = j`, and the
table of bits (all `w J` bytes) and the tables are where the digits and the
selection read them. -/
structure HInv (K : TCombCfg) (C : Curve) (base : Addr) (size B : Nat) (T : Addr)
    (ws : List (BitVec 64)) (P : Point C) (s₀ s : State) (z : Int) (j : Nat) : Prop where
  scr : Scr s base size
  rbx : s.gpr .rbx = BitVec.ofNat 64 j
  keep : KeepRegs (powClob K.M.n) s₀ s
  unch : Unch base (tcombW K) s₀.mem s.mem
  mod : ModOkW K.M size C.p s.mem base
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) (zmul z P)
  bits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0
  tbl : TblMem s T ws
  tsym : s.syms K.tsym = T

/-- The entry survives `3 b R mod p` stored to `-y`'s slot. -/
theorem HEntryPost.setNeg {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} {Q : Point C} {s s₂ s₃ : State}
    (hL : TCombLay K size) (E : HEntryPost K C base size Q s s₂) (k₃ : KeepRegs [.rax] s₂ s₃)
    (O₃ : Outside base K.neg (8 * K.M.n) s₂.mem s₃.mem) : HEntryPost K C base size Q s s₃ := by
  have hn := E.scr.nowrap
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hw : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₃.mem base x K.M.n = wordsVal s₂.mem base x K.M.n := by
    intro x hx
    obtain hxs : x ∈ combWs K.toComb := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> tcomb_mem
    obtain hne : x ≠ K.neg := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd
    refine O₃.unch.wordsVal (fun w hw => ?_) (by have := hle x (combWs_slots _ x hxs); omega_using [hn, this])
    simp only [List.mem_singleton] at hw; subst hw
    exact hL.comb.apart₂ hxs (by tcomb_mem) hne
  obtain ht : ∀ x ∈ [K.E.x, K.E.y, K.E.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s₂ x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hw x hx]
  refine ⟨E.scr.of_keepRegs k₃ (by decide), E.keep.trans (k₃.mono fun r hr => ?_),
    (E.unch.trans O₃.unch).mono fun w hw => ?_, fun x hx => by rw [hw x hx]; exact E.lt x hx, ?_, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr; simp [clob, acc]
  · rcases List.mem_append.mp hw with h | h
    · exact h
    · simp only [List.mem_singleton] at h; subst h; simp
  · rw [ht _ (by simp), ht _ (by simp), ht _ (by simp)]; exact E.rep
  · rw [ht _ (by simp)]; exact E.z

/-- Comb `j - 1` of round `i`: its digit added to `A`. -/
theorem stepH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HVals K C P nc st tbl)
    (b3 : Nat) (hb : b3 < C.p) (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    (haS : tmv C K.M.n base s₀ K.S.a = Fin.ofNat C.p C.a) {fn : String} (hf : K.M.fn = none)
    (hnc : Mont.callOf K.M = none)
    {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc)
    (hI : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s z j) :
    WP isa (K.stepH st i b3 (some fn)).inline s fun s' =>
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s'
        (z + hDig B K.w st (j - 1) i) (j - 1) ∧ s'.zf = some (decide (j - 1 = 0)) := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hP := hV.hamb.onP
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hJ] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  refine WP.of_syms ?_
  show WP isa (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit st i)) (.seq K.selectL (.seq (.block (K.hnegY st i))
    (.seq (K.genAdd b3 (some fn)).inline (.block (copyPt K.M.n K.A K.D ++ [.alu .test .rbx (.reg .rbx)])))))) s _
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (decRbx_ok s hj (by omega_using [hjn, hnc64]) hI.rbx) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base := by rw [hm₁]; exact hI.mod
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hI.bits t ht
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hT : s₁.syms K.tsym = T := by rw [sy₁]; exact hI.tsym
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono (hentry_ok hL hC hV hpn hs₁ hM₁ hJ hws hi (c := j - 1) (by omega_using [hjn, hj]) b₁ hbits₁ hz
      hT hTM h10)
    fun s₂' h₂' => WP.seq (WP.mono h₂' fun s₂ h₂ => WP.seq (WP.mono h₂ fun s₃ E₃ => ?_))
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]; exact E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hI.mod.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by rw [← hm₁]; exact hL.comb.wordsVal_entry hsz E₃.unch x hx
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U₃.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  refine WP.seq (WP.mono (genAdd_ok hL hC hV.unit b3 hb hbm hpn E₃.scr hM₃
      (fun x hx => by rw [hro x hx]; exact hF.ro_lt x hx)
      (by show toM _ _ _ = _; rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact haS)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        all_goals exact E₃.lt _ (by simp))
      (hC.onCurve_zmul hP z) (hC.onCurve_zmul hP _)
      (by rw [tA _ (by simp), tA _ (by simp), tA _ (by simp)]; exact hI.rep) E₃.rep hf hnc)
    fun s₄ ⟨hs₄, K₄, U₄, hM₄, hAE₄, hD₄, hR₄⟩ => ?_)
  rw [hC.add_zmul hP] at hR₄
  -- `A = D`, and the counter tested.
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 (j - 1) := by
    rw [K₄.gpr _ (rbx_not_clob _), E₃.keep.gpr _ (rbx_not_clob _), b₁]
  rw [WP.block_append_iff]
  refine WP.mono (copyPt_ok hs₄ (n := K.M.n) (o := K.A) (a := K.D) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₅ ⟨ex₅, ey₅, ez₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  obtain hb₅ : s₅.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [k₅.gpr _ (by decide), hb₄]
  refine WP.mono_syms (testRbx_ok s₅ (by omega_using [hjn, hnc64]) hb₅) fun s₆ ⟨z₆, k₆⟩ sy₆ => ?_
  have m₆ : s₆.mem = s₅.mem := k₆.2.1
  obtain U₆ : Unch base (combW K.toComb) s₄.mem s₆.mem := by
    rw [m₆]
    exact O₅.mono (combSelW_A_sub (K := K.toComb))
  obtain U : Unch base (combW K.toComb) s.mem s₆.mem := (U₁₃.trans (U₄.trans U₆)).mono fun w hw => by
    simp only [List.mem_append] at hw; rcases hw with h | h | h <;> exact h
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  intro hsy
  refine ⟨⟨hs₅.of_keeps k₆ (by decide), by rw [k₆.1 _ (by decide), hb₅], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hsy]; exact hI.tsym⟩, z₆⟩
  · have c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
    obtain c₃ : KeepRegs (powClob K.M.n) s₁ s₃ := E₃.keep.mono clob_powClob
    obtain c₄ : KeepRegs (powClob K.M.n) s₃ s₄ := K₄.mono clob_powClob
    obtain c₅ : KeepRegs (powClob K.M.n) s₄ s₅ := k₅.mono fun r hr => clob_powClob _ (by
      simp only [List.mem_singleton] at hr; subst hr; simp [clob])
    obtain c₆ : KeepRegs (powClob K.M.n) s₅ s₆ := (Keeps.regs k₆).mono fun r hr => absurd hr List.not_mem_nil
    exact hI.keep.trans (c₁.trans (c₃.trans (c₄.trans (c₅.trans c₆))))
  · exact (hI.unch.trans U).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  · exact hI.mod.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [m₆, ex₅]; exact hD₄ _ (by simp)
    · rw [m₆, ey₅]; exact hD₄ _ (by simp)
    · rw [m₆, ez₅]; exact hD₄ _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal s₆.mem base x K.M.n = wordsVal s₄.mem base y K.M.n →
        tmv C K.M.n base s₆ x = tmv C K.M.n base s₄ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e (by rw [m₆, ex₅]), e (by rw [m₆, ey₅]), e (by rw [m₆, ez₅])]
    exact hR₄
  · intro t ht
    rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
    exact hI.bits t ht
  · exact TblMem.of_unch hI.tbl (by rw [k₆.2.2.1, k₆.2.2.2, k₅.rd, k₅.wr, K₄.rd, K₄.wr, E₃.keep.rd, E₃.keep.wr,
      k₁.2.2.1, k₁.2.2.2]) U (fun w hw => tcombW_size hL hI.mod w (List.mem_append_left _ hw)) hF.out


/-- The invariant with `rbx = v`. -/
theorem HInv.movRbx {K : TCombCfg} {C : Curve} {base : Addr} {size B : Nat} {T : Addr}
    {ws : List (BitVec 64)} {P : Point C} {s₀ s : State} {z : Int} {j v : Nat} (hv : v < 2 ^ 31)
    (hI : HInv K C base size B T ws P s₀ s z j) :
    WP isa (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 v))]) s fun t => HInv K C base size B T ws P s₀ t z v := by
  refine WP.mono_syms (movRbx_ok s hv) fun t ⟨b, k⟩ sy => ?_
  have m : t.mem = s.mem := k.2.1
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  refine ⟨hI.scr.of_keeps k (by decide), b, hI.keep.trans ((Keeps.regs k).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e]; exact hI.rep,
    fun q hq => by rw [m]; exact hI.bits q hq, hI.tbl.unch (by rw [k.2.2.1, k.2.2.2]) fun _ _ _ _ => by rw [m],
    by rw [sy]; exact hI.tsym⟩

/-- `A = 2 A`. -/
theorem dblH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HVals K C P nc st tbl)
    (b3 : Nat) (hb : b3 < C.p) (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (haS : tmv C K.M.n base s₀ K.S.a = Fin.ofNat C.p C.a) {fn : String} (hf : K.M.fn = none)
    (hnc : Mont.callOf K.M = none)
    {j : Nat} {z : Int} {s : State}
    (hI : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s z j) :
    WP isa (K.dblH b3 (some fn)).inline s fun s' =>
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' (2 * z) j := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hP := hV.hamb.onP
  refine WP.of_syms ?_
  show WP isa (.seq (.block (copyPt K.M.n K.E K.A)) (.seq (K.genAdd b3 (some fn)).inline
    (.block (copyPt K.M.n K.A K.D)))) s _
  refine WP.seq (WP.mono (copyPt_ok hI.scr (n := K.M.n) (o := K.E) (a := K.A) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₁ ⟨ex₁, ey₁, ez₁, k₁, O₁⟩ => ?_)
  obtain hs₁ := hI.scr.of_keepRegs k₁ (by decide)
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)], w ∈ combW K.toComb :=
    fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp [combW, combWs, TCombCfg.toComb]
  obtain U₁ : Unch base (combW K.toComb) s.mem s₁.mem := O₁.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base :=
    hI.mod.unch U₁ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₁.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    refine O₁.wordsVal (fun w hw => ?_) (by
      have := hle x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      omega_using [hn, this])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hw
    rcases hw with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
      exact hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
  obtain U₁' : Unch base (tcombW K) s₀.mem s₁.mem :=
    (hI.unch.trans U₁).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₁.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U₁'.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₁ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  obtain hRA : Rep C (tmv C K.M.n base s₁ K.A.x) (tmv C K.M.n base s₁ K.A.y) (tmv C K.M.n base s₁ K.A.z)
      (zmul z P) := by rw [tA _ (by simp), tA _ (by simp), tA _ (by simp)]; exact hI.rep
  obtain hRE : Rep C (tmv C K.M.n base s₁ K.E.x) (tmv C K.M.n base s₁ K.E.y) (tmv C K.M.n base s₁ K.E.z)
      (zmul z P) := by
    have e : ∀ {x y : Nat}, wordsVal s₁.mem base x K.M.n = wordsVal s.mem base y K.M.n →
        tmv C K.M.n base s₁ x = tmv C K.M.n base s y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e ex₁, e ey₁, e ez₁]; exact hI.rep
  refine WP.seq (WP.mono (genAdd_ok hL hC hV.unit b3 hb hbm hpn hs₁ hM₁
      (fun x hx => by rw [hro x hx]; exact hF.ro_lt x hx)
      (by show toM _ _ _ = _; rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact haS)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        · rw [ex₁]; exact hI.lt _ (by simp)
        · rw [ey₁]; exact hI.lt _ (by simp)
        · rw [ez₁]; exact hI.lt _ (by simp))
      (hC.onCurve_zmul hP z) (hC.onCurve_zmul hP z) hRA hRE hf hnc)
    fun s₄ ⟨hs₄, K₄, U₄, hM₄, hAE₄, hD₄, hR₄⟩ => ?_)
  rw [hC.add_zmul hP, ← Int.two_mul] at hR₄
  refine WP.mono_syms (copyPt_ok hs₄ (n := K.M.n) (o := K.A) (a := K.D) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₅ ⟨ex₅, ey₅, ez₅, k₅, O₅⟩ sy₅ => ?_
  intro hsy
  obtain U₅ : Unch base (combW K.toComb) s₄.mem s₅.mem := O₅.mono (combSelW_A_sub (K := K.toComb))
  obtain U : Unch base (combW K.toComb) s.mem s₅.mem := (U₁.trans (U₄.trans U₅)).mono fun w hw => by
    simp only [List.mem_append] at hw; rcases hw with h | h | h <;> exact h
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  refine ⟨hs₄.of_keepRegs k₅ (by decide), by rw [k₅.gpr _ (by decide), K₄.gpr _ (rbx_not_clob _),
      k₁.gpr _ (by decide), hI.rbx], ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hsy]; exact hI.tsym⟩
  · have c₁ : KeepRegs (powClob K.M.n) s s₁ := k₁.mono fun r hr => clob_powClob _ (by
      simp only [List.mem_singleton] at hr; subst hr; simp [clob])
    obtain c₄ : KeepRegs (powClob K.M.n) s₁ s₄ := K₄.mono clob_powClob
    obtain c₅ : KeepRegs (powClob K.M.n) s₄ s₅ := k₅.mono fun r hr => clob_powClob _ (by
      simp only [List.mem_singleton] at hr; subst hr; simp [clob])
    exact hI.keep.trans (c₁.trans (c₄.trans c₅))
  · exact (hI.unch.trans U).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  · exact hI.mod.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₅]; exact hD₄ _ (by simp)
    · rw [ey₅]; exact hD₄ _ (by simp)
    · rw [ez₅]; exact hD₄ _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal s₅.mem base x K.M.n = wordsVal s₄.mem base y K.M.n →
        tmv C K.M.n base s₅ x = tmv C K.M.n base s₄ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e ex₅, e ey₅, e ez₅]
    exact hR₄
  · intro t ht
    rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
    exact hI.bits t ht
  · exact TblMem.of_unch hI.tbl (by rw [k₅.rd, k₅.wr, K₄.rd, K₄.wr, k₁.rd, k₁.wr]) U
      (fun w hw => tcombW_size hL hI.mod w (List.mem_append_left _ hw)) hF.out


/-- A round's combs from `n` down: their digits added to `A`. -/
theorem roundLoop_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HVals K C P nc st tbl)
    (b3 : Nat) (hb : b3 < C.p) (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    (haS : tmv C K.M.n base s₀ K.S.a = Fin.ofNat C.p C.a) {fn : String} (hf : K.M.fn = none)
    (hnc : Mont.callOf K.M = none) {z₀ : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc) {s : State}
    (hI : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s
      (z₀ + hPartT B K.w st nc i n) n) :
    WP isa (.loop (K.stepH st i b3 (some fn)).inline .ne) s fun s' =>
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s'
        (z₀ + hRound B K.w st nc i) 0 :=
  countLoop_ok (Inv := fun j s => HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s
      (z₀ + hPartT B K.w st nc i j) j) (n := n)
    (fun j s h1 h2 I => WP.mono (stepH_ok hL hC hV b3 hb hbm hpn hF hJ hws hi h10 haS hf hnc h1
      (Nat.le_trans h2 hnn) I) fun s' ⟨I', z'⟩ => by
        refine ⟨?_, z'⟩
        have e : z₀ + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i = z₀ + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s I => by rw [hPartT_zero] at I; exact I) hn1 hI

/-- The rounds `i - 1` down to `0`, each after a doubling: from `A = [hHi i]P`,
`A = [hHi 0]P`. -/
theorem roundsH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HVals K C P nc st tbl)
    (b3 : Nat) (hb : b3 < C.p) (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (h10 : K.M.n ≤ 10) (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31)
    (haS : tmv C K.M.n base s₀ K.S.a = Fin.ofNat C.p C.a) {fn : String} (hf : K.M.fn = none)
    (hnc : Mont.callOf K.M = none) :
    ∀ i, i < st → ∀ {j : Nat} {s : State},
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s (hHi B K.w st nc i) j →
      WP isa (K.roundsH st b3 (some fn) i).inline s fun s' => ∃ j',
        HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' (hHi B K.w st nc 0) j'
  | 0, _, j, s, hI => WP.block_nil ⟨j, hI⟩
  | i + 1, hi, j, s, hI => by
    obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
    show WP isa (.seq (K.dblH b3 (some fn)).inline (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))])
      (.seq (.loop (K.stepH st i b3 (some fn)).inline .ne) (K.roundsH st b3 (some fn) i).inline))) s _
    rw [hJd]
    refine WP.seq (WP.mono (dblH_ok hL hC hV b3 hb hbm hpn hF haS hf hnc hI) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (I₁.movRbx hnc31) fun s₂ I₂ => ?_)
    obtain I₂' : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₂
        (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i nc) nc := by
      rw [hPartT_top, Int.add_zero]; exact I₂
    refine WP.seq (WP.mono (roundLoop_ok hL hC hV b3 hb hbm hpn hF hJ hws (by omega_using [hi]) h10 haS hf hnc
      hnc1 (Nat.le_refl _) I₂') fun s₃ I₃ => ?_)
    rw [show 2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i = hHi B K.w st nc i by
      rw [hHi_step (r := i) (by omega_using [hi])]; omega_using []] at I₃
    exact roundsH_ok hL hC hV b3 hb hbm hpn hF hJ hws h10 hnc1 hnc31 haS hf hnc i (by omega_using [hi]) I₃

/-- `[hHi 0]P` into `A` by the signed comb (`combH`), from the bits of `B`
at `K.bits` (`w J` of them), with `a R mod p` in `S.a` and
`b3 = 3 b R mod p`; only `powClob` and `tcombW` change. -/
theorem combH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HVals K C P nc st tbl)
    (b3 : Nat) (hb : b3 < C.p) (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hkb : K.kbytes = K.w * K.J) (hws : K.w * st < 2 ^ 31) (h10 : K.M.n ≤ 10)
    (hst : 1 ≤ st) (hnc2 : 2 ≤ nc) (hnc31 : nc < 2 ^ 31)
    (haS : tmv C K.M.n base s K.S.a = Fin.ofNat C.p C.a) {fn : String} (hf : K.M.fn = none)
    (hnc : Mont.callOf K.M = none) :
    WP isa (K.combH st b3 (some fn)).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P) := by
  have hn := hs.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hst])
  refine WP.of_syms ?_
  show WP isa (.seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st - 1)))] ++ K.hdigit st (st - 1)))
    (.seq K.selectL (.seq (.block (K.hnegY st (st - 1) ++ copyPt K.M.n K.A K.E))
    (.seq (.loop (K.stepH st (st - 1) b3 (some fn)).inline .ne) (K.roundsH st b3 (some fn) (st - 1)).inline)))) s _
  rw [hJd]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s (v := nc - 1) (by omega_using [hnc31])) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hF.bits t (by rw [hkb]; exact ht)
  obtain hTM₁ : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hF.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentry_ok hL hC hV hpn hs₁ (by rw [hm₁]; exact hM) hJ hws (i := st - 1) (by omega_using [hst])
      (c := nc - 1) (by omega_using [hnc2]) b₁ hbits₁ (by rw [hm₁]; exact hF.zero) (by rw [sy₁]; exact hF.tsym)
      hTM₁ h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => ?_)
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_
  refine WP.mono_syms (copyPt_ok E₃.scr (n := K.M.n) (o := K.A) (a := K.E) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₄ ⟨ex₄, ey₄, ez₄, k₄, O₄⟩ sy₄ => ?_
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U : Unch base (combW K.toComb) s.mem s₄.mem := by
    rw [← hm₁]
    exact (E₃.unch.mono hEW).trans (O₄.mono (combSelW_A_sub (K := K.toComb))) |>.mono fun w hw => by
      rcases List.mem_append.mp hw with h | h <;> exact h
  obtain hmoW := tcombW_mo hL hM
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hs₄ := E₃.scr.of_keepRegs k₄ (by decide)
  obtain I₄ : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s s₄
      (2 * hHi B K.w st nc (st - 1 + 1) + hPartT B K.w st nc (st - 1) (nc - 1)) (nc - 1) := by
    rw [Nat.sub_add_cancel hst, hHi_top, Int.mul_zero, Int.zero_add,
      hPartT_step (by omega_using [hnc2]) (Nat.le_refl _), hPartT_top, Int.add_zero,
      show nc - 1 = nc - 1 from rfl]
    refine ⟨hs₄, by rw [k₄.gpr _ (by decide), E₃.keep.gpr _ (rbx_not_clob _), b₁], ?_,
      (Unch.mono U fun w hw => List.mem_append_left _ hw), hM.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn,
      fun x hx => ?_, ?_, fun t ht => ?_, ?_, by rw [sy₄, sy₃, sy₂, sy₂', sy₁]; exact hF.tsym⟩
    · have c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
      exact c₁.trans ((E₃.keep.mono clob_powClob).trans (k₄.mono fun r hr => clob_powClob _ (by
        simp only [List.mem_singleton] at hr; subst hr; simp [clob])))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [ex₄]; exact E₃.lt _ (by simp)
      · rw [ey₄]; exact E₃.lt _ (by simp)
      · rw [ez₄]; exact E₃.lt _ (by simp)
    · have e : ∀ {x y : Nat}, wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base y K.M.n →
          tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
      rw [e ex₄, e ey₄, e ez₄]
      exact E₃.rep
    · rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
      exact hF.bits t (by rw [hkb]; exact ht)
    · exact TblMem.of_unch hF.tbl (by rw [k₄.rd, k₄.wr, E₃.keep.rd, E₃.keep.wr, k₁.2.2.1, k₁.2.2.2]) U
        (fun w hw => tcombW_size hL hM w (List.mem_append_left _ hw)) hF.out
  refine WP.seq (WP.mono (roundLoop_ok hL hC hV b3 hb hbm hpn hF hJ hws (by omega_using [hst]) h10 haS hf hnc
    (by omega_using [hnc2]) (by omega_using []) I₄) fun s₅ I₅ => ?_)
  rw [show 2 * hHi B K.w st nc (st - 1 + 1) + hRound B K.w st nc (st - 1) = hHi B K.w st nc (st - 1) by
    rw [hHi_step (r := st - 1) (by omega_using [hst])]; omega_using []] at I₅
  exact WP.mono (roundsH_ok hL hC hV b3 hb hbm hpn hF hJ hws h10 (by omega_using [hnc2]) hnc31 haS hf hnc
    (st - 1) (by omega_using [hst]) I₅) fun s' ⟨_, I'⟩ _ => ⟨I'.keep, I'.unch, I'.mod, I'.lt, I'.rep⟩

end VG.Proof.Weierstrass.X86_64

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

/-- The signed comb of `d` (its `w` teeth and its tables, over `P`, with
`2 P = G`), of `s` rounds: the numbers of its configuration, checked for the
curve. -/
structure HCombOk (c : Cfg) (d : CombData) (s : Nat) (P : Point c.C) : Prop where
  hamb : HambOk c.C P (c.hcombNc d s) d.w s d.tbl
  w : 1 ≤ d.w ∧ d.w < 9
  st : 1 ≤ s
  nc : 2 ≤ c.hcombNc d s ∧ c.hcombNc d s < 2 ^ 31
  ws : d.w * s < 2 ^ 31
  /-- The bits fit the `n + 1` words of `k + c₀`. -/
  N : c.hcombN d s ≤ 64 * c.n + 64
  /-- The comb's last digit reads below the temporary area. -/
  J : 4 * (s * c.hcombNc d s) ≤ 64 * c.n + 8
  n_le : c.C.n ≤ 2 ^ c.hcombN d s
  n8 : c.n ≤ 8

theorem hcombN_eq (d : CombData) (s : Nat) : (c.combCfgG d s).kbytes = (c.combCfgG d s).w * (c.combCfgG d s).J := by
  show c.hcombN d s = d.w * (s * c.hcombNc d s)
  rw [Cfg.hcombN, Nat.mul_assoc]

theorem hzw_eq (d : CombData) (s : Nat) : (c.combCfgG d s).zw = 0 := by
  unfold TCombCfg.zw; rw [← hcombN_eq, Nat.sub_self]

theorem combSlotsH_eq (c : Cfg) (d : CombData) (s : Nat) : combSlots (c.combCfgG d s).toComb = [AP, EM, ZERO, RX, RY,
    RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

/-- The temporary area, for fewer than nine words, is apart from the table of
`k + c₀`'s bits (`64 (n + 1)` bytes from `bitsAt n 0`). -/
theorem tmp_apart_hbits (c : Cfg) (h9 : c.n ≠ 9) :
    c.sl TMP + 8 * c.n ≤ bitsAt c.n 0 ∨ bitsAt c.n 0 + (64 * c.n + 64) ≤ c.sl TMP := by
  rw [bitsAt_eq, sl_eq']
  by_cases h6 : c.n = 6
  · right; rw [ix_tmp6 c h6, h6]; decide
  · left; rw [ix_of_ne c (.inr fun h => h.elim h9 h6)]; unfold TMP; omega_arith

theorem combLayH {d : CombData} {s : Nat} {P : Point c.C} (hc : BaseCfgOk c) (hd : HCombOk c d s P) :
    CombLay (c.combCfgG d s).toComb size := by
  have hn := hc.n0
  have h7 := hc.n10
  obtain hJ : (c.combCfgG d s).toComb.J = s * c.hcombNc d s := by rw [TCombCfg.toComb_J]; rfl
  have hJ4 := hd.J
  obtain hJ1 : 1 ≤ s * c.hcombNc d s := Nat.mul_pos hd.st (by have := hd.nc.1; omega_arith)
  obtain h9 : c.n ≠ 9 := by have := hd.n8; omega_arith
  refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [AP, EM, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by decide), ⟨by rw [hJ]; omega_arith, by rw [hJ]; omega_arith⟩, ?_, ?_, ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide)
  · exact map_sl_disj hn (l₁ := [AP, EM, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide)
  · rw [hJ]; show bitsAt c.n 0 + 4 * (s * c.hcombNc d s) ≤ 8192; rw [bitsAt_eq]; omega_arith
  · show bitsAt c.n 0 + 3 < 4096; rw [bitsAt_eq]; omega_arith
  · intro w hw
    rw [show combW (c.combCfgG d s).toComb = combW (c.combCfg d).toComb from rfl, combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    obtain hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
      decide
    by_cases hT : i = TMP
    · subst hT; rw [hJ, show (c.combCfgG d s).toComb.bits = bitsAt c.n 0 from rfl]
      rcases tmp_apart_hbits c h9 with h | h
      · exact Or.inr h
      · exact Or.inl (by dsimp only; omega_arith)
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))

theorem tcombLayH {d : CombData} {s : Nat} {P : Point c.C} (hc : BaseCfgOk c) (hd : HCombOk c d s P) :
    TCombLay (c.combCfgG d s) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hN := hd.N
  have hw := hd.w
  obtain h9 : c.n ≠ 9 := by have := hd.n8; omega_arith
  have hk : (c.combCfgG d s).kbytes = c.hcombN d s := rfl
  have hbits : (c.combCfgG d s).bits = bitsAt c.n 0 := rfl
  have hz := hzw_eq (c := c) d s
  refine ⟨combLayH hc hd, hw, Nat.le_of_eq (hcombN_eq d s), ?_, ?_, ?_, ⟨hn, by show c.n ≤ 14; omega_arith⟩, ?_, ?_⟩
  · show bitsAt c.n 0 + c.hcombN d s + 8 * (c.combCfgG d s).zw ≤ 8192
    rw [hz, bitsAt_eq]; omega_arith
  · intro w hw
    rw [show combW (c.combCfgG d s).toComb = combW (c.combCfg d).toComb from rfl, combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [hbits, hk, hz]
    obtain hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
      decide
    by_cases hT : i = TMP
    · subst hT
      rcases tmp_apart_hbits c h9 with h | h
      · exact Or.inr (by dsimp only; omega_arith)
      · exact Or.inl (by dsimp only; omega_arith)
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))
  · intro x hx
    rw [hbits, hk]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [combSlotsH_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have : ∀ i ∈ [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        i < 45 := by decide
      exact Or.inr (sl_below_bits c (this i hi) 0 _ (.inl fun h => by subst h; exact absurd hi (by decide)))
  · show c.sl 21 = c.sl 20 + 8 * c.n
    simp (disch := sl_ne) only [sl_eq]; rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (d.w - 1) < 2 ^ 31
    have : 2 ^ (d.w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_arith)
    have : 16 * c.n * 2 ^ (d.w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_arith) this
    omega_arith

/-- The comb's constants. -/
theorem hValsG {d : CombData} {s : Nat} {P : Point c.C} (hc : BaseCfgOk c) (hd : HCombOk c d s P) :
    HVals (c.combCfgG d s) c.C P (c.hcombNc d s) s d.tbl where
  hamb := hd.hamb
  unit := unitMod_pow_two hc.p_odd _
  one_lt := mont_lt hc 1
  one := by
    show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
    rw [toM_cmont hc]; rfl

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

theorem tcombWH_eq (c : Cfg) (d : CombData) (s : Nat) : tcombW (c.combCfgG d s) = slW c [RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + c.hcombN d s, 8 * (c.combCfgG d s).zw)] := rfl

/-- `R = [k]G` by the signed comb, for `k` in slot `src`: `k + c₀` and its
bits (`hPrep`), then `b R mod p` in `EM` and the comb (`gMulG d s`), with its
tables where it reads them. -/
theorem gMulH_ok' (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st : Nat} {P : Point c.C}
    (hd : HCombOk c d st P) {base : Addr} {g : Reg → BitVec 64}
    {s : State} (hs : Scr s base size) (F : Fixed c base g s.mem) {src : Nat} (hsrc : src < 45)
    (hsT : src ≠ TMP) (hTM : TblMem s (s.syms d.tsym) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hnc : Mont.callOf c.MP' = none) :
    WP isa ((.seq (c.hPrep d st (c.sl src)) (c.gMulG d st) : Prog isa)).inline s fun s' =>
      KeepRegs (powClob c.n) s s' ∧ Unch base (hW c) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (sv c base s src < c.C.n → Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s src) (G c.C))) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have hN := hd.N
  have h8 := hd.n8
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hWK : c.sl WK = 64 + 8 * c.n * 71 := sl_eq c WK
  obtain hEM : c.sl EM = 64 + 8 * c.n * 40 := sl_eq c EM
  obtain hsrcle := sl_le c h7 hsrc
  obtain hsrcWK := sl_lt c (show src < WK by unfold WK; omega_arith) (.inl hsT)
  have hb0 := bitsAt_eq c 0
  obtain hk := wordsVal_lt s.mem base (c.sl src) c.n
  obtain hXle : 2 ^ c.hcombN d st ≤ 2 ^ (64 * c.n) * 2 ^ 64 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  obtain hP1 : 2 ^ (64 * (c.n + 1)) = 2 ^ (64 * c.n) * 2 ^ 64 := by rw [← Nat.pow_add, Nat.mul_succ]
  have hc0d : c.hcombC0 d st = (2 ^ c.hcombN d st - 1 - c.C.n) / 2 := rfl
  obtain hsum : wordsVal s.mem base (c.sl src) c.n + c.hcombC0 d st < 2 ^ (64 * (c.n + 1)) := by
    rw [hP1, hc0d]; omega_arith
  show WP isa (.seq (.seq (.block (WinCfg.addConst c.n (c.sl src) c.winK (c.hcombC0 d st)))
    (bits c.winK (bitsAt c.n 0) (8 * (c.n + 1)))) (c.gMulG d st).inline) s _
  -- `k + c₀` at `WK`.
  refine WP.seq (WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl src) (dst := c.sl WK)
    (c := c.hcombC0 d st) h0 hsrcle (by omega_arith) (Or.inl hsrcWK) (by omega_arith) hsum)
    fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_))
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  -- Its bits at `bitsAt n 0`.
  refine WP.mono_syms (bits_ok hs₁ (n := c.n + 1) (src := c.sl WK) (dst := bitsAt c.n 0) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (Or.inr (by omega_arith))) fun s₂ ⟨b₂, k₂, O₂⟩ sy₂ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [e₁] at b₂
  obtain U₂ : Unch base [(c.sl WK, 8 * (c.n + 1)), (bitsAt c.n 0, 64 * (c.n + 1))] s.mem s₂.mem :=
    O₁.unch.trans O₂.unch
  obtain F₂ := F.unch h7 hn (W := [(c.sl WK, 8 * (c.n + 1)), (bitsAt c.n 0, 64 * (c.n + 1))]) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (i := 12) (j := WK) (by decide)))
    · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (by decide) 0 _))) U₂
  obtain hTM₂ : TblMem s₂ (s.syms d.tsym) (c.combWords d) :=
    hTM.of_unch (by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]) U₂ (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_arith) hout
  -- `b R mod p` in `EM`.
  unfold Cfg.gMulG
  refine WP.seq (WP.mono_syms (setConst_ok hs₂ (n := c.n) (o := c.sl EM) (x := c.mont c.C.b)
    (sl_le c h7 (by decide)) (by have := hc.p_lt; have := hmont c.C.b; omega_arith))
    fun s₃ ⟨e₃, k₃, O₃⟩ sy₃ => ?_)
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain hmp₃ : wordsVal s₃.mem base (c.sl MP) c.n = c.C.p :=
    (sv_unch O₃.unch h7 hn (i := MP) (by decide) (apart_slW (l := [EM]) (by decide))).trans F₂.mp
  obtain hz₃ : wordsVal s₃.mem base (c.sl ZERO) c.n = 0 :=
    (sv_unch O₃.unch h7 hn (i := ZERO) (by decide) (apart_slW (l := [EM]) (by decide))).trans F₂.zero
  obtain hap₃ : wordsVal s₃.mem base (c.sl AP) c.n = c.mont c.C.a :=
    (sv_unch O₃.unch h7 hn (i := AP) (by decide) (apart_slW (l := [EM]) (by decide))).trans F₂.ap
  obtain hTM₃ : TblMem s₃ (s.syms d.tsym) (c.combWords d) :=
    hTM₂.of_unch (by rw [k₃.rd, k₃.wr]) O₃.unch (fun w hw => by
      rw [List.mem_singleton.mp hw]; exact sl_le c h7 (by decide)) hout
  -- The comb, from the bits of `B = (k + c₀) mod 2^N`.
  obtain hF : TCombFixed (c.combCfgG d st) c.C base size s₃
      ((wordsVal s.mem base (c.sl src) c.n + c.hcombC0 d st) % 2 ^ c.hcombN d st) (s.syms d.tsym)
      (tcombWords (c.combCfgG d st).M.n (2 ^ (64 * (c.combCfgG d st).M.n)) c.C.p d.tbl) := by
    refine ⟨?_, fun x hx => ?_, hz₃, fun t ht => ?_, Nat.mod_lt _ (Nat.two_pow_pos _),
      by rw [sy₃, sy₂, sy₁]; rfl, hTM₃, hout⟩
    · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₃.mem _ (c.sl EM) c.n) = _
      rw [e₃]; exact toM_cmont hc _
    · simp only [combRo, TCombCfg.toComb, Cfg.combCfgG, Cfg.combCfg, Cfg.rcbSlots, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt_of_eq_of_lt hap₃ (hmont _)
      · exact lt_of_eq_of_lt e₃ (hmont _)
      · exact lt_of_eq_of_lt hz₃ (by omega_arith)
    · change t < c.hcombN d st at ht
      change s₃.mem (off base (bitsAt c.n 0 + t)) = _
      rw [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and,
        O₃.unch.byte (fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega_arith) (by omega_arith)]
      exact b₂ t (by omega_arith)
  obtain haS : tmv c.C (c.combCfgG d st).M.n base s₃ (c.combCfgG d st).S.a = Fin.ofNat c.C.p c.C.a := by
    show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₃.mem _ (c.sl AP) c.n) = _
    rw [hap₃]; exact toM_cmont hc _
  refine WP.mono (combH_ok (tcombLayH hc hd) hC (hValsG hc hd) (c.mont (3 * c.C.b)) (hmont _) (toM_cmont hc _)
      hc.p_lt hs₃ (modP_of hc hmp₃) hF rfl (hcombN_eq d st) hd.ws (show c.n ≤ 10 by omega_arith) hd.st hd.nc.1
      hd.nc.2 haS hc.mp_fn hnc)
    fun s' ⟨K', U', M', L', R'⟩ => ⟨?_, ?_, M', L', fun hlt => ?_⟩
  · obtain c₁ : ∀ r ∈ [Reg.rax, .r8], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [powClob, clob]
      · exact mem_powClob_of_clob (r8_mem_clob _)
    obtain c₂ : ∀ r ∈ [Reg.rax, .rdx, .rbx], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]
    exact (((k₁.mono c₁).trans (k₂.mono c₂)).trans
      (k₃.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp [powClob, clob])).trans K'
  · rw [tcombWH_eq, hzw_eq] at U'
    refine Unch.cover (U₂.trans (O₃.unch.trans U')) fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl | hw | rfl
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
        Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), Nat.le_refl _, by dsimp only; omega_arith⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n))
        (show EM ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] by decide)),
        Nat.le_refl _, Nat.le_refl _⟩
    · have sub : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
          i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] := by decide
      exact ⟨w, List.mem_append_left _ (List.map_subset _ sub hw), Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), by dsimp only; omega_arith,
        by dsimp only; omega_arith⟩
  · obtain hN1 : 1 ≤ c.hcombN d st := by
      have := hd.nc.1; have := hd.w.1; have := hd.st
      unfold Cfg.hcombN; exact Nat.mul_pos (Nat.mul_pos (by omega_arith) (by omega_arith)) (by omega_arith)
    obtain eN : c.hcombNc d st * (c.combCfgG d st).w * st = c.hcombN d st :=
      mul3 (c.hcombNc d st) d.w st
    rw [hHi_zero, eN, Nat.mod_mod, hc0d,
      hamb_final hC hd.hamb.onP hd.hamb.dbl hd.hamb.ord hlt hd.n_le hN1 hc.n_odd] at R'
    exact R'

/-- `[k]G` by the signed comb, for the signature: a `GMul` that makes the
table of bits itself. -/
theorem gMulH_gMul (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st : Nat} {P : Point c.C}
    (hd : HCombOk c d st P) (hcd : c.gtab = some d) (hnc : Mont.callOf c.MP' = none) :
    GMul c true ((.seq (c.hPrep d st (c.sl K)) (c.gMulG d st) : Prog isa)).inline (hW c) :=
  ⟨fixedOk_hW, apart_hW4, fun hp s hS => by
    obtain ⟨hTM, hout⟩ := tbl_of_gtab hcd hp hS.rd hS.unch
    rw [← hS.syms] at hTM hout
    exact WP.mono (gMulH_ok' hc hC hd hS.scr hS.fixed (src := K) (by decide) (by decide) hTM hout hnc)
      fun s' ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', fun _ h => by
        rw [← hS.k]; exact R' (by rw [hS.k]; exact h)⟩⟩

theorem signG_inline (c : Cfg) (gm : Prog isa) : (c.signGW gm).inline = .seq (.block c.setup) (.seq (c.kBitsIf true)
    (.seq gm.inline (.seq c.pPow.inline (.seq c.middle.inline (.seq c.nPow.inline c.scalar.inline))))) := by
  show Code.seq _ (Code.seq (c.kBitsIf true).inline (Code.seq _
    (Code.seq c.pPow.inline (Code.seq c.middle.inline (Code.seq c.nPow.inline c.scalar.inline))))) = _
  rw [kBitsIf_inline]
  rfl

/-- `sign_ok` for `signGW` with `[k]G` by the signed comb of `d`. -/
theorem signG_ok (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st : Nat} {P : Point c.C}
    (hd : HCombOk c d st P) (hcd : c.gtab = some d) {s₀ : State} (hp : Pre c s₀)
    (hnc : Mont.callOf c.MP' = none) :
    WP isa (c.signGW (.seq (c.hPrep d st (c.sl K)) (c.gMulG d st))).inline s₀ fun s' =>
      (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ SignPost c s₀ s' := by
  rw [signG_inline]
  exact stage₁ hc (Or.inr (Or.inr rfl)) hp.setup fun _ S₁ => stage₂ hc (gMulH_gMul hc hC hd hcd hnc) hp rfl S₁ fun _ S₂ =>
    stage₃ hc S₂ fun _ S₃ => stage₄ hc hC hp rfl S₃

end VG.Proof.Ecdsa.X86_64
