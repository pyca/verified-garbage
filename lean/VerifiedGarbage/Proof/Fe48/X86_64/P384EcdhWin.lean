module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384EcdhWin
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhConst
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombLay
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
public import VerifiedGarbage.Proof.Fe48.X86_64.Slots
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Mont.X86_64.Csub
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.P256.X86_64.Ifma.Sym
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ESym
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddState
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Plane
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Win
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainMath
public import VerifiedGarbage.Proof.Weierstrass.PlaneOdd
public import VerifiedGarbage.Proof.Weierstrass.Plane
import VerifiedGarbage.Proof.Weierstrass.Comb
import VerifiedGarbage.Proof.Weierstrass.Booth

/-!
# P-384 on x86-64 with AVX512_IFMA: the comb's shared parts

What the six-base comb's proofs (`P384C6*.lean`) share: the static `VG_P384_ECDH_IFMA` at `r10` (`ConstsAt`) and the
working space's context (`ctxF`), the set-up of the constants and the opmasks, elements kept in slots, the window's
configuration (`KW`), and the plane's states of a point of order `n` (`plane_part`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384EcdhWin

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384EcdhWin
open VG.Proof.Mont.X86_64 (Scr KeepRegs)
open VG.Proof.Weierstrass.X86_64 (TblMem)

deriving instance DecidableEq for EntS

/-! ## The constants' static -/

/-- The static of the products' constants: in memory, readable, and apart from the working space. -/
structure ConstsAt (base T : Addr) (s : State) : Prop where
  sym : s.syms constsName = T
  mem : TblMem s T constsWords
  nowrap : T.toNat + 8 * constsWords.length ≤ 2 ^ 64
  far : Region.Disjoint ⟨T, 8 * constsWords.length⟩ ⟨base, 8192⟩

/-- The whole working space, written. -/
def parF : Par := { parC with zs := [(0, 8192)] }

theorem constsWords_length : constsWords.length = kwLitP.length + 32 + 60 := by
  rw [constsWords, List.length_append, List.length_append, List.length_map, selWords, List.length_map,
    List.length_range, List.length_map, show VG.Impl.Fe48.X86_64.P384N.zWords.length = 60 by decide +kernel]
  exact congrArg (· + 32 + 60) (congrArg List.length kwLitP_eq.symm)

theorem parF_cst : parF.cst = kwLitP := rfl

theorem constsWords_small : constsWords.length < 2 ^ 32 := by rw [constsWords_length]; decide +kernel

theorem constsWords_getD {i : Nat} (hi : i < kwLitP.length) :
    constsWords.getD i 0 = BitVec.ofNat 64 (kwLitP.getD i 0) := by
  rw [constsWords, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_map, ← kwLitP_eq]; exact hi), kwLitP_eq, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases (VG.Impl.Fe48.X86_64.P384Plane.kwordsP)[i]? <;> rfl

/-- Ranges in two disjoint regions are separate. -/
theorem sep_far {T base : Addr} {L : Nat} (hT : T.toNat + L ≤ 2 ^ 64) (hb : base.toNat + 8192 ≤ 2 ^ 64)
    (hd : Region.Disjoint ⟨T, L⟩ ⟨base, 8192⟩) {d e k : Nat} (hdl : d + 32 ≤ L) (hek : e + k ≤ 8192) :
    Mem.Sep (T + BitVec.ofNat 64 d) 32 (base + BitVec.ofNat 64 e) k := by
  intro x h₁ h₂
  rw [Offset.lt_iff x T (by omega)] at h₁
  rw [Offset.lt_iff x base (by omega)] at h₂
  exact hd x (show (x - T).toNat + 1 ≤ L by omega) (show (x - base).toNat + 1 ≤ 8192 by omega)

/-- The context of every vector phase, from the working space and the static at `r10`. -/
theorem ctxF {base T : Addr} {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = T) (hC : ConstsAt base T s) :
    Ctx parF s where
  win d hd := by
    have hd : d + 32 ≤ 8192 := hd
    rw [hs.rdi]; exact hs.wr.inRegions (Offset.contains_base _ hd (by omega))
  small := by decide
  rd b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  sep b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  crd d hd := by
    rw [parF_cst] at hd
    replace hd : d + 32 ≤ 8 * constsWords.length := by rw [constsWords_length]; omega
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10]
    exact CallLay.inRegions_sub hC.mem.rd hd (by have := constsWords_small; omega)
  csep d hd z hz := by
    rw [parF_cst] at hd
    replace hd : d + 32 ≤ 8 * constsWords.length := by rw [constsWords_length]; omega
    simp only [parF, List.mem_singleton] at hz
    subst hz
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + _) 8192
    rw [h10, hs.rdi]
    exact sep_far hC.nowrap hs.nowrap hC.far hd (by decide)
  cst i hi := by
    rw [parF_cst] at hi ⊢
    show s.mem.readW (s.gpr .r10 + _) 64 = _
    rw [h10, hC.mem.val i (by rw [constsWords_length]; omega), constsWords_getD hi]
  cb := by decide

/-! ## The set-up: constants and masks -/

open VG.Impl.Fe48.X86_64.P384Ecdh (cLo cHi entryP loW hiW)
open VG.Proof.Fe48.X86_64.P384Ecdh (hdS_words lo_bias lo_ri lo_one hi_bias hi_one entryP_ok eWP)
open VG.Proof.Weierstrass.X86_64 (constSteps_ok setConst_eq)
open VG.Proof.Mont (wordsVal)

theorem kOk_nil (s : State) : KOk [] s := fun _ _ h => by simp only [kmOf, reduceCtorEq] at h

theorem kOk_fix {s : State} (h : KOk [(.k5, 8), (.k4, 4), (.k3, 2), (.k2, 1)] s) : KOk kFix s := fun k m e =>
  h k m (by cases k <;> simp only [kmOf, kFix, reduceCtorEq, ↓reduceIte] at e ⊢ <;> exact e)

/-- The fixed masks. -/
theorem kInit_ok (s : State) :
    WP isa (.block VG.Impl.Fe48.X86_64.LanesK.kInit) s fun u => Lt s u ∧ (∀ r, r ≠ .rax → u.gpr r = s.gpr r) ∧ KOk kFix u := by
  unfold VG.Impl.Fe48.X86_64.LanesK.kInit
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine setK_step (by decide) (by decide) (kOk_nil s) fun u₁ l₁ g₁ _ k₁ => ?_
  rw [WP.block_append_iff]
  refine setK_step (by decide) (by decide) k₁ fun u₂ l₂ g₂ _ k₂ => ?_
  rw [WP.block_append_iff]
  refine setK_step (by decide) (by decide) k₂ fun u₃ l₃ g₃ _ k₃ => ?_
  refine setK_step (by decide) (by decide) k₃ fun u₄ l₄ g₄ _ k₄ => ?_
  exact ⟨((l₁.trans l₂).trans l₃).trans l₄, fun r hr => ((g₄ r hr).trans (g₃ r hr)).trans ((g₂ r hr).trans (g₁ r hr)),
    kOk_fix k₄⟩

/-- `cLo`: the bias in every lane of place 52, `2^-384` and 1 in lanes 2 and 3 of place 68. -/
theorem cLo_ok {base : Addr} {s : State} (hs : Scr s base 8192) :
    WP isa (.block cLo) s fun t => ((∀ k < 4, HdS U 0 8 t ⟨52, k, 8, -7⟩ (0 : Fin Spec.P384.p)) ∧
      HdS U 0 8 t ⟨68, 2, 1, 0⟩ (Fin.ofNat Spec.P384.p VG.Impl.Fe48.X86_64.P384.rInv) ∧
      HdS U 0 8 t ⟨68, 3, 1, 0⟩ (1 : Fin Spec.P384.p)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(640, 768)] s.mem t.mem := by
  rw [cLo, setConst_eq]
  refine WP.mono (constSteps_ok hs 96 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨⟨fun l hl => hdS_words hdi hw (q := 52) (i0 := 0) (by decide) (by decide) hl (by decide) (lo_bias l hl).1
      (lo_bias l hl).2,
    hdS_words hdi hw (q := 68) (i0 := 64) (by decide) (by decide) (by decide) (by decide) lo_ri.1 lo_ri.2,
    hdS_words hdi hw (q := 68) (i0 := 64) (by decide) (by decide) (by decide) (by decide) lo_one.1 lo_one.2⟩,
    k, O.unch⟩

/-- The constants survive writes to the working space. -/
theorem ConstsAt.unch {base T : Addr} {s t : State} (h : ConstsAt base T s) (hy : t.syms = s.syms)
    (hrd : t.rd ++ t.wr = s.rd ++ s.wr) {W : List (Nat × Nat)} (hU : VG.Proof.Weierstrass.Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) : ConstsAt base T t := by
  refine ⟨by rw [hy]; exact h.sym, h.mem.of_unch hrd hU hW fun i hi b hb => ?_, h.nowrap, h.far⟩
  have hn := h.nowrap
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc := Offset.contains_base T (d := 8 * i + b) (n := 1) (k := 8 * constsWords.length) (by omega) (by omega)
  have := h.far _ hc
  simp only [Region.Contains, Nat.not_le] at this
  simp only [Mont.ofs]
  omega

/-- The static's address in `r10`. -/
theorem pre_ok (s : State) : WP isa (.block [.leaSym .r10 constsName]) s fun t =>
    (t.gpr .r10 = s.syms constsName ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  xrun []
  all_goals rfl

theorem keepRegs_lt {s u : State} (l : Lt s u) (g : ∀ r, r ≠ .rax → u.gpr r = s.gpr r) : KeepRegs [.rax] s u := by
  obtain ⟨_, _, _, _, _, _, rfl, _⟩ := l
  exact ⟨fun r hr => g r fun e => hr (e ▸ List.mem_singleton_self _), rfl, rfl⟩

/-! ## Elements in slots -/

section
variable {m : Nat} [NeZero m]
open VG.Proof.Weierstrass (Unch)

/-- An element in slots, in a state with the same memory and `rdi`. -/
theorem hdS_slot {s t : State} (hm : t.mem = s.mem) (hd : t.gpr .rdi = s.gpr .rdi) {a : EntS} (ha : 32 ≤ a.b)
    {x : Fin m} (h : HdS U 0 8 s a x) : HdS U 0 8 t a x := by
  have e : ∀ j, pl 0 t (a.b + j) a.k = pl 0 s (a.b + j) a.k := fun j => by
    rw [pl_slot rfl (by omega), pl_slot rfl (by omega), hm, hd]
  exact ⟨fun j hj => by rw [e]; exact h.bd j hj, by simp only [e]; exact h.val⟩

/-- An element in a slot outside the parts written. -/
theorem hdS_unch {m : Nat} [NeZero m] {zs : List (Nat × Nat)} {s₀ s : State} {a : EntS} {x : Fin m}
    (hd : s.gpr .rdi = s₀.gpr .rdi) (hm : Unch (s₀.gpr .rdi) zs s₀.mem s.mem) (ha : Slot 0 8 zs a.ent)
    (H : HdS U 0 8 s₀ a x) : HdS U 0 8 s a x :=
  HdS.keep (P := parC) (zs := zs) (s₀ := s₀) (s := vm s₀ s) ⟨rfl, hm⟩ ha H |> fun h =>
    hdS_slot (s := vm s₀ s) (t := s) rfl (by rw [hd]; rfl) ha.1 h

end

theorem hdS_carry {m : Nat} [NeZero m] {base : Addr} {zs : List (Nat × Nat)} {s t : State} {a : EntS} {x : Fin m}
    (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) (hm : VG.Proof.Weierstrass.Unch base zs s.mem t.mem)
    (ha : Slot 0 8 zs a.ent) (H : HdS U 0 8 s a x) : HdS U 0 8 t a x :=
  hdS_unch (ht.trans hs.symm) (by rw [hs]; exact hm) ha H

/-- An element's lane after writes beside it. -/
theorem hdS_lane {m : Nat} [NeZero m] {s t : State} {base : Addr} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base)
    (ht : t.gpr .rdi = base) (hU : VG.Proof.Weierstrass.Unch base W s.mem t.mem) {a : EntS}
    (ha : 32 ≤ a.b ∧ 32 * (a.b - 32) + 8 * a.k + 264 ≤ 2 ^ 64)
    (hW : ∀ w ∈ W, ∀ j < 8, 32 * (a.b + j - 32) + 8 * a.k + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (a.b + j - 32) + 8 * a.k)
    {x : Fin m} (h : HdS U 0 8 s a x) : HdS U 0 8 t a x := by
  have e : ∀ j < 8, pl 0 t (a.b + j) a.k = pl 0 s (a.b + j) a.k := fun j hj => by
    rw [pl_slot hs (by omega), pl_slot ht (by omega), hU.word (fun w hw => hW w hw j hj) (by omega)]
  refine ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, ?_⟩
  rw [← h.val]
  exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-- What the set-up writes. -/
def setW : List (Nat × Nat) := [(640, 768), (3520, 512)] ++ eWP

theorem p_lt' : 2 ^ 384 - 2 ^ 130 < Spec.P384.p := by decide +kernel

theorem ln_ltU {base : Addr} {m : Mem} {l : Nat} (h : ∀ i < 8, (P384.lw base m l i).toNat ≤ 2 ^ 48 + 2 ^ 45) :
    P384.ln base m l < 2 * Spec.P384.p := by
  have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide)
  have := h 4 (by decide); have := h 5 (by decide); have := h 6 (by decide); have := h 7 (by decide)
  have := p_lt'
  unfold P384.ln
  omega

/-- A lane of place 126 as the exit leaves it: its number, below `2 p`, is the element. -/
theorem hdS_ln {s : State} {base : Addr} (hd : s.gpr .rdi = base) {l : Nat} {v : Fin Spec.P384.p}
    (h : HdS P384N.U 0 8 s ⟨126, l, 1, 0⟩ v) :
    P384.ln base s.mem l < 2 * Spec.P384.p ∧ Fin.ofNat Spec.P384.p (P384.ln base s.mem l) = v := by
  have e : ∀ i < 8, pl 0 s (126 + i) l = ((P384.lw base s.mem l i).toNat : Int) := fun i hi => by
    rw [pl_slot hd (by omega), show 32 * (126 + i - 32) + 8 * l = 3008 + 32 * i + 8 * l by omega]
    have hb := h.bd i hi
    dsimp only at hb
    rw [pl_slot hd (by omega), show 32 * (126 + i - 32) + 8 * l = 3008 + 32 * i + 8 * l by omega] at hb
    have hl := (Mont.word s.mem base (3008 + 32 * i + 8 * l)).isLt
    show _ = ((Mont.word s.mem base (3008 + 32 * i + 8 * l)).toNat : Int)
    rw [BitVec.toInt_eq_toNat_cond] at hb ⊢
    split <;> omega
  have hb : ∀ i < 8, (P384.lw base s.mem l i).toNat ≤ 2 ^ 48 + 2 ^ 45 := fun i hi => by
    have := (h.bd i hi).2
    dsimp only at this
    rw [e i hi] at this
    have u : ((P384N.U : Nat) : Int) = 2 ^ 48 + 2 ^ 45 := by decide
    rw [u] at this
    omega
  refine ⟨ln_ltU hb, ?_⟩
  rw [← h.val, ← P256.X86_64.Ifma.ofI_natCast, P384.ln_val (v := fun i => pl 0 s (126 + i) l) fun i hi => (e i hi).symm]

/-- Instructions of `setConst`. -/
def constI : Instr → Bool
  | .alu32 .. | .mov32 .. | .movImm64 .. | .store .. => true
  | _ => false

theorem exec_kregC {i : Instr} (hi : constI i = true) {s t : State} (h : exec i s = some t) : t.kreg = s.kreg := by
  cases i <;> simp only [constI, Bool.false_eq_true] at hi
  all_goals simp only [reduceExec, Option.map_eq_some_iff] at h
  all_goals first
    | (obtain ⟨v, -, rfl⟩ := h; rfl)
    | (simp only [Option.some.injEq] at h; subst h; rfl)
    | (unfold State.store64 at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h; rfl)
    | (unfold execAlu at h
       simp only [Option.bind_eq_some_iff] at h
       obtain ⟨b, -, h⟩ := h
       split at h <;> (try simp only [Option.map_eq_some_iff] at h) <;> obtain ⟨v, -, rfl⟩ := h <;> rfl)
    | (unfold execAlu32 at h
       simp only [Option.bind_eq_some_iff] at h
       obtain ⟨b, -, h⟩ := h
       split at h <;> (try simp only [Option.map_eq_some_iff, Option.some.injEq] at h) <;>
         first | (obtain ⟨v, -, rfl⟩ := h; rfl) | (subst h; rfl))

theorem execBlock_kregC : ∀ {is : List Instr}, is.all constI = true → ∀ {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → s'.kreg = s.kreg
  | [], _, _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | i :: is, hs, s, s', t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      rw [← he'.1, execBlock_kregC hs.2 h, exec_kregC hs.1 he]

theorem WP.kregC {is : List Instr} (hc : is.all constI = true) {s : State} {Q : State → Prop} (h : WP isa (.block is) s Q) :
    WP isa (.block is) s fun t => Q t ∧ t.kreg = s.kreg := by
  obtain ⟨t, s', e, q⟩ := h
  refine ⟨t, s', e, q, ?_⟩
  cases e with
  | block e => exact execBlock_kregC hc e

/-- The window's configuration. -/
abbrev KW : VG.Impl.Weierstrass.X86_64.JacWinCfg := Impl.Ecdh.X86_64.Cfg.jwinCfgO Impl.Ecdsa.X86_64.p384x

theorem kw_vals : KW.P.x = 1888 ∧ KW.P.y = 2128 ∧ KW.P.z = 304 ∧ KW.R.x = 736 ∧ KW.R.y = 784 ∧ KW.R.z = 832 ∧
    KW.bits = 3569 ∧ KW.M.n = 6 ∧ KW.M.tmp = 4048 ∧ KW.M.mo = 64 ∧ KW.J = 78 := by decide +kernel

/-- What the window writes, but the constants at `[384, 640)` it puts back. -/
def combV : List (Nat × Nat) := [(640, 960), (1664, 512), (2240, 5952)]

theorem curve_p : Spec.P384.curve.p = Spec.P384.p := by unfold Spec.P384.curve; rfl

theorem movq_ok (s : State) : WP isa (.block [.movqR .rsi .xmm10]) s fun t => t.mem = s.mem ∧ KeepRegs [.rsi] s t := by
  refine wpk _ ?_ rfl
  xrun []
  all_goals rfl

/-! ## The plane's states -/

section
variable {C : Spec.Weierstrass.Curve}
open VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P384Plane (PS entPS psV)
open VG.Proof.Fe48.X86_64.P384Chain (N381)

/-- A plane state as the tuple `(s, η, t, H)` of `Proof/Weierstrass/PlaneOdd.lean`. -/
def psT (S : PS C.p) : Fe C × Fe C × Fe C × Fe C := (S.s, S.eta, S.t, S.H)

theorem psT_dbls (S : PS C.p) : ∀ n, psT (S.dbls n) = planeIter n (psT S)
  | 0 => rfl
  | n + 1 => by rw [PS.dbls, planeIter, ← psT_dbls S n]; rfl


/-- A point of the large prime order `n`. -/
theorem gen_of (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : N381 ≤ C.n)
    (hno : C.n % 2 = 1) : Gen P where
  on := hP
  ne := hP0
  ord := hO
  small a k h0 hk h := by
    have h' : (C.n : Int) ∣ 2 ^ a * (k : Int) := by
      have := Int.natCast_dvd_natCast.mpr h
      rwa [Int.natCast_mul, Int.natCast_pow] at this
    have h'' : C.n ∣ k := Int.natCast_dvd_natCast.mp (dvd_of_dvd_two_pow hno a h')
    have := Nat.le_of_dvd h0 h''
    have : 24 < N381 := by decide
    omega

theorem psT_entPS (x y : Fe C) : psT (entPS x y) = planeEntry x y := by
  have f3 : (Fin.ofNat C.p 3 : Fe C) = 3 := rfl
  simp only [psT, entPS, planeEntry, fin2, f3, Prod.mk.injEq, true_and]
  grind

/-- Part `p`'s state: the entry's `96 p`-fold double is a plane state of `2^(96 p) P`. -/
theorem plane_part (hC : Law C) (ha : AM3 C) {P : Point C} (hG : Gen P) (n : Nat) :
    ∃ k, PlaneSt (chainAt P n) ((entPS (ptX P) (ptY P)).dbls n).s ((entPS (ptX P) (ptY P)).dbls n).eta
      ((entPS (ptX P) (ptY P)).dbls n).t ((entPS (ptX P) (ptY P)).dbls n).H k := by
  have ex : (chainAt P 0).x0 = ptX P := by show ptX (mul (2 ^ 0) P) = ptX P; rw [Nat.pow_zero, mul_one_pt]
  have ey : (chainAt P 0).y0 = ptY P := by show ptY (mul (2 ^ 0) P) = ptY P; rw [Nat.pow_zero, mul_one_pt]
  have hx : (chainAt P 0).x0 ≠ (chainAt P 0).x1 := by
    have h := (hG.xne hC 0 1 2 (by decide) (by decide) (by decide)).ne (hG.aff 0 1 (by decide) (by decide))
      (hG.aff 0 2 (by decide) (by decide))
    rw [Nat.mul_one] at h
    exact h
  have E := PlaneSt.entry hC ha (hG.chainOk hC 0) hx
  obtain ⟨k', h'⟩ := hG.iter hC (S := planeEntry (chainAt P 0).x0 (chainAt P 0).y0) E n
  rw [Nat.zero_add, ex, ey, ← psT_entPS, ← psT_dbls] at h'
  exact ⟨k', h'⟩

end

end VG.Proof.Fe48.X86_64.P384EcdhWin
