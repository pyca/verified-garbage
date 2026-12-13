module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJL
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombHJ
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.FprogJ
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJDigit
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
public import VerifiedGarbage.Proof.Framework.X86_64.XmmKeep
import VerifiedGarbage.Proof.Framework.Block

/-!
# Hamburg's signed comb with a top comb on x86-64, its rounds one loop

`TCombCfg.combHJTL` (`Impl/Weierstrass/X86_64/TCombHJL.lean`) meets what `combHJT_ok` states
of `combHJT` (`combHJTL_ok`): the digits of round `rsi` (`hdigitR_ok`, `hsignMaskR_ok`) give
the entries `hentrySel_okG` selects, each round (`roundHJL_ok`) doubles `A` but the first,
loads the top comb's entry (the first round) or adds it, and adds its full combs'
(`stepHJR_ok`), and the caller's `rsi`, kept in `xmm8`, is restored at the end.
-/

-- separate module: the generic comb's proof, which the curves' generator (`CombTopL`) applies, and costs more than its imports

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open VG.Proof.Weierstrass.Window5 (zmul_dvd mul_zero_pt zmul_zero' ne_inf_of_dbl)
open Spec.Weierstrass

/-! ## The digits of round `rsi` -/

/-- `rcx = w j + i` for `rbx = j` and `rsi = i`, through `rax` and `rdx`. -/
theorem winIndexR_ok (s : State) {w j i : Nat} (hw : w < 2 ^ 31) (hj : j < 2 ^ 64)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hsi : s.gpr .rsi = BitVec.ofNat 64 i) :
    WP isa (.block (TCombCfg.winIndexR w)) s fun t => t.gpr .rcx = BitVec.ofNat 64 (w * j + i) ∧
      Keeps [.rax, .rcx, .rdx] s t := by
  rw [TCombCfg.winIndexR, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hw hj hb) fun a ⟨a1, ka⟩ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some,
    RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [a1, ka.1 .rsi (by decide), hsi, ← BitVec.ofNat_add]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.2.1, ite_false]
    exact ka.1 r (by simp [hr.1, hr.2.1, hr.2.2])
  · simp only [RegUpd.mem_setReg, RegUpd.mem_arithFlags]; exact ka.2.1
  · simp only [RegUpd.rd_setReg, RegUpd.rd_arithFlags]; exact ka.2.2.1
  · simp only [RegUpd.wr_setReg, RegUpd.wr_arithFlags]; exact ka.2.2.2

/-- `hdigit_ok` for round `i = rsi` (`hdigitR`): the entry, from 1, of comb `c = rbx` in round `i`. -/
theorem hdigitR_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size)
    (hx : s.gpr .rbx = BitVec.ofNat 64 c) (hsi : s.gpr .rsi = BitVec.ofNat 64 i)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigitR st)) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧
      t.gpr .r8 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.rax, .rcx, .rdx, .r8] s t := by
  have hn := hs.nowrap
  have hc64 : c < 2 ^ 64 := by
    have h1 : 1 ≤ K.w * st := Nat.mul_pos (by omega_arith) (by omega_arith)
    have : c ≤ K.w * st * c := Nat.le_mul_of_pos_left c h1
    omega_arith
  rw [TCombCfg.hdigitR, List.append_assoc, WP.block_append_iff]
  refine WP.mono (winIndexR_ok s hws hc64 hx hsi) fun a ⟨a1, ka⟩ => ?_
  rw [WP.block_append_iff]
  have hea : ∀ d, a.ea (winByte d) = off base (d + (K.w * st * c + i)) := fun d =>
    ea_winByte ((ka.1 .rdi (by decide)).trans hs.rdi) a1 d
  have hv : ∀ q, (fun q => hBitN B (q - K.bits + i + K.w * st * c)) q ≤ 1 := fun _ => hBitN_le _ _
  obtain hjb : ∀ j < K.w - 1, i + j * st + 1 + K.w * st * c ≤ N := fun j hj => by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ K.w - 1 by omega_arith)
    have e : (K.w - 1) * st + st = K.w * st := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hw1]
    rw [Nat.add_one_mul] at this; omega_arith
  refine WP.mono (hornerStride_ok hv st (K.w - 1) K.bits (s := a) (by omega_arith) fun j hj => ?_)
    fun b ⟨b2, kb⟩ => ?_
  · obtain hj' := hjb j hj
    rw [hea]
    refine ⟨⟨_, List.mem_append_right _ (ka.2.2.2 ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩, ?_⟩
    rw [ka.2.1, show K.bits + j * st + (K.w * st * c + i) = K.bits + (i + j * st + K.w * st * c) by omega_arith,
      hbits _ (by omega_arith), show K.bits + j * st - K.bits + i + K.w * st * c = i + j * st + K.w * st * c by
        omega_arith, hBitN]
    cases B.testBit (i + j * st + K.w * st * c) <;> rfl
  · have hlow : hornerS (fun q => hBitN B (q - K.bits + i + K.w * st * c)) st K.bits (K.w - 1) =
        hLow B K.w st c i := by
      unfold hLow
      refine hornerS_congr fun j _ => ?_
      congr 1
      rw [mul3 c K.w st]
      omega_arith
    rw [hlow] at b2
    have hdi : b.gpr .rdi = base := (kb.1 .rdi (by decide)).trans ((ka.1 .rdi (by decide)).trans hs.rdi)
    have hcx : b.gpr .rcx = BitVec.ofNat 64 (K.w * st * c + i) := (kb.1 .rcx (by decide)).trans a1
    have htq : i + (K.w - 1) * st + K.w * st * c < N := by
      have := Nat.mul_le_mul_right st (show K.w - 1 + 1 ≤ K.w by omega_arith)
      rw [Nat.add_one_mul] at this; omega_arith
    have heb : b.ea (winByte (K.bits + (K.w - 1) * st)) = off base (K.bits + (i + (K.w - 1) * st + K.w * st * c)) := by
      rw [ea_winByte hdi hcx]; exact congrArg (off base) (by omega_arith)
    have hrb : InRegions (b.rd ++ b.wr) (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1 :=
      ⟨_, List.mem_append_right _ (kb.2.2.2 ▸ ka.2.2.2 ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩
    have hmb : b.mem (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) =
        BitVec.ofNat 8 (if hTop B K.w st c i then 1 else 0) := by
      rw [kb.2.1, ka.2.1, hbits _ htq]
      have e : i + (K.w - 1) * st + K.w * st * c = c * K.w * st + i + (K.w - 1) * st := by
        rw [mul3 c K.w st]
        omega_arith
      rw [e, hTop]; cases B.testBit (c * K.w * st + i + (K.w - 1) * st) <;> rfl
    have hH : K.H - 1 = 2 ^ (K.w - 1) - 1 := rfl
    have hl := hLow_lt B K.w st c i
    apply WP.of_runBlock
    set_option linter.unusedSimpArgs false in
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, State.load8, heb, hrb,
      hmb, ite_true, Option.map_some, Option.bind_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
      reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left', b2, hH]
    have hf := hidx_fact (K.w - 1) (by omega_arith) (hLow B K.w st c i) hl
      (if hTop B K.w st c i then 1 else 0) (by split <;> decide)
    have hz : BitVec.setWidth 64 (BitVec.ofNat 8 (if hTop B K.w st c i = true then 1 else 0)) =
        BitVec.ofNat 64 (if hTop B K.w st c i = true then 1 else 0) := by split <;> rfl
    have hidx : (if (if hTop B K.w st c i = true then 1 else 0) = 1 then hLow B K.w st c i
        else 2 ^ (K.w - 1) - 1 - hLow B K.w st c i) = hIdx B K.w st c i := by
      unfold hIdx; split <;> simp_all
    rw [hz, hf, hidx]
    refine ⟨rfl, rfl, fun r hr' => ?_, kb.2.1.trans ka.2.1, kb.2.2.1.trans ka.2.2.1, kb.2.2.2.trans ka.2.2.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr'.1, hr'.2.1, hr'.2.2.1, hr'.2.2.2, ite_false]
    rw [kb.1 r (by simp [hr'.1, hr'.2.2.1]), ka.1 r (by simp [hr'.1, hr'.2.1, hr'.2.2.1])]

/-- `hsignMask_ok` for round `i = rsi` (`hsignMaskR`). -/
theorem hsignMaskR_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size)
    (hx : s.gpr .rbx = BitVec.ofNat 64 c) (hsi : s.gpr .rsi = BitVec.ofNat 64 i)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMaskR st)) s fun t =>
      t.gpr .rcx = bmask (!hTop B K.w st c i) ∧ Keeps [.rax, .rcx, .rdx] s t := by
  have hn := hs.nowrap
  have hc64 : c < 2 ^ 64 := by
    have h1 : 1 ≤ K.w * st := Nat.mul_pos (by omega_arith) (by omega_arith)
    have : c ≤ K.w * st * c := Nat.le_mul_of_pos_left c h1
    omega_arith
  rw [TCombCfg.hsignMaskR, WP.block_append_iff]
  refine WP.mono (winIndexR_ok s hws hc64 hx hsi) fun a ⟨a1, ka⟩ => ?_
  have htq : i + (K.w - 1) * st + K.w * st * c < N := by
    have := Nat.mul_le_mul_right st (show K.w - 1 + 1 ≤ K.w by omega_arith)
    rw [Nat.add_one_mul] at this; omega_arith
  have hea : a.ea (winByte (K.bits + (K.w - 1) * st)) = off base (K.bits + (i + (K.w - 1) * st + K.w * st * c)) := by
    rw [ea_winByte ((ka.1 .rdi (by decide)).trans hs.rdi) a1]
    exact congrArg (off base) (by omega_arith)
  have hr : InRegions (a.rd ++ a.wr) (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1 :=
    ⟨_, List.mem_append_right _ (ka.2.2.2 ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩
  have hm : a.mem (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) =
      if hTop B K.w st c i then 1 else 0 := by
    rw [ka.2.1, hbits _ htq]
    have e : i + (K.w - 1) * st + K.w * st * c = c * K.w * st + i + (K.w - 1) * st := by
      rw [mul3 c K.w st]
      omega_arith
    rw [e]; rfl
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, State.load8, hea, hr,
    hm, ite_true, Option.map_some, Option.bind_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr' => ?_, ka.2.1, ka.2.2.1, ka.2.2.2⟩
  · cases hTop B K.w st c i <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr'.1, hr'.2.1, ite_false]
    exact ka.1 r (by simp [hr'.1, hr'.2.1, hr'.2.2])

/-- `hentrySel_okR` for round `i = rsi` (`hdigitR`, `hnegYR`). -/
theorem hentryR_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HValsR K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : c < nc) (hx : s.gpr .rbx = BitVec.ofNat 64 c) (hsi : s.gpr .rsi = BitVec.ofNat 64 i)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) {sel : Prog isa}
    (hsel : SelectOkAt K sel s.mem base size c (hIdx B K.w st c i + 1) T) :
    WP isa (.block (K.hdigitR st)) s fun s₁ => WP isa sel s₁ fun s₂ =>
      WP isa (.block (K.hnegYR st)) s₂ (HEntryPost K C base size (zmul (hDig B K.w st c i) P) s) := by
  have hw := hL.w
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  obtain hwi : K.w * st * c + K.w * st ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc from hc)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  exact hentrySel_okG (B' := B) hL hC hV hpn hs hM hi hc hx hbits hz hT hTM hsel.x
    (hdigitR_ok K hs (B := B) (c := c) (N := K.w * K.J) hw.1 hw.2 hws hi hwi (by omega_using [hzw, hbits']) hx hsi
      hbits)
    fun ht hxt hbt _ hst => hsignMaskR_ok K ht (B := B) (c := c) (N := K.w * K.J) hw.1 hws hi hwi
      (by omega_using [hzw, hbits']) hxt (by rw [hst]; exact hsi) hbt

/-! ## The steps of round `rsi` -/

variable {C : Curve}

theorem stepHJR_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc)
    (hsi : s.gpr .rsi = BitVec.ofNat 64 i)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st (j - 1) i))
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j) :
    WP isa (K.stepHJR st).inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (z + hDig B K.w st (j - 1) i) (j - 1) ∧ s'.zf = some (decide (j - 1 = 0)) := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hP0 := ne_inf_of_dbl hV.hamb.dbl
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hJ] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  show WP isa (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigitR st)) (.seq K.selectL (.seq (.block (K.hnegYR st))
    (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline
      (.block (K.copyZ ++ [.alu .test .rbx (.reg .rbx)])))))) s _
  rw [xcall_inline]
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
  obtain hT : s₁.syms K.tsym = T := by rw [sy₁, hI.syms]; exact hF.tsym
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentryR_ok hL hC hV.toR hpn hs₁ hM₁ hJ hws hi (c := j - 1) (by omega_using [hjn, hj]) b₁
      (by rw [k₁.1 _ (by decide), hsi]) hbits₁ hz hT hTM (SelectOk.at (selectL_ok K h10)))
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]; exact E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hI.mod.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by rw [← hm₁]; exact hL.comb.wordsVal_entry hsz E₃.unch x hx
  obtain hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hZx : wordsVal s₃.mem base K.S.t5 K.M.n = wordsVal s.mem base K.S.t5 K.M.n := by
    rw [← hm₁]
    refine wv_keep hL hsz E₃.unch (by tcomb_mem) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inr rfl | exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U₃.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  obtain tZ : tmv C K.M.n base s₃ K.S.t5 = tmv C K.M.n base s K.S.t5 := by
    show toM _ _ _ = toM _ _ _; rw [hZx]
  obtain hlt₃ : ∀ x ∈ rcbR K.SZ K.A K.EZ, wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, TCombCfg.SZ, TCombCfg.EZ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · rw [hZx]; exact hI.lt _ (by simp)
  obtain hSl := rcbSlZ K (Or.inl rfl)
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.SZ K.A K.EZ) (tmv C K.M.n base s₃) s₃ :=
    ⟨E₃.scr, hM₃, fun x hx => hSl x (List.mem_append_right _ hx), hlt₃, fun _ _ => rfl⟩
  refine WP.seq (WP.mono_syms (maddZ_ok hL.comb.lay hV.unit (rcbApart_Z hL (Or.inl rfl)) hSl I₃ (fun _ h => h))
    fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  have hs₄ := I₄.scr
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 (j - 1) := by
    rw [P₄.gpr _ (rbx_not_clob _), E₃.keep.gpr _ (rbx_not_clob _), b₁]
  obtain U₄ : Unch base (combW K.toComb) s₃.mem s₄.mem := progKeep_combWZ P₄
  obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z, K.neg], x ∈ [K.D.x, K.D.y, K.D.z, K.SZ.t5] ++ rcbR K.SZ K.A K.EZ :=
    fun _ hx => List.mem_append_left _ hx
  obtain c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
  obtain c₃ : KeepRegs (powClob K.M.n) s₁ s₃ := E₃.keep.mono clob_powClob
  obtain c₄ : KeepRegs (powClob K.M.n) s₃ s₄ :=
    (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄).mono clob_powClob
  rw [WP.block_append_iff]
  refine WP.mono (copyD_ok (B := B) (T := T) (z' := z + hDig B K.w st (j - 1) i) hL hs₄ hb₄ (hI.keep.trans (c₁.trans (c₃.trans c₄))) hI.unch
      ((U₁₃.trans U₄).mono fun w hw => by simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h)
      hI.mod (fun x hx => I₄.lt x (hDv x hx)) ?_ hI.bits hI.tbl
      (by rw [sy₄, sy₃, sy₂, sy₂', sy₁]; exact hI.syms)
      ⟨by rw [P₄.rd, E₃.keep.rd, k₁.2.2.1], by rw [P₄.wr, E₃.keep.wr, k₁.2.2.2]⟩ hF.out)
    fun s₅ I₅ => I₅.test (by omega_using [hjn, hnc64])
  -- The point.
  intro hg
  obtain ⟨hn0, hne⟩ := hsafe hg
  have hErep := E₃.rep
  rw [E₃.z] at hErep
  obtain hQa := Rep.eq_affine hC hErep
  obtain hD : (tmv C K.M.n base s₄ K.D.x, tmv C K.M.n base s₄ K.D.y, tmv C K.M.n base s₄ K.D.z,
      tmv C K.M.n base s₄ K.neg) =
      maddZF (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y) (tmv C K.M.n base s₃ K.A.z)
        (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) (tmv C K.M.n base s₃ K.S.t5) := by
    refine Eq.trans ?_ t₄
    show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)),
      I₄.val _ (hDv _ (by simp))]
    rfl
  obtain hrepA : InvZ C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
      (tmv C K.M.n base s₃ K.A.z) (tmv C K.M.n base s₃ K.S.t5) (zmul z P) := by
    rw [tA _ (by simp), tA _ (by simp), tA _ (by simp), tZ]; exact hI.rep hg
  obtain hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
    have := hO z 0 (by rw [e, zmul_zero']); simpa using this)
  obtain hne' : zmul z P ≠ zmul (hDig B K.w st (j - 1) i) P := fun e => hne (hO _ _ e)
  obtain hon : onCurve C (zmul (hDig B K.w st (j - 1) i) P) = true := hC.onCurve_zmul hP _
  rw [hQa] at hon hne'
  obtain h := InvZ.maddAny hC (hC.onCurve_zmul hP z) hon hrepA hQ0 hne'
  rw [← hD, ← hQa, hC.add_zmul hP] at h
  exact h


/-! ## The round in `rsi` -/

/-- `s₀` with `rsi = v`: the reference state of a round. -/
abbrev atSi (s₀ : State) (v : BitVec 64) : State := s₀.setReg .rsi v

theorem rsi_not_powClob (n : Nat) : Reg.rsi ∉ powClob n := by
  intro h
  simp only [powClob, List.mem_cons] at h
  rcases h with h | h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases List.mem_append.mp h with h | h
    swap
    · split at h <;> simp at h
    simp only [List.mem_cons] at h
    rcases h with h | h | h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd (List.mem_of_mem_take h) (by decide)

theorem atSi_rsi {n : Nat} {s₀ s : State} {v : BitVec 64} (k : KeepRegs (powClob n) (atSi s₀ v) s) :
    s.gpr .rsi = v := by
  rw [k.gpr _ (rsi_not_powClob n)]; simp only [RegUpd.gpr_setReg, ite_true]

/-- `rsi = v'`, from the state of `atSi s₀ v`. -/
theorem atSi_write {n : Nat} {s₀ s t : State} {v v' : BitVec 64} (k : KeepRegs (powClob n) (atSi s₀ v) s)
    (kt : Keeps [.rsi] s t) (ht : t.gpr .rsi = v') : KeepRegs (powClob n) (atSi s₀ v') t :=
  ⟨fun r hr => by
    by_cases e : r = .rsi
    · subst e; rw [ht]; simp only [RegUpd.gpr_setReg, ite_true]
    · rw [kt.1 r (by simp [e]), k.gpr r hr]; simp only [RegUpd.gpr_setReg, e, ↓reduceIte],
    by rw [kt.2.2.1, k.rd]; rfl, by rw [kt.2.2.2, k.wr]; rfl⟩

theorem atSi_final {n : Nat} {s₀ s : State} {v : BitVec 64} (k : KeepRegs (powClob n) (atSi s₀ v) s) :
    KeepRegs (.rsi :: powClob n) s₀ s :=
  ⟨fun r hr => by
    obtain e : r ≠ .rsi := fun e => hr (by rw [e]; exact List.mem_cons_self ..)
    rw [k.gpr r (fun h => hr (List.mem_cons_of_mem _ h))]; simp only [RegUpd.gpr_setReg, e, ↓reduceIte],
    by rw [k.rd]; rfl, by rw [k.wr]; rfl⟩

/-- The comb's state before its first entry: `HInvJ` but its point and `rbx`. -/
structure HInvJ0 (K : TCombCfg) (C : Curve) (base : Addr) (size B : Nat) (T : Addr)
    (ws : List (BitVec 64)) (s₀ s : State) : Prop where
  scr : Scr s base size
  keep : KeepRegs (powClob K.M.n) s₀ s
  unch : Unch base (tcombW K) s₀.mem s.mem
  mod : ModOkW K.M size C.p s.mem base
  bits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0
  tbl : TblMem s T ws
  syms : s.syms = s₀.syms

theorem HInvJ.toJ0 {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s : State} {g : Prop} {z : Int} {j : Nat}
    (hI : HInvJ K C base size B T ws P s₀ s g z j) : HInvJ0 K C base size B T ws s₀ s :=
  ⟨hI.scr, hI.keep, hI.unch, hI.mod, hI.bits, hI.tbl, hI.syms⟩

/-- A step that keeps everything but `rs ⊆ powClob` keeps `HInvJ0`. -/
theorem HInvJ0.keeps {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {s₀ s t : State} {rs : List Reg} (hI : HInvJ0 K C base size B T ws s₀ s) (k : Keeps rs s t)
    (hrs : ∀ r ∈ rs, r ∈ powClob K.M.n) (hd : Reg.rdi ∉ rs) (sy : t.syms = s.syms) :
    HInvJ0 K C base size B T ws s₀ t := by
  have m : t.mem = s.mem := k.2.1
  exact ⟨hI.scr.of_keeps k hd, hI.keep.trans ((Keeps.regs k).mono hrs), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, fun q hq => by rw [m]; exact hI.bits q hq,
    hI.tbl.unch (by rw [k.2.2.1, k.2.2.2]) fun _ _ _ _ => by rw [m], by rw [sy]; exact hI.syms⟩

/-- `HInvJ` for the reference state with `rsi = v'`, after `rsi = v'`. -/
theorem HInvJ.setSi {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s t : State} {g : Prop} {z : Int} {j : Nat} {v v' : BitVec 64}
    (hI : HInvJ K C base size B T ws P (atSi s₀ v) s g z j) (k : Keeps [.rsi] s t) (ht : t.gpr .rsi = v')
    (sy : t.syms = s.syms) : HInvJ K C base size B T ws P (atSi s₀ v') t g z j := by
  have m : t.mem = s.mem := k.2.1
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨hI.scr.of_keeps k (by decide), by rw [k.1 _ (by decide)]; exact hI.rbx, atSi_write hI.keep k ht,
    by rw [m]; exact hI.unch, by rw [m]; exact hI.mod, fun x hx => by rw [m]; exact hI.lt x hx,
    by rw [e, e, e, e]; exact hI.rep, fun q hq => by rw [m]; exact hI.bits q hq,
    hI.tbl.unch (by rw [k.2.2.1, k.2.2.2]) fun _ _ _ _ => by rw [m], by rw [sy]; exact hI.syms⟩

/-- `cmp rsi, k`: `ZF` for `rsi = k`. -/
theorem cmpRsiImm_ok (s : State) {j k : Nat} (hj' : j < 2 ^ 64) (hk : k < 2 ^ 31)
    (hb : s.gpr .rsi = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .cmp .rsi (.imm (BitVec.ofNat 32 k))]) s fun s' =>
      s'.zf = some (decide (j = k)) ∧ Keeps [] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    Option.some.injEq, exists_eq_left', RegUpd.zf_arithFlags, hb]
  refine ⟨?_, fun r _ => rfl, rfl, rfl, rfl⟩
  have e : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend]
    simp [BitVec.toNat_ofNat, BitVec.msb_eq_decide]
    split <;> omega_arith
  rw [e]
  congr 1
  by_cases h : j = k
  · subst h; simp
  · simp only [h, decide_false]
    apply beq_false_of_ne
    intro he
    have h2 := congrArg (· + BitVec.ofNat 64 k) he
    simp only [BitVec.sub_add_cancel] at h2
    have h3 : BitVec.ofNat 64 j = BitVec.ofNat 64 k := h2.trans (by simp)
    have := congrArg BitVec.toNat h3
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt (by omega_using [hk])] at this
    exact h this

/-- `rsi -= 1`: `CF` for `rsi = 0` (the borrow). -/
theorem subRsi_ok (s : State) {j : Nat} (hj' : j < 2 ^ 64) (hb : s.gpr .rsi = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .sub .rsi (.imm 1)]) s fun s' =>
      s'.gpr .rsi = BitVec.ofNat 64 j - 1 ∧ s'.cf = some (decide (j = 0)) ∧ Keeps [.rsi] s s' := by
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags,
    ite_true, hb]
  refine ⟨by rw [show (1 : BitVec 32).signExtend 64 = 1 by decide], ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · simp only [RegUpd.cf_setReg, RegUpd.cf_arithFlags, Option.some.injEq]
    rw [show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 by decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj']
    exact decide_eq_decide.mpr (by omega_arith)
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ↓reduceIte]

/-- `HEntryPost` through a step that changes only the flags. -/
theorem HEntryPost.flags {K : TCombCfg} {base : Addr} {size : Nat} {Q : Point C} {s s' t : State}
    (h : HEntryPost K C base size Q s s') (k : Keeps [] s' t) : HEntryPost K C base size Q s t := by
  have m : t.mem = s'.mem := k.2.1
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s' x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨h.scr.of_keeps k (by decide), h.keep.trans ((Keeps.regs k).mono fun r hr => absurd hr List.not_mem_nil),
    by rw [m]; exact h.unch, fun x hx => by rw [m]; exact h.lt x hx, by rw [e, e, e]; exact h.rep,
    by rw [e]; exact h.z⟩

/-- The top comb of round `i = rsi` (`Kt = K.topCfg st t tsT`, `rbx = 0`), then `rest`: its entry
loaded into `A` in the first round (`i + 1 = st`, where only `HInvJ0` holds before it), else added
to `A` by the mixed addition. -/
theorem stepTopR_ok {K : TCombCfg} {base : Addr} {size B B' nc st i t q : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s₀ B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hws : t * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} (hsafe : HSafeT C B B' K.w t st nc q g) {s : State} {rest : Prog isa} {Q : State → Prop}
    (hI : (i + 1 = st ∧ HInvJ0 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)
        (atSi s₀ (BitVec.ofNat 64 i)) s) ∨
      (i + 1 < st ∧ ∃ j, HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
        (atSi s₀ (BitVec.ofNat 64 i)) s g (2 * hHiT B B' K.w t st nc q (i + 1)) j))
    (hk : ∀ u, HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
        (atSi s₀ (BitVec.ofNat 64 i)) u g (2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i) 0 →
      WP isa rest u Q) :
    WP isa (.seq (.block (([.mov32 .rbx (.imm 0)] : List Instr) ++ (K.topCfg st t tsT).hdigitR st))
      (.seq (K.topCfg st t tsT).selH
      (.seq (.block ((K.topCfg st t tsT).hnegYR st ++ ([.alu .cmp .rsi (.imm (BitVec.ofNat 32 (st - 1)))] : List Instr)))
      (.seq (.ite .e (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
        (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline (.block K.copyZ))) rest)))) s Q := by
  obtain ⟨I0, hsi⟩ : HInvJ0 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)
      (atSi s₀ (BitVec.ofNat 64 i)) s ∧ s.gpr .rsi = BitVec.ofNat 64 i := by
    rcases hI with ⟨-, I⟩ | ⟨-, j, I⟩
    · exact ⟨I, atSi_rsi I.keep⟩
    · exact ⟨I.toJ0, atSi_rsi I.keep⟩
  have hn := I0.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  rw [xcall_inline]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s (v := 0) (by decide)) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := I0.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base := by rw [hm₁]; exact I0.mod
  obtain hbits₁ : ∀ q' < (K.topCfg st t tsT).w * (K.topCfg st t tsT).J,
      s₁.mem (off base ((K.topCfg st t tsT).bits + q')) = if B'.testBit q' then 1 else 0 :=
    fun q' hq => by rw [hm₁, I0.unch.byte (hFT.bits_ap q' hq).1 (hFT.bits_ap q' hq).2]; exact hFT.bits q' hq
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, I0.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this])]
    exact hF.zero
  obtain hT : s₁.syms (K.topCfg st t tsT).tsym = Tt := by rw [sy₁, I0.syms]; exact hFT.tsym
  obtain hTM : TblMem s₁ Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT) :=
    (hFT.tbl.of_unch (by rw [I0.keep.rd, I0.keep.wr]; rfl) I0.unch (tcombW_size hL I0.mod) hFT.out).unch
      (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentryR_ok hLt hC hVt hpn hs₁ hM₁ (Nat.mul_one st).symm hws hi (c := 0) (by decide) b₁
      (by rw [k₁.1 _ (by decide), hsi]) hbits₁ hz hT hTM (SelectOk.at (selH_ok (K.topCfg st t tsT) h10)))
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq ?_)
  rw [WP.block_append_iff]
  refine WP.mono_syms h₂ fun s₃' E₃' sy₃' => ?_
  obtain hsi₃ : s₃'.gpr .rsi = BitVec.ofNat 64 i := by
    rw [E₃'.keep.gpr _ (fun h => rsi_not_powClob _ (clob_powClob _ h)), k₁.1 _ (by decide), hsi]
  obtain hst31 : st < 2 ^ 31 := by
    have h1 : 1 ≤ t := hLt.w.1
    have : st ≤ t * st := Nat.le_mul_of_pos_left st (by omega_using [h1])
    omega_using [this, hws]
  refine WP.mono_syms (cmpRsiImm_ok s₃' (j := i) (k := st - 1) (by omega_using [hi, hst31])
    (by omega_using [hi, hst31]) hsi₃) fun s₃ ⟨z₃, k₃⟩ sy₃ => ?_
  obtain E₃ := E₃'.flags k₃
  dsimp only [TCombCfg.topCfg] at E₃
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]; exact E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL I0.mod
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    I0.mod.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
  obtain c₃ : KeepRegs (powClob K.M.n) s₁ s₃ := E₃.keep.mono clob_powClob
  refine WP.seq (WP.ite (decide (i = st - 1)) z₃ (fun hb => ?_) (fun hb => ?_))
  · -- The first round: the entry loaded.
    obtain e : i + 1 = st := by have := of_decide_eq_true hb; omega_using [this, hi]
    rw [WP.block_append_iff]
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
      ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₄' ⟨ex₄, ey₄, ez₄, k₄', O₄'⟩ sy₄' => ?_
    obtain hs₄' := E₃.scr.of_keepRegs k₄' (by decide)
    refine WP.mono_syms (copy_ok K.M.n hs₄' (o := K.S.t5) (a := K.E.z) (hle _ (by tcomb_mem)) (hle _ (by tcomb_mem))
      (by have := hL.comb.lay.apart K.S.t5 K.E.z (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
          dsimp only [TCombCfg.toComb] at this; omega_using [this])) fun s₄ ⟨e₅, k₅, O₅⟩ sy₅ => ?_
    obtain hA5 : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.z], wordsVal s₄.mem base x K.M.n = wordsVal s₄'.mem base x K.M.n := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact wv_keep hL hsz O₅.unch (by tcomb_mem) fun w hw => by
          simp only [List.mem_singleton] at hw; subst hw; exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
    obtain ezE : wordsVal s₄'.mem base K.E.z K.M.n = wordsVal s₃.mem base K.E.z K.M.n :=
      wv_keep hL hsz O₄' (by tcomb_mem) fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
    obtain k₄ : KeepRegs [.rax] s₃ s₄ := k₄'.trans k₅
    obtain U : Unch base (combW K.toComb) s.mem s₄.mem :=
      ((U₁₃.trans (O₄'.mono (combSelW_A_sub (K := K.toComb)))).trans
        (O₅.unch.mono (W' := combW K.toComb) fun w hw => by
          simp only [List.mem_singleton] at hw; subst hw; simp [combW, combWs, rcbW, TCombCfg.toComb])) |>.mono
        fun w hw => by
          rcases List.mem_append.mp hw with h | h
          · rcases List.mem_append.mp h with h | h <;> exact h
          · exact h
    have hbl := hL.bits
    obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
    obtain hs₄ := hs₄'.of_keepRegs k₅ (by decide)
    refine hk s₄ ?_
    rw [show 2 * hHiT B B' K.w t st nc q (i + 1) = 0 by rw [e, hHiT_top, Int.mul_zero], Int.zero_add]
    refine ⟨hs₄, by rw [k₄.gpr _ (by decide), E₃.keep.gpr _ (rbx_not_clob _), b₁], ?_,
      (I0.unch.trans (U.mono fun w hw => List.mem_append_left _ hw)).mono fun w hw =>
        (List.mem_append.mp hw).elim id id,
      I0.mod.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn,
      fun x hx => ?_, fun _ => ?_, fun t' ht => ?_, ?_, by rw [sy₅, sy₄', sy₃, sy₃', sy₂, sy₂', sy₁, I0.syms]⟩
    · exact I0.keep.trans (c₁.trans (c₃.trans (k₄.mono fun r hr => clob_powClob _ (by
        simp only [List.mem_singleton] at hr; subst hr; simp [clob]))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hA5 _ (by simp), ex₄]; exact E₃.lt _ (by simp)
      · rw [hA5 _ (by simp), ey₄]; exact E₃.lt _ (by simp)
      · rw [hA5 _ (by simp), ez₄]; exact E₃.lt _ (by simp)
      · rw [e₅, ezE]; exact E₃.lt _ (by simp)
    · have e' : ∀ {x y : Nat}, wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base y K.M.n →
          tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
      rw [e' (by rw [hA5 _ (by simp), ex₄]), e' (by rw [hA5 _ (by simp), ey₄]), e' (by rw [hA5 _ (by simp), ez₄]),
        e' (by rw [e₅, ezE]), E₃.z]
      have r := E₃.rep
      dsimp only at r
      rw [E₃.z, hC.zmul_mul hV.hamb.onP] at r
      exact InvZ.of_rep1 r
    · rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
      exact I0.bits t' ht
    · exact TblMem.of_unch I0.tbl (by rw [k₄.rd, k₄.wr, c₃.rd, c₃.wr, c₁.rd, c₁.wr]) U
        (fun w hw => tcombW_size hL I0.mod w (List.mem_append_left _ hw)) hF.out
  · -- A later round: the entry added.
    obtain hne : i + 1 ≠ st := by have := of_decide_eq_false hb; omega_using [this, hi]
    rcases hI with ⟨e', -⟩ | ⟨hlt, j, hI⟩
    · exact absurd e' hne
    obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
      fun x hx => by rw [← hm₁]; exact hL.comb.wordsVal_entry hsz E₃.unch x hx
    obtain hZx : wordsVal s₃.mem base K.S.t5 K.M.n = wordsVal s.mem base K.S.t5 K.M.n := by
      rw [← hm₁]
      refine wv_keep hL hsz E₃.unch (by tcomb_mem) fun w hw => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact Or.inr rfl | exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
    obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
      (hI.unch.trans U₁₃).mono fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact hw
        · exact List.mem_append_left _ hw
    obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
      fun x hx => U₃.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
    obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
      fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
    obtain tZ : tmv C K.M.n base s₃ K.S.t5 = tmv C K.M.n base s K.S.t5 := by
      show toM _ _ _ = toM _ _ _; rw [hZx]
    obtain hlt₃ : ∀ x ∈ rcbR K.SZ K.A K.EZ, wordsVal s₃.mem base x K.M.n < C.p := by
      intro x hx
      simp only [rcbR, TCombCfg.SZ, TCombCfg.EZ, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
      · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
      · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
      · exact E₃.lt _ (by simp)
      · exact E₃.lt _ (by simp)
      · rw [hZx]; exact hI.lt _ (by simp)
    obtain hSl := rcbSlZ K (Or.inl rfl)
    obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.SZ K.A K.EZ) (tmv C K.M.n base s₃) s₃ :=
      ⟨E₃.scr, hM₃, fun x hx => hSl x (List.mem_append_right _ hx), hlt₃, fun _ _ => rfl⟩
    refine WP.seq (WP.mono_syms (maddZ_ok hL.comb.lay hV.unit (rcbApart_Z hL (Or.inl rfl)) hSl I₃ (fun _ h => h))
      fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
    dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
    have hs₄ := I₄.scr
    obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 0 := by
      rw [P₄.gpr _ (rbx_not_clob _), E₃.keep.gpr _ (rbx_not_clob _), b₁]
    obtain U₄ : Unch base (combW K.toComb) s₃.mem s₄.mem := progKeep_combWZ P₄
    obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z, K.neg], x ∈ [K.D.x, K.D.y, K.D.z, K.SZ.t5] ++ rcbR K.SZ K.A K.EZ :=
      fun _ hx => List.mem_append_left _ hx
    obtain c₄ : KeepRegs (powClob K.M.n) s₃ s₄ :=
      (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄).mono clob_powClob
    refine WP.mono (copyD_ok (B := B) (T := T) (z' := 2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i)
        hL hs₄ hb₄ (hI.keep.trans (c₁.trans (c₃.trans c₄))) hI.unch
        ((U₁₃.trans U₄).mono fun w hw => by simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h)
        hI.mod (fun x hx => I₄.lt x (hDv x hx)) ?_ hI.bits hI.tbl
        (by rw [sy₄, sy₃, sy₃', sy₂, sy₂', sy₁]; exact hI.syms)
        ⟨by rw [P₄.rd, E₃.keep.rd, k₁.2.2.1], by rw [P₄.wr, E₃.keep.wr, k₁.2.2.2]⟩ hF.out) hk
    -- The point.
    intro hg
    obtain ⟨hn0, hne'⟩ := (hsafe hg).1 i hlt
    have hErep := E₃.rep
    rw [E₃.z] at hErep
    rw [hC.zmul_mul hP] at hErep
    obtain hQa := Rep.eq_affine hC hErep
    obtain hD : (tmv C K.M.n base s₄ K.D.x, tmv C K.M.n base s₄ K.D.y, tmv C K.M.n base s₄ K.D.z,
        tmv C K.M.n base s₄ K.neg) =
        maddZF (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y) (tmv C K.M.n base s₃ K.A.z)
          (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) (tmv C K.M.n base s₃ K.S.t5) := by
      refine Eq.trans ?_ t₄
      show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
      rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)),
        I₄.val _ (hDv _ (by simp))]
      rfl
    obtain hrepA : InvZ C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
        (tmv C K.M.n base s₃ K.A.z) (tmv C K.M.n base s₃ K.S.t5) (zmul (2 * hHiT B B' K.w t st nc q (i + 1)) P) := by
      rw [tA _ (by simp), tA _ (by simp), tA _ (by simp), tZ]; exact hI.rep hg
    obtain hQ0 : zmul (2 * hHiT B B' K.w t st nc q (i + 1)) P ≠ .infinity := fun e => hn0 (by
      have := hO _ 0 (by rw [e, zmul_zero']); simpa using this)
    obtain hne'' : zmul (2 * hHiT B B' K.w t st nc q (i + 1)) P ≠ zmul (hDig B' t st 0 i * 2 ^ q) P :=
      fun e => hne' (hO _ _ e)
    obtain hon : onCurve C (zmul (hDig B' t st 0 i * 2 ^ q) P) = true := hC.onCurve_zmul hP _
    rw [hQa] at hon hne''
    obtain h := InvZ.maddAny hC (hC.onCurve_zmul hP _) hon hrepA hQ0 hne''
    rw [← hD, ← hQa, hC.add_zmul hP] at h
    exact h

theorem TCombFixedZ.atSi {K : TCombCfg} {base : Addr} {size : Nat} {s₀ : State} {k : Nat} {T : Addr}
    {ws : List (BitVec 64)} (h : TCombFixedZ K C base size s₀ k T ws) (v : BitVec 64) :
    TCombFixedZ K C base size (atSi s₀ v) k T ws :=
  ⟨h.ro_lt, h.zero, h.bits, h.tsym, h.tbl.unch rfl fun _ _ _ _ => rfl, h.out⟩

theorem HDblOk.atSi {K : TCombCfg} {base : Addr} {s₀ : State} (h : HDblOk K C base s₀) (v : BitVec 64) :
    HDblOk K C base (atSi s₀ v) := h

/-- The invariant before the round that `rsi + 1 = n` (in the reference state, `rsi = n - 1`) starts:
before the first round (`n = st`) only `HInvJ0`, else `HInvJ` of the rounds from `n` up. -/
def OInvR (K : TCombCfg) (C : Curve) (base : Addr) (size B B' nc st t q : Nat) (T : Addr)
    (ws : List (BitVec 64)) (P : Point C) (s₀ : State) (g : Prop) (n : Nat) (s : State) : Prop :=
  (n = st ∧ HInvJ0 K C base size B T ws (atSi s₀ (BitVec.ofNat 64 n - 1)) s) ∨
  (n < st ∧ ∃ j, HInvJ K C base size B T ws P (atSi s₀ (BitVec.ofNat 64 n - 1)) s g (hHiT B B' K.w t st nc q n) j)

theorem ofNat_succ_sub_one (i : Nat) (hi : i + 1 < 2 ^ 64) : BitVec.ofNat 64 (i + 1) - 1 = BitVec.ofNat 64 i := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_sub_one (by omega_arith) hi, Nat.add_sub_cancel]

/-- A round's full combs from `n` down, in round `i = rsi`: their entries added to `A`. -/
theorem roundLoopR_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} {x : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc)
    (hsafe : g → ∀ j, 1 ≤ j → j ≤ n → ¬ (C.n : Int) ∣ (x + hPartT B K.w st nc i j) ∧
      ¬ (C.n : Int) ∣ (x + hPartT B K.w st nc i j - hDig B K.w st (j - 1) i)) {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
      (atSi s₀ (BitVec.ofNat 64 i)) s g (x + hPartT B K.w st nc i n) n) :
    WP isa (.loop (K.stepHJR st).inline .ne) s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P (atSi s₀ (BitVec.ofNat 64 i)) s' g
        (x + hRound B K.w st nc i) 0 :=
  countLoop_ok (Inv := fun j s => HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
      (atSi s₀ (BitVec.ofNat 64 i)) s g (x + hPartT B K.w st nc i j) j) (n := n)
    (fun j s h1 h2 I => WP.mono (stepHJR_ok hL hC hO hV hpn (hF.atSi _) hJ hws hi h10 h1 (Nat.le_trans h2 hnn)
      (atSi_rsi I.keep) (fun hg => hsafe hg j h1 h2) I) fun s' ⟨I', z'⟩ => by
        refine ⟨?_, z'⟩
        have e : x + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i = x + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s I => by rw [hPartT_zero] at I; exact I) hn1 hI

/-- Round `i = rsi` (`roundHJL`): `A` doubled but in the first round, the top comb's entry loaded or
added (`stepTopR_ok`), the full combs' added (`roundLoopR_ok`), then `rsi -= 1`, whose borrow is
`CF` after round `0`. -/
theorem roundHJL_ok {K : TCombCfg} {base : Addr} {size B B' nc st t q i : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s₀ B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hwt : t * st < 2 ^ 31) (h10 : K.M.n ≤ 10)
    (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31) {g : Prop} (hsafe : HSafeT C B B' K.w t st nc q g) (hi : i < st)
    {s : State}
    (hI : OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ g (i + 1) s) :
    WP isa (K.roundHJL (K.topCfg st t tsT) st).inline s fun s' =>
      OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ g i s' ∧
      s'.cf = some (decide (i = 0)) := by
  obtain hst31 : st < 2 ^ 31 := by
    have h1 : 1 ≤ t := hLt.w.1
    have : st ≤ t * st := Nat.le_mul_of_pos_left st (by omega_using [h1])
    omega_using [this, hwt]
  obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
  obtain ev : BitVec.ofNat 64 (i + 1) - 1 = BitVec.ofNat 64 i := ofNat_succ_sub_one i (by omega_arith)
  unfold OInvR at hI
  rw [ev] at hI
  obtain hsi : s.gpr .rsi = BitVec.ofNat 64 i := by
    rcases hI with ⟨-, I⟩ | ⟨-, j, I⟩
    · exact atSi_rsi I.keep
    · exact atSi_rsi I.keep
  show WP isa (.seq (.block [.alu .cmp .rsi (.imm (BitVec.ofNat 32 (st - 1)))])
    (.seq (.ite .e (.block []) K.dblHJ.inline)
    (.seq (.block ([.mov32 .rbx (.imm 0)] ++ (K.topCfg st t tsT).hdigitR st))
    (.seq (K.topCfg st t tsT).selH.inline
    (.seq (.block ((K.topCfg st t tsT).hnegYR st ++ [.alu .cmp .rsi (.imm (BitVec.ofNat 32 (st - 1)))]))
    (.seq (.ite .e (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
      (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline (.block K.copyZ)))
    (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))])
    (.seq (.loop (K.stepHJR st).inline .ne) (.block [.alu .sub .rsi (.imm 1)]))))))))) s _
  rw [inline_selH, hJd]
  -- After the top comb: the full combs, then `rsi -= 1`.
  obtain cont : ∀ u, HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
      (atSi s₀ (BitVec.ofNat 64 i)) u g (2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i) 0 →
      WP isa (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 nc))])
        (.seq (.loop (K.stepHJR st).inline .ne) (.block [.alu .sub .rsi (.imm 1)]))) u fun s' =>
        OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ g i s' ∧
        s'.cf = some (decide (i = 0)) := by
    intro u Iu
    refine WP.seq (WP.mono (Iu.movRbx hnc31) fun s₃ I₃ => ?_)
    obtain I₃' : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
        (atSi s₀ (BitVec.ofNat 64 i)) s₃ g
        ((2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i) + hPartT B K.w st nc i nc) nc := by
      rw [hPartT_top, Int.add_zero]; exact I₃
    refine WP.seq (WP.mono (roundLoopR_ok hL hC hO hV hpn hF hJ hws hi h10
      hnc1 (Nat.le_refl _) (fun hg j h1 h2 => (hsafe hg).2 i hi j h1 h2) I₃') fun s₄ I₄ => ?_)
    rw [show 2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i + hRound B K.w st nc i =
        hHiT B B' K.w t st nc q i by rw [hHiT_step (r := i) hi]; omega_using []] at I₄
    refine WP.mono_syms (subRsi_ok s₄ (j := i) (by omega_arith) (atSi_rsi I₄.keep)) fun s₅ ⟨r₅, c₅, k₅⟩ sy₅ => ?_
    exact ⟨.inr ⟨hi, 0, I₄.setSi k₅ r₅ sy₅⟩, c₅⟩
  refine WP.seq (WP.mono_syms (cmpRsiImm_ok s (j := i) (k := st - 1) (by omega_using [hi, hst31])
    (by omega_using [hi, hst31]) hsi) fun s₁ ⟨z₁, k₁⟩ sy₁ => ?_)
  refine WP.seq (WP.ite (decide (i = st - 1)) z₁ (fun hb => ?_) (fun hb => ?_))
  · obtain e : i + 1 = st := by have := of_decide_eq_true hb; omega_using [this, hi]
    rcases hI with ⟨-, I⟩ | ⟨hlt, -⟩
    · refine WP.block_nil (stepTopR_ok hL hLt hC hO hV hVt hpn hF hFT hwt hi h10 hsafe
        (.inl ⟨e, I.keeps k₁ (fun r hr => absurd hr List.not_mem_nil) (by decide) sy₁⟩) cont)
    · exact absurd e (by omega_using [hlt])
  · obtain hne : i + 1 ≠ st := by have := of_decide_eq_false hb; omega_using [this, hi]
    rcases hI with ⟨e, -⟩ | ⟨hlt, j, I⟩
    · exact absurd e hne
    obtain I₁ := I.keeps k₁ sy₁ (fun r hr => absurd hr List.not_mem_nil) (by decide) (by decide)
    exact WP.mono (dblHJ_ok hL hC hV (hDb.atSi _) (hF.atSi _) I₁) fun s₂ I₂ =>
      stepTopR_ok hL hLt hC hO hV hVt hpn hF hFT hwt hi h10 hsafe (.inr ⟨hlt, j, I₂⟩) cont

/-- `xmm8 = rsi`, then `rsi = v`. -/
theorem saveSi_ok (s : State) {v : Nat} (hv : v < 2 ^ 31) :
    WP isa (.block [.xop (.movq .xmm8 .rsi), .mov32 .rsi (.imm (BitVec.ofNat 32 v))]) s fun t =>
      (t.xmm .xmm8).extractLsb' 0 64 = s.gpr .rsi ∧ t.gpr .rsi = BitVec.ofNat 64 v ∧ Keeps [.rsi] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, readSrc32, Option.map_some,
    State.setReg32, RegUpd.gpr_setReg, RegUpd.xmm_setReg, RegUpd.xmm_setXmm_self, RegUpd.gpr_setXmm,
    ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, imm32_eq hv, fun r hr => ?_, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_append]
    exact BitVec.isLt _
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setXmm, hr, ↓reduceIte]

/-- `rsi = xmm8`'s low quadword. -/
theorem restoreSi_ok (s : State) :
    WP isa (.block [.movqR .rsi .xmm8]) s fun t =>
      t.gpr .rsi = (s.xmm .xmm8).extractLsb' 0 64 ∧ t.xmm = s.xmm ∧ Keeps [.rsi] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, RegUpd.gpr_setReg, RegUpd.xmm_setReg,
    ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨by simp, by simp, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_setReg, hr, ↓reduceIte]

theorem keeps_atSi (s : State) (v : BitVec 64) : Keeps [.rsi] s (atSi s v) :=
  ⟨fun r hr => by
    simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, hr, ↓reduceIte], rfl, rfl, rfl⟩

/-- The signed comb with a top comb, its rounds one loop (`combHJTL`): what `combHJT_ok` states of
`combHJT`, for code that keeps `xmm8` between its save and its restore (`hx8`). -/
theorem combHJTL_ok {K : TCombCfg} {base : Addr} {size B B' nc st t q : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hDb : HDblOk K C base s)
    (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixedZ K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hJ : K.J = st * nc) (hkb : K.kbytes = K.w * K.J) (hws : K.w * st < 2 ^ 31) (hwt : t * st < 2 ^ 31)
    (h10 : K.M.n ≤ 10) (hst : 1 ≤ st) (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31) {g : Prop}
    (hsafe : HSafeT C B B' K.w t st nc q g)
    (hx8 : keepsXCode .xmm8 (.seq (.loop (K.roundHJL (K.topCfg st t tsT) st).inline .ae)
      (.seq (fprogB K.cold K.outOpsZ).inline (.block (K.outFix ++ ([.movqR .rsi .xmm8] : List Instr))))) = true) :
    WP isa (K.combHJTL (K.topCfg st t tsT) st).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHiT B B' K.w t st nc q 0) P)) := by
  have hn := hs.nowrap
  obtain hst31 : st < 2 ^ 31 := by
    have h1 : 1 ≤ t := hLt.w.1
    have : st ≤ t * st := Nat.le_mul_of_pos_left st (by omega_using [h1])
    omega_using [this, hwt]
  show WP isa (.seq (.block [.xop (.movq .xmm8 .rsi), .mov32 .rsi (.imm (BitVec.ofNat 32 (st - 1)))])
    (.seq (.loop (K.roundHJL (K.topCfg st t tsT) st).inline .ae)
      (.seq (fprogB K.cold K.outOpsZ).inline (.block (K.outFix ++ [.movqR .rsi .xmm8]))))) s _
  refine WP.seq (WP.mono_syms (saveSi_ok s (v := st - 1) (by omega_using [hst31])) fun s₁ ⟨x₁, r₁, k₁⟩ sy₁ => ?_)
  obtain ev : BitVec.ofNat 64 st - 1 = BitVec.ofNat 64 (st - 1) :=
    (show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl) ▸ ofNat_sub_one hst (by omega_using [hst31])
  -- Before the first round.
  obtain I₁ : OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s g st s₁ := by
    have m : s₁.mem = s.mem := k₁.2.1
    refine .inl ⟨rfl, hs.of_keeps k₁ (by decide), atSi_write (v := s.gpr .rsi) ?_ k₁ (by rw [r₁, ev]),
      by rw [m]; exact Unch.refl _ _ _, by rw [m]; exact hM, fun q hq => by rw [m]; exact hF.bits q (by rw [hkb]; exact hq),
      hF.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) (fun _ _ _ _ => by rw [m]), by rw [sy₁]; rfl⟩
    refine ⟨fun r _ => ?_, rfl, rfl⟩
    by_cases e : r = .rsi
    · subst e; simp only [RegUpd.gpr_setReg, ite_true]
    · simp only [RegUpd.gpr_setReg, e, ↓reduceIte]
  -- The rounds, `A` in projective coordinates and `rsi` restored, with `xmm8` kept.
  obtain hmid : WP isa (.seq (.loop (K.roundHJL (K.topCfg st t tsT) st).inline .ae)
      (.seq (fprogB K.cold K.outOpsZ).inline (.block (K.outFix ++ [.movqR .rsi .xmm8])))) s₁ fun s' =>
      (KeepRegs (.rsi :: powClob K.M.n) s s' ∧ Unch base (tcombW K) s.mem s'.mem ∧
        ModOkW K.M size C.p s'.mem base ∧ (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
        (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
          (zmul (hHiT B B' K.w t st nc q 0) P))) ∧
      s'.gpr .rsi = (s'.xmm .xmm8).extractLsb' 0 64 := by
    -- After the rounds.
    obtain after : ∀ u, OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s g 0 u →
        WP isa (.seq (fprogB K.cold K.outOpsZ).inline (.block (K.outFix ++ [.movqR .rsi .xmm8]))) u fun s' =>
        (KeepRegs (.rsi :: powClob K.M.n) s s' ∧ Unch base (tcombW K) s.mem s'.mem ∧
          ModOkW K.M size C.p s'.mem base ∧ (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
          (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
            (zmul (hHiT B B' K.w t st nc q 0) P))) ∧
        s'.gpr .rsi = (s'.xmm .xmm8).extractLsb' 0 64 := by
      intro u I
      rcases I with ⟨e, -⟩ | ⟨-, j, I⟩
      · exact absurd e (by omega_using [hst])
      obtain kS : Keeps [.rsi] s (atSi s (BitVec.ofNat 64 0 - 1)) := keeps_atSi s _
      rw [WP.seq_iff]
      refine WP.mono (WP.seq_iff.mp (outZ_ok hL hC hV.unit hV.one_lt hV.one hpn (hs.of_keeps kS (by decide)) hM hF.zero
        ⟨I.scr, I.keep, I.unch, I.lt, I.rep⟩)) fun y hy => ?_
      rw [WP.block_append_iff]
      refine WP.mono hy fun y' ⟨K', U', M', L', R'⟩ => ?_
      refine WP.mono (restoreSi_ok y') fun y'' ⟨r'', x'', k''⟩ => ?_
      have m : y''.mem = y'.mem := k''.2.1
      have e' : ∀ x, tmv C K.M.n base y'' x = tmv C K.M.n base y' x := fun x => by
        show toM _ _ _ = toM _ _ _; rw [m]
      refine ⟨⟨(atSi_final K').trans ((Keeps.regs k'').mono fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..),
        by rw [m]; exact U', by rw [m]; exact M', fun x hx => by rw [m]; exact L' x hx,
        fun hg => by rw [e', e', e']; exact R' hg⟩, by rw [r'', x'']⟩
    refine WP.seq (WP.loop (M := isa) (fun n u => 1 ≤ n ∧ n ≤ st ∧
        OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s g n u)
      (fun n u ⟨h1, h2, I⟩ => ?_) st s₁ ⟨hst, Nat.le_refl _, I₁⟩)
    obtain e : n = n - 1 + 1 := by omega_using [h1]
    rw [e] at I
    refine WP.mono (roundHJL_ok hL hLt hC hO hV hVt hpn hDb hF hFT hJ hws hwt h10 hnc1 hnc31 hsafe
      (by omega_using [h1, h2]) I) fun u' ⟨I', c'⟩ => ?_
    by_cases hz : n - 1 = 0
    · refine .inl ⟨by show u'.cf.map (!·) = some false; rw [c', hz]; rfl, ?_⟩
      rw [hz] at I'
      exact after _ I'
    · exact .inr ⟨by show u'.cf.map (!·) = some true; rw [c']; simp [hz], n - 1, by omega_using [h1],
        by omega_using [hz], by omega_using [h2], I'⟩
  refine WP.mono (WP.xKeep hx8 hmid) fun s' ⟨⟨⟨K', U', M', L', R'⟩, r'⟩, x'⟩ => ?_
  refine ⟨⟨fun r hr => ?_, K'.rd, K'.wr⟩, ?_, M', L', R'⟩
  · by_cases e : r = .rsi
    · subst e; rw [r', x', x₁]
    · exact K'.gpr r (fun h => (List.mem_cons.mp h).elim e hr)
  · exact U'

end VG.Proof.Weierstrass.X86_64
