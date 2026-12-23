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
of `combHJT` (`combHJTL_ok`): the digits of the round in `xmm8` (`hdigitR_ok`, `hsignMaskR_ok`)
give the entries `hentrySel_okGX` selects, and each round (`roundHJL_ok`) doubles `A` but the
first, loads the top comb's entry (the first round) or adds it, and adds its full combs'
(`stepHJR_ok`). The round stays in `xmm8` for code that writes no `xmm8` but where it counts the
round down (`roundsKeep8`, which each curve decides).
-/

-- separate module: the generic comb's proof, which the curves' generator (`CombTopL`) applies, and costs more than its imports

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open VG.Proof.Weierstrass.Window5 (zmul_dvd mul_zero_pt zmul_zero' ne_inf_of_dbl)
open Spec.Weierstrass

/-- The round, `v`, in `xmm8`'s low quadword. -/
abbrev X8 (s : State) (v : BitVec 64) : Prop := (s.xmm .xmm8).extractLsb' 0 64 = v

theorem X8.of_eq {s t : State} {v : BitVec 64} (h : t.xmm .xmm8 = s.xmm .xmm8) (hs : X8 s v) : X8 t v := by
  unfold X8; rw [h]; exact hs

/-- `keepsXCode x` of each piece of a sequence but its last, which may write `x`. -/
def keepsXInit (x : XReg) : Prog isa → Bool
  | .seq a b => keepsXCode x a && keepsXInit x b
  | _ => true

/-- The comb's rounds write no `xmm8` but where they count the round down (`nextRound`). -/
def roundsKeep8 (K Kt : TCombCfg) (st : Nat) : Bool := keepsXInit .xmm8 (K.roundHJL Kt st).inline

/-! ## The digits of the round in `xmm8` -/

/-- `rcx = w j + i` for `rbx = j` and the round `i` in `xmm8`, through `rax` and `rdx`. -/
theorem winIndexR_ok (s : State) {w j i : Nat} (hw : w < 2 ^ 31) (hj : j < 2 ^ 64)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hsi : X8 s (BitVec.ofNat 64 i)) :
    WP isa (.block (TCombCfg.winIndexR w)) s fun t => t.gpr .rcx = BitVec.ofNat 64 (w * j + i) ∧
      Keeps [.rax, .rcx, .rdx] s t := by
  rw [TCombCfg.winIndexR, WP.block_append_iff]
  refine WP.mono (WP.xKeep (x := .xmm8) rfl (winIndex_ok s hw hj hb)) fun a ⟨⟨a1, ka⟩, xa⟩ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some,
    RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, ite_true, reduceCtorEq, ite_false, Option.some.injEq,
    exists_eq_left']
  refine ⟨?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [a1, xa, hsi, ← BitVec.ofNat_add]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.2.1, hr.2.2, ite_false]
    exact ka.1 r (by simp [hr.1, hr.2.1, hr.2.2])
  · simp only [RegUpd.mem_setReg, RegUpd.mem_arithFlags]; exact ka.2.1
  · simp only [RegUpd.rd_setReg, RegUpd.rd_arithFlags]; exact ka.2.2.1
  · simp only [RegUpd.wr_setReg, RegUpd.wr_arithFlags]; exact ka.2.2.2

/-- `hdigit_ok` for the round `i` in `xmm8` (`hdigitR`): the entry, from 1, of comb `c = rbx` in round `i`. -/
theorem hdigitR_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size)
    (hx : s.gpr .rbx = BitVec.ofNat 64 c) (hsi : X8 s (BitVec.ofNat 64 i))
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

/-- `hsignMask_ok` for the round `i` in `xmm8` (`hsignMaskR`). -/
theorem hsignMaskR_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size)
    (hx : s.gpr .rbx = BitVec.ofNat 64 c) (hsi : X8 s (BitVec.ofNat 64 i))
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

/-- `hentrySel_okR` for the round `i` in `xmm8` (`hdigitR`, `hnegYR`), for code that writes no
`xmm8`. -/
theorem hentryR_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HValsR K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : c < nc) (hx : s.gpr .rbx = BitVec.ofNat 64 c) (hsi : X8 s (BitVec.ofNat 64 i))
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) {sel : Prog isa}
    (hsel : SelectOkAt K sel s.mem base size c (hIdx B K.w st c i + 1) T)
    (hdx : keepsXCode .xmm8 (.block (K.hdigitR st)) = true) (hsx : keepsXCode .xmm8 sel = true)
    (hnx : keepsXCode .xmm8 (.block (K.hnegYR st)) = true) :
    WP isa (.block (K.hdigitR st)) s fun s₁ => WP isa sel s₁ fun s₂ =>
      WP isa (.block (K.hnegYR st)) s₂ fun s₃ =>
        HEntryPost K C base size (zmul (hDig B K.w st c i) P) s s₃ ∧ s₃.xmm .xmm8 = s.xmm .xmm8 := by
  have hw := hL.w
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  obtain hwi : K.w * st * c + K.w * st ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc from hc)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  obtain hux : keepsXCode .xmm8 (.block (VG.Impl.Mont.X86_64.sub K.M K.neg K.zero K.E.y)) = true := by
    simp only [TCombCfg.hnegYR, keepsXCode, List.all_append, Bool.and_eq_true] at hnx; exact hnx.1.1
  refine WP.mono (hentrySel_okGX (B' := B) hL hC hV hpn hs hM hi hc hx hbits hz hT hTM hsel.x
    (hdigitR_ok K hs (B := B) (c := c) (N := K.w * K.J) hw.1 hw.2 hws hi hwi (by omega_using [hzw, hbits']) hx hsi
      hbits)
    fun ht hxt hbt _ hst => hsignMaskR_ok K ht (B := B) (c := c) (N := K.w * K.J) hw.1 hws hi hwi
      (by omega_using [hzw, hbits']) hxt (X8.of_eq (hst .xmm8 hdx hsx hux) hsi) hbt)
    fun _ h₁ => WP.mono h₁ fun _ h₂ => WP.mono h₂ fun _ ⟨E, X⟩ => ⟨E, X .xmm8 hdx hsx hnx⟩

/-! ## The steps of the round in `xmm8` -/

/-- What `stepHJR` keeps `xmm8` through: its digit, selection and negation. -/
theorem stepHJR_x8 {K : TCombCfg} {st : Nat} (h : keepsXCode .xmm8 (K.stepHJR st).inline = true) :
    keepsXCode .xmm8 (.block (K.hdigitR st)) = true ∧ keepsXCode .xmm8 K.selectL = true ∧
      keepsXCode .xmm8 (.block (K.hnegYR st)) = true := by
  change keepsXCode .xmm8 (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigitR st)) (.seq K.selectL
    (.seq (.block (K.hnegYR st)) (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline
      (.block (K.copyZ ++ [.alu .test .rbx (.reg .rbx)])))))) = true at h
  simp only [keepsXCode, List.all_append, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2.1, h.2.2.1⟩

variable {C : Curve}

theorem stepHJR_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc)
    (hsi : X8 s (BitVec.ofNat 64 i)) (hk8 : keepsXCode .xmm8 (K.stepHJR st).inline = true)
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
  obtain ⟨hdx, hsx, hnx⟩ := stepHJR_x8 hk8
  refine WP.mono_syms (WP.xKeep (x := .xmm8) rfl (decRbx_ok s hj (by omega_using [hjn, hnc64]) hI.rbx))
    fun s₁ ⟨⟨b₁, k₁⟩, x₁⟩ sy₁ => ?_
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
      (X8.of_eq (x₁) hsi) hbits₁ hz hT hTM (SelectOk.at (selectL_ok K h10)) hdx hsx hnx)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ ⟨E₃, _⟩ sy₃ => ?_))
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


/-! ## The round in `xmm8` -/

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

theorem rax_mem_powClob (n : Nat) : Reg.rax ∈ powClob n := by simp [powClob, clob]

/-- `rax = xmm8`, compared with `st - 1`: `ZF` for the round `j = st - 1`. -/
theorem firstRound_ok (s : State) {j st : Nat} (hj' : j < 2 ^ 64) (hk : st - 1 < 2 ^ 31)
    (hb : X8 s (BitVec.ofNat 64 j)) :
    WP isa (.block (TCombCfg.firstRound st)) s fun s' =>
      s'.zf = some (decide (j = st - 1)) ∧ Keeps [.rax] s s' ∧ s'.xmm = s.xmm := by
  apply WP.of_runBlock
  simp only [TCombCfg.firstRound, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc,
    Option.bind_some, Option.some.injEq, exists_eq_left', RegUpd.zf_arithFlags, RegUpd.gpr_setReg_self, hb]
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩
  · have e : (BitVec.ofNat 32 (st - 1)).signExtend 64 = BitVec.ofNat 64 (st - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_signExtend]
      simp [BitVec.toNat_ofNat, BitVec.msb_eq_decide]
      split <;> omega_arith
    rw [e]
    congr 1
    by_cases h : j = st - 1
    · rw [h]; simp
    · simp only [h, decide_false]
      apply beq_false_of_ne
      intro he
      have h2 := congrArg (· + BitVec.ofNat 64 (st - 1)) he
      simp only [BitVec.sub_add_cancel] at h2
      have h3 : BitVec.ofNat 64 j = BitVec.ofNat 64 (st - 1) := h2.trans (by simp)
      have := congrArg BitVec.toNat h3
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj',
        Nat.mod_eq_of_lt (by omega_using [hk])] at this
      exact h this
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_arithFlags, RegUpd.gpr_setReg, hr, ↓reduceIte]

/-- The round in `xmm8` counted down: `CF` for the round `0` (the borrow). -/
theorem nextRound_ok (s : State) {j : Nat} (hj' : j < 2 ^ 64) (hb : X8 s (BitVec.ofNat 64 j)) :
    WP isa (.block TCombCfg.nextRound) s fun s' =>
      X8 s' (BitVec.ofNat 64 j - 1) ∧ s'.cf = some (decide (j = 0)) ∧ Keeps [.rax] s s' := by
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  have cfX : ∀ (t : State) (v : BitVec 128), (t.setXmm .xmm8 v).cf = t.cf := fun _ _ => rfl
  simp only [TCombCfg.nextRound, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc,
    XOp.exec, Option.bind_some, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self,
    RegUpd.gpr_arithFlags, RegUpd.xmm_setXmm_self, RegUpd.gpr_setXmm, BitVec.extractLsb'_append_eq_right,
    cfX, X8, hb]
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl⟩⟩
  · rw [show (1 : BitVec 32).signExtend 64 = 1 by decide]
  · simp only [RegUpd.cf_arithFlags, RegUpd.cf_setReg, Option.some.injEq]
    rw [show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 by decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj']
    exact decide_eq_decide.mpr (by omega_arith)
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setXmm, RegUpd.gpr_arithFlags, RegUpd.gpr_setReg, hr, ↓reduceIte]

/-- `xmm8 = v`, the first round. -/
theorem startRounds_ok (s : State) {st : Nat} (hv : st - 1 < 2 ^ 31) :
    WP isa (.block (TCombCfg.startRounds st)) s fun t =>
      X8 t (BitVec.ofNat 64 (st - 1)) ∧ Keeps [.rax] s t := by
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  simp only [TCombCfg.startRounds, runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, readSrc32,
    Option.map_some, State.setReg32, RegUpd.gpr_setReg_self, RegUpd.xmm_setXmm_self, RegUpd.gpr_setXmm,
    BitVec.extractLsb'_append_eq_right, X8, Option.some.injEq, exists_eq_left']
  refine ⟨imm32_eq hv, ⟨fun r hr => ?_, rfl, rfl, rfl⟩⟩
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setXmm, RegUpd.gpr_setReg, hr, ↓reduceIte]

/-- `HEntryPost` through a step that changes only `rax` and the flags. -/
theorem HEntryPost.rax {K : TCombCfg} {base : Addr} {size : Nat} {Q : Point C} {s s' t : State}
    (h : HEntryPost K C base size Q s s') (k : Keeps [.rax] s' t) : HEntryPost K C base size Q s t := by
  have m : t.mem = s'.mem := k.2.1
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s' x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨h.scr.of_keeps k (by decide), h.keep.trans ((Keeps.regs k).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; simp [clob]),
    by rw [m]; exact h.unch, fun x hx => by rw [m]; exact h.lt x hx, by rw [e, e, e]; exact h.rep,
    by rw [e]; exact h.z⟩

/-- The top comb of the round `i` in `xmm8` (`Kt = K.topCfg st t tsT`, `rbx = 0`), then `rest`:
its entry loaded into `A` in the first round (`i + 1 = st`, where only `HInvJ0` holds before it),
else added to `A` by the mixed addition. -/
theorem stepTopR_ok {K : TCombCfg} {base : Addr} {size B B' nc st i t q : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s₀ B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hws : t * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} (hsafe : HSafeT C B B' K.w t st nc q g) {s : State} {rest : Prog isa} {Q : State → Prop}
    (hI : (i + 1 = st ∧ HInvJ0 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ s) ∨
      (i + 1 < st ∧ ∃ j, HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
        s₀ s g (2 * hHiT B B' K.w t st nc q (i + 1)) j))
    (hsi : X8 s (BitVec.ofNat 64 i))
    (hdx : keepsXCode .xmm8 (.block ((K.topCfg st t tsT).hdigitR st)) = true)
    (hsx : keepsXCode .xmm8 (K.topCfg st t tsT).selH = true)
    (hnx : keepsXCode .xmm8 (.block ((K.topCfg st t tsT).hnegYR st)) = true)
    (hk : ∀ u, HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
        s₀ u g (2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i) 0 →
      WP isa rest u Q) :
    WP isa (.seq (.block (([.mov32 .rbx (.imm 0)] : List Instr) ++ (K.topCfg st t tsT).hdigitR st))
      (.seq (K.topCfg st t tsT).selH
      (.seq (.block ((K.topCfg st t tsT).hnegYR st ++ TCombCfg.firstRound st))
      (.seq (.ite .e (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
        (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline (.block K.copyZ))) rest)))) s Q := by
  obtain I0 : HInvJ0 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ s := by
    rcases hI with ⟨-, I⟩ | ⟨-, j, I⟩
    · exact I
    · exact I.toJ0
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
  refine WP.mono_syms (WP.xKeep (x := .xmm8) rfl (movRbx_ok s (v := 0) (by decide))) fun s₁ ⟨⟨b₁, k₁⟩, x₁⟩ sy₁ => ?_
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
    (hFT.tbl.of_unch (by rw [I0.keep.rd, I0.keep.wr]) I0.unch (tcombW_size hL I0.mod) hFT.out).unch
      (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentryR_ok hLt hC hVt hpn hs₁ hM₁ (Nat.mul_one st).symm hws hi (c := 0) (by decide) b₁
      (X8.of_eq (x₁) hsi) hbits₁ hz hT hTM (SelectOk.at (selH_ok (K.topCfg st t tsT) h10))
      hdx hsx hnx)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq ?_)
  rw [WP.block_append_iff]
  refine WP.mono_syms h₂ fun s₃' ⟨E₃', x₃'⟩ sy₃' => ?_
  obtain hsi₃ : X8 s₃' (BitVec.ofNat 64 i) := X8.of_eq ((x₃').trans x₁) hsi
  obtain hst31 : st < 2 ^ 31 := by
    have h1 : 1 ≤ t := hLt.w.1
    have : st ≤ t * st := Nat.le_mul_of_pos_left st (by omega_using [h1])
    omega_using [this, hws]
  refine WP.mono_syms (firstRound_ok s₃' (j := i) (st := st) (by omega_using [hi, hst31])
    (by omega_using [hi, hst31]) hsi₃) fun s₃ ⟨z₃, k₃, _⟩ sy₃ => ?_
  obtain E₃ := E₃'.rax k₃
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

theorem keepsXCode_seq (x : XReg) (a b : Prog isa) :
    keepsXCode x (.seq a b) = (keepsXCode x a && keepsXCode x b) := rfl

/-- The invariant before the round `n - 1` starts, the round in `xmm8`: before the first round
(`n = st`) only `HInvJ0`, else `HInvJ` of the rounds from `n` up. -/
def OInvR (K : TCombCfg) (C : Curve) (base : Addr) (size B B' nc st t q : Nat) (T : Addr)
    (ws : List (BitVec 64)) (P : Point C) (s₀ : State) (g : Prop) (n : Nat) (s : State) : Prop :=
  X8 s (BitVec.ofNat 64 n - 1) ∧
  ((n = st ∧ HInvJ0 K C base size B T ws s₀ s) ∨
    (n < st ∧ ∃ j, HInvJ K C base size B T ws P s₀ s g (hHiT B B' K.w t st nc q n) j))

theorem ofNat_succ_sub_one (i : Nat) (hi : i + 1 < 2 ^ 64) : BitVec.ofNat 64 (i + 1) - 1 = BitVec.ofNat 64 i := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_sub_one (by omega_arith) hi, Nat.add_sub_cancel]

theorem rax_powClob {r : Reg} (h : r ∈ [Reg.rax]) (n : Nat) : r ∈ powClob n := by
  simp only [List.mem_singleton] at h; subst h; exact rax_mem_powClob n

/-- A round's full combs from `n` down, in the round `i` in `xmm8`: their entries added to `A`. -/
theorem roundLoopR_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} {x : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc)
    (hsafe : g → ∀ j, 1 ≤ j → j ≤ n → ¬ (C.n : Int) ∣ (x + hPartT B K.w st nc i j) ∧
      ¬ (C.n : Int) ∣ (x + hPartT B K.w st nc i j - hDig B K.w st (j - 1) i))
    (hk8 : keepsXCode .xmm8 (K.stepHJR st).inline = true) {s : State} (hsi : X8 s (BitVec.ofNat 64 i))
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
      s₀ s g (x + hPartT B K.w st nc i n) n) :
    WP isa (.loop (K.stepHJR st).inline .ne) s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (x + hRound B K.w st nc i) 0 ∧ X8 s' (BitVec.ofNat 64 i) :=
  countLoop_ok (Inv := fun j s => HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
      s₀ s g (x + hPartT B K.w st nc i j) j ∧ X8 s (BitVec.ofNat 64 i)) (n := n)
    (fun j s h1 h2 ⟨I, X⟩ => WP.mono (WP.xKeep hk8 (stepHJR_ok hL hC hO hV hpn hF hJ hws hi h10 h1
      (Nat.le_trans h2 hnn) X hk8 (fun hg => hsafe hg j h1 h2) I)) fun s' ⟨⟨I', z'⟩, x'⟩ => by
        refine ⟨⟨?_, X8.of_eq (x') X⟩, z'⟩
        have e : x + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i = x + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s ⟨I, X⟩ => by rw [hPartT_zero] at I; exact ⟨I, X⟩) hn1 ⟨hI, hsi⟩

/-- The round `i` in `xmm8` (`roundHJL`): `A` doubled but in the first round, the top comb's entry
loaded or added (`stepTopR_ok`), the full combs' added (`roundLoopR_ok`), then the round counted
down, whose borrow is `CF` after round `0`. -/
theorem roundHJL_ok {K : TCombCfg} {base : Addr} {size B B' nc st t q i : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s₀ B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hwt : t * st < 2 ^ 31) (h10 : K.M.n ≤ 10)
    (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31) {g : Prop} (hsafe : HSafeT C B B' K.w t st nc q g)
    (hk8 : roundsKeep8 K (K.topCfg st t tsT) st = true) (hi : i < st) {s : State}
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
  obtain ⟨hsi, hI⟩ := hI
  -- What the round keeps `xmm8` through.
  have hp := hk8
  change keepsXInit .xmm8 (.seq (.block (TCombCfg.firstRound st))
    (.seq (.ite .e (.block []) K.dblHJ.inline)
    (.seq (.block ([.mov32 .rbx (.imm 0)] ++ (K.topCfg st t tsT).hdigitR st))
    (.seq (K.topCfg st t tsT).selH.inline
    (.seq (.block ((K.topCfg st t tsT).hnegYR st ++ TCombCfg.firstRound st))
    (.seq (.ite .e (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
      (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline (.block K.copyZ)))
    (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))])
    (.seq (.loop (K.stepHJR st).inline .ne) (.block TCombCfg.nextRound))))))))) = true at hp
  rw [inline_selH] at hp
  simp only [keepsXInit, Bool.and_eq_true, Bool.and_true] at hp
  obtain ⟨-, h2, h3, h4, h5, h6, -, h8⟩ := hp
  obtain hdb : keepsXCode .xmm8 K.dblHJ.inline = true := by
    rw [keepsXCode, Bool.and_eq_true] at h2; exact h2.2
  obtain hdx : keepsXCode .xmm8 (.block ((K.topCfg st t tsT).hdigitR st)) = true := by
    simp only [keepsXCode, List.all_append, Bool.and_eq_true] at h3; exact h3.2
  obtain hnx : keepsXCode .xmm8 (.block ((K.topCfg st t tsT).hnegYR st)) = true := by
    simp only [keepsXCode, List.all_append, Bool.and_eq_true] at h5; exact h5.1
  obtain hT8 : keepsXCode .xmm8 (.seq (.block (([.mov32 .rbx (.imm 0)] : List Instr) ++ (K.topCfg st t tsT).hdigitR st))
      (.seq (K.topCfg st t tsT).selH (.seq (.block ((K.topCfg st t tsT).hnegYR st ++ TCombCfg.firstRound st))
      (.seq (.ite .e (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
        (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline (.block K.copyZ))) (.block []))))) = true := by
    rw [keepsXCode_seq, keepsXCode_seq, keepsXCode_seq, keepsXCode_seq, h3, h4, h5, h6]; rfl
  show WP isa (.seq (.block (TCombCfg.firstRound st))
    (.seq (.ite .e (.block []) K.dblHJ.inline)
    (.seq (.block ([.mov32 .rbx (.imm 0)] ++ (K.topCfg st t tsT).hdigitR st))
    (.seq (K.topCfg st t tsT).selH.inline
    (.seq (.block ((K.topCfg st t tsT).hnegYR st ++ TCombCfg.firstRound st))
    (.seq (.ite .e (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
      (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline (.block K.copyZ)))
    (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))])
    (.seq (.loop (K.stepHJR st).inline .ne) (.block TCombCfg.nextRound))))))))) s _
  rw [inline_selH, hJd]
  -- After the top comb: the full combs, then the round counted down.
  obtain cont : ∀ u, HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
      s₀ u g (2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i) 0 → X8 u (BitVec.ofNat 64 i) →
      WP isa (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 nc))])
        (.seq (.loop (K.stepHJR st).inline .ne) (.block TCombCfg.nextRound))) u fun s' =>
        OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ g i s' ∧
        s'.cf = some (decide (i = 0)) := by
    intro u Iu xu
    refine WP.seq (WP.mono (WP.xKeep (x := .xmm8) rfl (Iu.movRbx hnc31)) fun s₃ ⟨I₃, x₃⟩ => ?_)
    obtain I₃' : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₃ g
        ((2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i) + hPartT B K.w st nc i nc) nc := by
      rw [hPartT_top, Int.add_zero]; exact I₃
    refine WP.seq (WP.mono (roundLoopR_ok hL hC hO hV hpn hF hJ hws hi h10
      hnc1 (Nat.le_refl _) (fun hg j h1 h2 => (hsafe hg).2 i hi j h1 h2) h8
      (X8.of_eq (x₃) xu) I₃') fun s₄ ⟨I₄, x₄⟩ => ?_)
    rw [show 2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i + hRound B K.w st nc i =
        hHiT B B' K.w t st nc q i by rw [hHiT_step (r := i) hi]; omega_using []] at I₄
    refine WP.mono_syms (nextRound_ok s₄ (j := i) (by omega_arith) x₄) fun s₅ ⟨r₅, c₅, k₅⟩ sy₅ => ?_
    exact ⟨⟨r₅, .inr ⟨hi, 0, I₄.keeps k₅ sy₅ (fun _ hr => rax_powClob hr _) (by decide) (by decide)⟩⟩, c₅⟩
  -- The top comb, which keeps `xmm8`, then `cont`.
  obtain top : ∀ u, ((i + 1 = st ∧ HInvJ0 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ u) ∨
      (i + 1 < st ∧ ∃ j, HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P
        s₀ u g (2 * hHiT B B' K.w t st nc q (i + 1)) j)) → X8 u (BitVec.ofNat 64 i) →
      WP isa (.seq (.block ([.mov32 .rbx (.imm 0)] ++ (K.topCfg st t tsT).hdigitR st))
        (.seq (K.topCfg st t tsT).selH
        (.seq (.block ((K.topCfg st t tsT).hnegYR st ++ TCombCfg.firstRound st))
        (.seq (.ite .e (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
          (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline (.block K.copyZ)))
        (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 nc))])
        (.seq (.loop (K.stepHJR st).inline .ne) (.block TCombCfg.nextRound))))))) u fun s' =>
        OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ g i s' ∧
        s'.cf = some (decide (i = 0)) := by
    intro u hu xu
    have h := WP.xKeep hT8 (stepTopR_ok hL hLt hC hO hV hVt hpn hF hFT hwt hi h10 hsafe hu xu hdx h4 hnx
      (rest := .block []) fun v Iv => WP.block_nil_iff.mpr Iv)
    refine WP.seq (WP.mono (WP.seq_iff.mp h) fun _ h => ?_)
    refine WP.seq (WP.mono (WP.seq_iff.mp h) fun _ h => ?_)
    refine WP.seq (WP.mono (WP.seq_iff.mp h) fun _ h => ?_)
    refine WP.seq (WP.mono (WP.seq_iff.mp h) fun v h => ?_)
    obtain ⟨Iv, xv⟩ := WP.block_nil_iff.mp h
    exact cont v Iv (X8.of_eq xv xu)
  refine WP.seq (WP.mono_syms (firstRound_ok s (j := i) (st := st) (by omega_using [hi, hst31])
    (by omega_using [hi, hst31]) hsi) fun s₁ ⟨z₁, k₁, x₁⟩ sy₁ => ?_)
  obtain hsi₁ : X8 s₁ (BitVec.ofNat 64 i) := X8.of_eq (congrFun x₁ .xmm8) hsi
  refine WP.seq (WP.ite (decide (i = st - 1)) z₁ (fun hb => ?_) (fun hb => ?_))
  · obtain e : i + 1 = st := by have := of_decide_eq_true hb; omega_using [this, hi]
    rcases hI with ⟨-, I⟩ | ⟨hlt, -⟩
    · exact WP.block_nil_iff.mpr (top s₁ (.inl ⟨e, I.keeps k₁ (fun _ hr => rax_powClob hr _) (by decide) sy₁⟩) hsi₁)
    · exact absurd e (by omega_using [hlt])
  · obtain hne : i + 1 ≠ st := by have := of_decide_eq_false hb; omega_using [this, hi]
    rcases hI with ⟨e, -⟩ | ⟨hlt, j, I⟩
    · exact absurd e hne
    obtain I₁ := I.keeps k₁ sy₁ (fun _ hr => rax_powClob hr _) (by decide) (by decide)
    exact WP.mono (WP.xKeep hdb (dblHJ_ok hL hC hV hDb hF I₁)) fun s₂ ⟨I₂, x₂⟩ =>
      top s₂ (.inr ⟨hlt, j, I₂⟩) (X8.of_eq (x₂) hsi₁)

/-- The signed comb with a top comb, its rounds one loop (`combHJTL`): what `combHJT_ok` states of
`combHJT`, for rounds that keep `xmm8`, where they count, but where they count it down (`hx8`). -/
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
    (hsafe : HSafeT C B B' K.w t st nc q g) (hx8 : roundsKeep8 K (K.topCfg st t tsT) st = true) :
    WP isa (K.combHJTL (K.topCfg st t tsT) st).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHiT B B' K.w t st nc q 0) P)) := by
  obtain hst31 : st < 2 ^ 31 := by
    have h1 : 1 ≤ t := hLt.w.1
    have : st ≤ t * st := Nat.le_mul_of_pos_left st (by omega_using [h1])
    omega_using [this, hwt]
  show WP isa (.seq (.block (TCombCfg.startRounds st))
    (.seq (.loop (K.roundHJL (K.topCfg st t tsT) st).inline .ae)
      (.seq (fprogB K.cold K.outOpsZ).inline (.block K.outFix)))) s _
  refine WP.seq (WP.mono_syms (startRounds_ok s (st := st) (by omega_using [hst31])) fun s₁ ⟨x₁, k₁⟩ sy₁ => ?_)
  obtain ev : BitVec.ofNat 64 st - 1 = BitVec.ofNat 64 (st - 1) :=
    (show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl) ▸ ofNat_sub_one hst (by omega_using [hst31])
  -- Before the first round.
  obtain I₁ : OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s g st s₁ := by
    have m : s₁.mem = s.mem := k₁.2.1
    exact ⟨by rw [ev]; exact x₁, .inl ⟨rfl, hs.of_keeps k₁ (by decide), (Keeps.regs k₁).mono fun _ hr => rax_powClob hr _,
      by rw [m]; exact Unch.refl _ _ _, by rw [m]; exact hM, fun q hq => by rw [m]; exact hF.bits q (by rw [hkb]; exact hq),
      hF.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) (fun _ _ _ _ => by rw [m]), sy₁⟩⟩
  -- After the rounds: `A` in projective coordinates.
  obtain after : ∀ u, OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s g 0 u →
      WP isa (.seq (fprogB K.cold K.outOpsZ).inline (.block K.outFix)) u fun s' =>
      KeepRegs (powClob K.M.n) s s' ∧ Unch base (tcombW K) s.mem s'.mem ∧
        ModOkW K.M size C.p s'.mem base ∧ (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
        (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
          (zmul (hHiT B B' K.w t st nc q 0) P)) := by
    intro u ⟨_, I⟩
    rcases I with ⟨e, -⟩ | ⟨-, j, I⟩
    · exact absurd e (by omega_using [hst])
    exact outZ_ok hL hC hV.unit hV.one_lt hV.one hpn hs hM hF.zero ⟨I.scr, I.keep, I.unch, I.lt, I.rep⟩
  refine WP.seq (WP.loop (M := isa) (fun n u => 1 ≤ n ∧ n ≤ st ∧
      OInvR K C base size B B' nc st t q T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s g n u)
    (fun n u ⟨h1, h2, I⟩ => ?_) st s₁ ⟨hst, Nat.le_refl _, I₁⟩)
  obtain e : n = n - 1 + 1 := by omega_using [h1]
  rw [e] at I
  refine WP.mono (roundHJL_ok hL hLt hC hO hV hVt hpn hDb hF hFT hJ hws hwt h10 hnc1 hnc31 hsafe hx8
    (by omega_using [h1, h2]) I) fun u' ⟨I', c'⟩ => ?_
  by_cases hz : n - 1 = 0
  · refine .inl ⟨by show u'.cf.map (!·) = some false; rw [c', hz]; rfl, ?_⟩
    rw [hz] at I'
    exact after _ I'
  · exact .inr ⟨by show u'.cf.map (!·) = some true; rw [c']; simp [hz], n - 1, by omega_using [h1],
      by omega_using [hz], by omega_using [h2], I'⟩

end VG.Proof.Weierstrass.X86_64
