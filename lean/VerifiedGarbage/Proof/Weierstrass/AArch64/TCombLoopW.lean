module

-- separate module: the woven comb of many rounds, generic over the curve and the comb, whose users
-- bind it to ECDSA's frame, which changes with that and not with this.

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombLoopW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombHW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombLoop
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJStep
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import Mathlib.Tactic.ClearExcept

/-!
# Hamburg's signed comb as one loop of rounds, its additions woven with the selections, on AArch64

`TCombCfg.combLW` (`Impl/Weierstrass/AArch64/TCombLoopW.lean`): `A = [hHi B w s nc 0]P` in homogeneous
coordinates (`combLW_ok`), where every addition but the first, a load, is exact (`SafeDown`). A woven
addition (`weaveR_ok`) adds the entry in `E` and leaves the next one there: before comb `c`'s addition
in round `i`, `A` is the digits' sum down to comb `c + 1` (`lSum`), and `E` represents comb `c`'s digit.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

variable {C : Curve}

/-! ## The counters -/

/-- `x3 = x21`. -/
theorem roundX3_ok (s : State) {i : Nat} (hx : s.gpr .x21 = BitVec.ofNat 64 i) :
    WP isa (.block [.addImm .x .x3 .x21 0]) s fun t => t.gpr .x3 = BitVec.ofNat 64 i ∧ Keeps [.x3] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hx, show (0 : Nat) < 4096 by decide,
    ite_true, RegUpd.gpr_write_self, Option.some.injEq, exists_eq_left', Size.bits, BitVec.setWidth_eq, BitVec.add_zero]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

/-- `packX3`. -/
theorem packX3_ok {s : State} {c i : Nat} (hx : s.gpr .x19 = BitVec.ofNat 64 c) (hx' : s.gpr .x3 = BitVec.ofNat 64 i) :
    WP isa (.block TCombCfg.packX3) s fun t => t.gpr .x19 = BitVec.ofNat 64 (c + 4096 * i) ∧ Keeps [.x19] s t := by
  apply WP.of_runBlock
  simp only [TCombCfg.packX3, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hx, hx',
    show 12 < Size.x.bits by decide, ite_true, RegUpd.gpr_write_self, Option.some.injEq, exists_eq_left', Size.bits,
    BitVec.setWidth_eq, RegShift.eval]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega_using []
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

/-- `x21 = u` and `x19 = v`, for `u, v < 2¹⁶`. -/
theorem setCounters_ok (s : State) {u v : Nat} (hu : u < 2 ^ 16) (hv : v < 2 ^ 16) :
    WP isa (.block [.movz .x .x21 (BitVec.ofNat 16 u) 0, .movz .x .x19 (BitVec.ofNat 16 v) 0]) s fun t =>
      t.gpr .x21 = BitVec.ofNat 64 u ∧ t.gpr .x19 = BitVec.ofNat 64 v ∧ Keeps [.x21, .x19] s t := by
  rw [show [Instr.movz .x .x21 (BitVec.ofNat 16 u) 0, .movz .x .x19 (BitVec.ofNat 16 v) 0] =
    [.movz .x .x21 (BitVec.ofNat 16 u) 0] ++ [.movz .x .x19 (BitVec.ofNat 16 v) 0] from rfl, WP.block_append_iff]
  refine WP.mono (setRound_ok s hu) fun a ⟨a21, ka⟩ => WP.mono (setCounter_ok a hv) fun t ⟨t19, kt⟩ =>
    ⟨by rw [kt.gpr _ (by decide), a21], t19, (ka.mono (by decide)).trans (kt.mono (by decide))⟩

/-- `x21 = i - 1` and `x19 = v`, for `v < 2¹⁶`. -/
theorem nextRound_ok (s : State) {i v : Nat} (hi : 1 ≤ i) (hi' : i < 2 ^ 64) (hx : s.gpr .x21 = BitVec.ofNat 64 i)
    (hv : v < 2 ^ 16) :
    WP isa (.block [.subImm .x .x21 .x21 1, .movz .x .x19 (BitVec.ofNat 16 v) 0]) s fun t =>
      t.gpr .x21 = BitVec.ofNat 64 (i - 1) ∧ t.gpr .x19 = BitVec.ofNat 64 v ∧ Keeps [.x21, .x19] s t := by
  rw [show [Instr.subImm .x .x21 .x21 1, .movz .x .x19 (BitVec.ofNat 16 v) 0] =
    [.subImm .x .x21 .x21 1] ++ [.movz .x .x19 (BitVec.ofNat 16 v) 0] from rfl, WP.block_append_iff]
  have e : BitVec.ofNat 64 i - BitVec.ofNat 64 1 = BitVec.ofNat 64 (i - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt (by omega_using [hi'] : i - 1 < 2 ^ 64)]
    omega_using [hi, hi']
  refine WP.mono (Q := fun a : State => a.gpr .x21 = BitVec.ofNat 64 (i - 1) ∧ Keeps [.x21] s a) ?_
    fun a ⟨a21, ka⟩ => WP.mono (setCounter_ok a hv) fun t ⟨t19, kt⟩ =>
    ⟨by rw [kt.gpr _ (by decide), a21], t19, (ka.mono (by decide)).trans (kt.mono (by decide))⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hx, show (1 : Nat) < 4096 by decide,
    ite_true, RegUpd.gpr_write_self, Option.some.injEq, exists_eq_left', Size.bits, BitVec.setWidth_eq, e]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

/-- Registers alone changed. -/
theorem HInvZ.of_keeps {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} {s₀ s t : State} {g : Prop}
    {z : Int} {j j' : Nat} {X : List Reg} (hI : HInvZ K C base size P s₀ s g z j) (k : Keeps X s t)
    (hX : ∀ r ∈ X, r ∈ tcombClob K.M.n) (h0 : Reg.x0 ∉ X) (hx : t.gpr .x19 = BitVec.ofNat 64 j')
    (sy : t.syms = s.syms) : HInvZ K C base size P s₀ t g z j' := by
  have m : t.mem = s.mem := k.mem
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨hI.scr.of_keeps k h0, hx, hI.keep.trans ((Keeps.regs k).mono hX), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, by rw [m]; exact hI.lt, by rw [e, e, e, e]; exact hI.rep, sy.trans hI.syms⟩

theorem counters_clob (n : Nat) : ∀ r ∈ [Reg.x21, .x19], r ∈ tcombClob n := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact x21_tcombClob _
  · exact combClob_tcombClob _ (by simp [combClob])

/-! ## The woven addition -/

/-- What the comb needs: `HWStep`'s facts, for rounds counted in a register. -/
structure HWLoop (K : TCombCfg) (C : Curve) (size nc st : Nat) (P : Point C) (tbl : List (List (Nat × Nat))) :
    Prop where
  O : HOk K C size nc st
  V : HVals K C P nc st tbl
  ord : ZDvd C P
  kb : K.kbytes = K.w * K.J
  nc3 : 3 ≤ nc
  st2 : 2 ≤ st
  sum : nc + st ≤ 4096
  /-- An entry's selection and negation leave `x21`, the round, alone. -/
  quiet : Quiet K .x21
  /-- So does the first entry's load. -/
  load : K.loadE.all (fun i => !clobbers i .x21) = true

/-- What the addition woven with the selection's pass needs: its field program, and its code's checks. -/
structure HWMadd (K : TCombCfg) (size : Nat) (arM : Mod → List FOp → Prog isa) (mc : List Instr) : Prop where
  ar : FieldCompilerCorrect arM size
  blk : arM K.M (maddZIP K.S K.A K.E K.zzz) = .block mc
  ck : HWChecks K size mc

/-- Straight-line code that does not write `r` keeps it. -/
theorem WP.keepsReg {is : List Instr} {r : Reg} {s : State} {Q : State → Prop} (h : WP isa (.block is) s Q)
    (hc : is.all (fun i => !clobbers i r) = true) : WP isa (.block is) s fun s' => Q s' ∧ s'.gpr r = s.gpr r := by
  obtain ⟨t, s', he, hq⟩ := h
  refine ⟨t, s', he, hq, Exec.gpr (fun i hi => ?_) he (.inl rfl)⟩
  have := List.all_eq_true.mp hc i hi
  simpa using this

theorem HWLoop.Jdiv {K : TCombCfg} {size nc st : Nat} {P : Point C} {tbl : List (List (Nat × Nat))}
    (h : HWLoop K C size nc st P tbl) :
    K.J / st = nc := by
  rw [h.O.J]; exact Nat.mul_div_cancel_left nc (by have := h.st2; omega_using [this])

/-- Before comb `c`'s woven selection in round `i`: its row's address in `x21`, the broadcasts, and both
counters in `x19`. -/
theorem prepR_ok {K : TCombCfg} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    (hO : HOk K C size nc st) {s : State} (hs : Scr s base size) (hi : i < st) (hc : c < nc)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c) (hx' : s.gpr .x21 = BitVec.ofNat 64 i)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hT : s.syms K.tsym = T) :
    WP isa (.block (K.prepR st)) s fun t =>
      t.gpr .x21 = T + BitVec.ofNat 64 (c * K.tblBytes) ∧ t.gpr .x19 = BitVec.ofNat 64 (c + 4096 * i) ∧
      t.v .v19 = dup2 (BitVec.ofNat 64 (hIdx B K.w st c i + 1)) ∧ t.v .v28 = dup2 1 ∧ t.v .v18 = dup2 2 ∧
      Keeps [.x2, .x3, .x4, .x16, .x17, .x21, .x5, .x19] s t ∧ t.syms = s.syms := by
  have hL := hO.lay
  have hw := hL.w
  obtain ⟨hwi, hst4, hNb⟩ := hO.bits hc
  unfold TCombCfg.prepR
  rw [WP.block_append_iff]
  refine WP.mono_syms (hdigitR_ok K hs (B := B) (c := c) (N := K.w * K.J) (by omega_using [hw]) hw.2 hO.ws hi hwi
    hNb hst4 hx hx' hbits) fun s₁ ⟨m₁, k₁⟩ sy₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (roundX3_ok s₁ (i := i) (by rw [k₁.gpr _ (by decide), hx'])) fun s₂ ⟨x₂, k₂⟩ sy₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (selSetupW_ok K s₂ (c := c) (T := T)
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), hx]) (by rw [sy₂, sy₁]; exact hT)
    hL.tbl.2) fun s₃ ⟨x₃, k₃⟩ sy₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (one5_ok s₃) fun s₄ ⟨e₄, k₄⟩ sy₄ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (bcastV_ok s₄) fun s₅ ⟨v19, v28, v18, k₅⟩ sy₅ => ?_
  refine WP.mono_syms (Mont.WP.block_novec (by unfold TCombCfg.packX3; decide) (packX3_ok (s := s₅) (c := c) (i := i)
    (by rw [k₅.gpr _ List.not_mem_nil, k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide),
      k₁.gpr _ (by decide), hx])
    (by rw [k₅.gpr _ List.not_mem_nil, k₄.gpr _ (by decide), k₃.gpr _ (by decide), x₂])))
    fun t ⟨⟨x₆, k₆⟩, v₆⟩ sy₆ => ?_
  refine ⟨by rw [k₆.gpr _ (by decide), k₅.gpr _ List.not_mem_nil, k₄.gpr _ (by decide)]; exact x₃, x₆,
    by rw [v₆, v19, k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), m₁], by rw [v₆, v28, e₄],
    by rw [v₆, v18, e₄]; rfl, ?_, by rw [sy₆, sy₅, sy₄, sy₃, sy₂, sy₁]⟩
  exact ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans
    (((k₃.mono (by decide)).trans (k₄.mono (by decide))).trans
      ((k₅.keeps.mono fun _ h => absurd h List.not_mem_nil).trans (k₆.mono (by decide))))

/-- What a woven addition does, for the comb from `s₀`: with comb `c` and round `i` in the counters, it adds
the entry in `E` (`[z']P`) to `A` (`[z]P`), where `g` holds the sum before it neither `O` nor the entry, and
leaves comb `c`'s entry of round `i` in `E`. -/
def WeaveOk (K : TCombCfg) (C : Curve) (base : Addr) (size nc st : Nat) (P : Point C) (B : Nat) (s₀ : State)
    (wv : Prog isa) : Prop :=
  ∀ {i c : Nat} {z z' : Int} {s : State} {g : Prop}, i < st → c < nc →
    (g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - z')) →
    HInvZ K C base size P s₀ s g z c → s.gpr .x21 = BitVec.ofNat 64 i → HEntZ K C base P s z' →
    WP isa wv s fun s' => HInvZ K C base size P s₀ s' g (z + z') c ∧ s'.gpr .x21 = BitVec.ofNat 64 i ∧
      HEntZ K C base P s' (hDig B K.w st c i)

/-- Comb `c`'s woven selection in round `i` (`x19 = c`, `x21 = i`): its digit, row and broadcasts,
`A += E` (the entry `[z']P`) woven with the selection, then its entry in `E`, where `g` holds the sum
before it neither `O` nor the entry (`wovenG_ok`, for the round in a register). -/
theorem weaveR_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {arM : Mod → List FOp → Prog isa} {mc : List Instr} {name : String}
    (h : HWLoop K C size nc st P tbl)
    (hm : HWMadd K size arM mc) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedL K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) (hi : i < st) {g : Prop}
    {c : Nat} {z z' : Int} {s : State} (hc : c < nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - z'))
    (hI : HInvZ K C base size P s₀ s g z c) (hx' : s.gpr .x21 = BitVec.ofNat 64 i) (hE : HEntZ K C base P s z') :
    WP isa (K.weaveR st (K.maddCallW name mc)) s fun s' =>
      HInvZ K C base size P s₀ s' g (z + z') c ∧ s'.gpr .x21 = BitVec.ofNat 64 i ∧
        HEntZ K C base P s' (hDig B K.w st c i) := by
  have hO := h.O
  have hV := h.V
  have hn := hI.scr.nowrap
  have hL := hO.lay
  have hsum := h.sum
  have hA := hO.A
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain ⟨hE3, hap⟩ := combLay_E hL.comb hA
  dsimp only [TCombCfg.toComb] at hE3 hap
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  obtain hF' := hF.of_unch hL h.kb hs₀ hM₀ hI.unch hI.syms (by rw [hI.keep.rd, hI.keep.wr])
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by
      have := hL.w; omega_using [this])) (by decide)
  obtain hHe : K.H % 2 = 0 := by
    have := hL.w
    unfold TCombCfg.H; rw [show K.w - 1 = (K.w - 2) + 1 by omega_using [this], Nat.pow_succ]; omega_using []
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain hmag : hIdx B K.w st c i + 1 ≤ K.H := by omega_using [hidx, hHd]
  obtain ⟨hreg, hout⟩ := rowW_ok (s := s) hV hF'.tbl hF.out (c := c) hc
  obtain b₁ := hI.x19
  obtain k₁ : Keeps [.x19] s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  obtain sy₁ : s.syms = s.syms := rfl
  obtain hs₁ := hI.scr
  have hm₁ : s.mem = s.mem := rfl
  unfold TCombCfg.weaveR
  refine WP.seq (WP.mono_syms (prepR_ok (B := B) (T := T) hO hs₁ hi (c := c) hc b₁ hx' hF'.bits hF'.tsym)
    fun s₂ ⟨x21₂, x19₂, v19₂, v28₂, v18₂, k₂, sy₂'⟩ _ => ?_)
  have hm₂ : s₂.mem = s.mem := by rw [k₂.mem, hm₁]
  obtain hs₂ := hs₁.of_keeps k₂ (by decide)
  obtain hn4 := hm.ck.n4
  obtain hcl : ∀ r ∈ [Reg.x2, .x3, .x4, .x16, .x17, .x21, .x5, .x19, .x30], r ∈ tcombClob K.M.n := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain h9 : K.M.n ≤ 9 := by omega_using [hn4]
    obtain hsub := fun r (hr : r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x9, .x16, .x17]) =>
      tcombClob_sub _ h9 r (List.mem_append_left _ hr)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsub _ (by decide)
    · exact hsub _ (by decide)
    · exact hsub _ (by decide)
    · exact hsub _ (by decide)
    · exact hsub _ (by decide)
    · simp [tcombClob]
    · exact hsub _ (by decide)
    · exact combClob_tcombClob _ (by simp [combClob])
    · simp [tcombClob]
  obtain hlk : ∀ r ∈ linkRegs, r ∈ [Reg.x2, .x3, .x4, .x16, .x17, .x21, .x5, .x19, .x30] := by decide
  obtain hk₂ : ∀ r ∈ [Reg.x2, .x3, .x4, .x16, .x17, .x21, .x5, .x19], r ∈ [Reg.x2, .x3, .x4, .x16, .x17, .x21, .x5, .x19, .x30] := by decide
  -- What the call's entry keeps.
  obtain hgu : ∀ r, r ∉ tcombClob K.M.n → (maddEntry s₂).gpr r = s.gpr r := fun r hr => by
    rw [maddEntry_gpr _ (fun hm => hr (hcl r (hlk r hm))), k₂.gpr _ (fun hm => hr (hcl r (hk₂ r hm))),
      k₁.gpr _ (fun hm => hr (hcl r (by simp only [List.mem_singleton] at hm; subst hm; simp)))]
  obtain hu21 : (maddEntry s₂).gpr .x21 = T + BitVec.ofNat 64 (c * K.tblBytes) := by
    rw [maddEntry_gpr _ (by decide), x21₂]
  obtain hu19 : (maddEntry s₂).gpr .x19 = BitVec.ofNat 64 (c + 4096 * i) := by
    rw [maddEntry_gpr _ (by decide), x19₂]
  obtain hsu : Scr (maddEntry s₂) base size :=
    ⟨by rw [maddEntry_gpr _ (by decide)]; exact hs₂.x0, hs₂.wr, hs₂.nowrap, hs₂.enc⟩
  obtain hrdwr : (maddEntry s₂).rd ++ (maddEntry s₂).wr = s.rd ++ s.wr := by
    show s₂.rd ++ s₂.wr = _; rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]
  obtain hsyu : (maddEntry s₂).syms = s.syms := by
    show s₂.syms = _; rw [sy₂', sy₁]
  obtain hH16 : 16 * K.M.n * K.H ≤ 65536 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hn4) hHle) (by decide)
  -- The woven addition, from the call's entry.
  refine WP.seq (maddCallW_ok K ?_)
  refine WP.mono (wovenMadd_ok K hm.ck hsu hu21 hmag hHe hH16 (by omega_using [hHle])
    (by rw [maddEntry_v _ (by decide)]; exact v18₂) (by rw [maddEntry_v _ (by decide)]; exact v19₂)
    (by rw [maddEntry_v _ (by decide)]; exact v28₂) (by rw [hrdwr]; exact hreg) hout
    (Q := fun t => HInvZ K C base size P s₀ t g (z + z') (c + 4096 * i) ∧
      ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal t.mem base x K.M.n = wordsVal s.mem base x K.M.n)
    fun q qm qg qrd qwr qsp qsy => ?_) fun t ⟨⟨It, Et⟩, acc, _, t19, t30, t18, t28, t21⟩ => ⟨t30, ?_⟩
  · -- `A += E`.
    rw [← hm.blk]
    have qm' : q.mem = s.mem := qm.trans hm₂
    obtain hsq : Scr q base size := ⟨by rw [qg]; exact hsu.x0, by rw [qwr]; exact hsu.wr, hsu.nowrap, hsu.enc⟩
    obtain Eq := hE.of_eq (t := q) fun x _ => by rw [qm']
    refine WP.mono (zsumF_ok hm.ar hL hA hO.law h.ord hV.hamb.onP hV.unit hI hsq (by rw [qm']; exact Unch.refl _ _ _)
      ⟨fun r hr => by rw [qg, hgu r hr], by rw [qrd]; show s₂.rd = _; rw [k₂.rd, k₁.rd],
        by rw [qwr]; show s₂.wr = _; rw [k₂.wr, k₁.wr], by rw [qsp]; show s₂.sp = _; rw [k₂.sp, k₁.sp]⟩
      (by rw [qg, hu19]) Eq.lt Eq.rep Eq.z (by rw [qsy, hsyu]) hsafe) fun t ⟨It, Et⟩ =>
      ⟨It, fun x hx => by rw [Et x hx, qm']⟩
  -- The selection's accumulators to `E`, then comb `j - 1`'s entry negated.
  obtain It' := It.write30 ((t.v .v29).extractLsb' 0 64)
  unfold TCombCfg.finR
  rw [WP.block_append_iff]
  obtain hidx1 : 1 ≤ hIdx B K.w st c i + 1 := by omega_using []
  refine WP.mono_syms (storeW_ok K hm.ck.n2 It'.scr (a := hIdx B K.w st c i + 1) (r := maddEntry s₂)
    (tb := .x21) (fun i' hi' => by rw [show (t.write .x .x30 _).v = t.v from rfl, acc i' hi']; simp only [hidx1, ↓reduceIte])
    (hE3 _ (by simp)).1 (hE3 _ (by simp)).1 ⟨hL.e16.1, hL.e16.2 hm.ck.n2⟩ hap.1)
    fun sS ⟨exS, eyS, kS, vS, US, hsS⟩ syS => ?_
  obtain IS' : HInvZ K C base size P s₀ sS g (z + z') (c + 4096 * i) :=
    It'.entry hL hsS (US.mono fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h <;> simp [h])
      (kS.mono fun _ h => absurd h List.not_mem_nil) (by rw [kS.gpr _ List.not_mem_nil]; exact It'.x19) syS
  rw [WP.block_append_iff]
  refine WP.mono_syms (unpackR_ok (c := c) (i := i) (by omega_using [hc, hsum]) (by omega_using [hi, hsum]) IS'.x19)
    fun sU ⟨x21U, x19U, kU⟩ syU => ?_
  obtain IS := IS'.of_keeps kU (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact x21_tcombClob _
    · exact combClob_tcombClob _ (by simp [combClob])) (by decide) x19U syU
  rw [← kU.mem] at US exS eyS
  obtain hFS := hF.of_unch hL h.kb hs₀ hM₀ IS.unch IS.syms (by rw [IS.keep.rd, IS.keep.wr])
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain ⟨hentx, henty⟩ := tbl_entry hF'.tbl hV.hamb.len hV.hamb.lenH (j := c) hc
    (m := hIdx B K.w st c i) hidx
    (Nat.lt_trans (Nat.mod_lt _ hp0) hO.pn) (Nat.lt_trans (Nat.mod_lt _ hp0) hO.pn)
  rw [← hHd, ← TCombCfg.tblBytes] at hentx henty
  simp only [Nat.add_sub_cancel] at exS eyS
  rw [show (maddEntry s₂).mem = s.mem from hm₂, hu21] at exS eyS
  -- `E.z` is unchanged since `s`.
  obtain ezS : wordsVal sU.mem base K.E.z K.M.n = wordsVal s.mem base K.E.z K.M.n := by
    rw [US.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hap.2.1.symm
        · exact hap.2.2.symm) (by have := (hE3 K.E.z (by simp)).1; omega_using [this, hn]),
      show (t.write .x .x30 _).mem = t.mem from rfl, Et _ (by simp)]
  refine WP.mono_syms (hnegByW_ok hO hV (.inr h.quiet.2) IS.scr IS.mod (c := c) hc IS.x19 hFS.bits hFS.zero
    (by rw [exS, hentx]) (by rw [eyS, henty]) (by show toM _ _ _ = _; rw [ezS]; exact hE.z)
    (by rw [ezS]; exact hE.lt _ (by simp)) (sg := K.hsignMaskR st)
    (fun hs' hx' he hb' => hsignMaskR_ok K hs' (by have := hL.w; omega_using [this]) hO.ws hi (hO.bits hc).1
      (hO.bits hc).2.2 (hO.bits hc).2.1 hx' (he.trans x21U) hb'))
    fun s' ⟨EP, ez', e21⟩ sy' => ⟨IS.entry hL EP.scr EP.unch EP.keep (by rw [EP.x19]; exact IS.x19) sy',
      e21.trans x21U, ⟨EP.lt, EP.rep, ez'⟩⟩

/-! ## The combs of a round -/

/-- The fixed values and the safety, for the comb from `s₀`. -/
structure WCtx (K : TCombCfg) (C : Curve) (base : Addr) (size nc st : Nat) (P : Point C)
    (tbl : List (List (Nat × Nat))) (s₀ : State) (B : Nat)
    (T : Addr) (g : Prop) : Prop where
  h : HWLoop K C size nc st P tbl
  scr : Scr s₀ base size
  mod : ModOkA K.M size C.p s₀.mem base
  fix : HFixedL K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)
  safe : g → SafeDown C B K.w nc st

/-- Before comb `c`'s addition in round `i` (`x19 = c`, `x21 = i`), its entry in `E`. -/
structure WInv (K : TCombCfg) (C : Curve) (base : Addr) (size nc st : Nat) (P : Point C) (B : Nat) (s₀ s : State)
    (g : Prop) (i c : Nat) : Prop where
  z : HInvZ K C base size P s₀ s g (lSum B K.w st nc i (c + 1)) c
  x21 : s.gpr .x21 = BitVec.ofNat 64 i
  e : HEntZ K C base P s (hDig B K.w st c i)

variable {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
  {tbl : List (List (Nat × Nat))} {s₀ : State} {g : Prop} {wv : Prog isa}

theorem lSum_step {w i j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ nc) :
    lSum B w st nc i j + hDig B w st (j - 1) i = lSum B w st nc i (j - 1) := by
  rw [lSum, lSum, hPartT_step h1 h2]; omega_using []

/-- The next comb: `c`'s entry added, `c - 1`'s in `E`. -/
theorem stepR_ok (X : WCtx K C base size nc st P tbl s₀ B T g)
    (hW : WeaveOk K C base size nc st P B s₀ wv) {i c : Nat} (hi : i < st)
    (hc1 : 1 ≤ c) (hc : c < nc) (hl : c + 1 < nc ∨ i + 1 < st) {s : State}
    (hI : WInv K C base size nc st P B s₀ s g i c) :
    WP isa (TCombCfg.stepR wv) s fun s' => WInv K C base size nc st P B s₀ s' g i (c - 1) := by
  have hsum := X.h.sum
  unfold TCombCfg.stepR
  refine WP.seq (WP.mono_syms (decCounter_ok s hc1 (by omega_using [hc, hsum]) hI.z.x19) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_)
  refine WP.mono (hW hi (c := c - 1) (by omega_using [hc])
    (fun hg => by
      have := X.safe hg i hi (c + 1) (by omega_using []) (by omega_using [hc]) hl
      rw [Nat.add_sub_cancel] at this; exact this)
    (hI.z.of_keeps k₁ (fun r hr => counters_clob _ r (List.mem_cons_of_mem _ hr)) (by decide) b₁ sy₁)
    (by rw [k₁.gpr _ (by decide)]; exact hI.x21) (hI.e.of_eq fun x _ => by rw [k₁.mem]))
    fun s' ⟨I, x, E⟩ => ⟨?_, x, E⟩
  have e := lSum_step (B := B) (st := st) (nc := nc) (w := K.w) (i := i) (j := c + 1) (by omega_using [])
    (by omega_using [hc])
  rw [Nat.add_sub_cancel] at e
  rw [e] at I
  rw [Nat.sub_add_cancel hc1]; exact I

/-- The combs of round `i` below comb `c`. -/
theorem stepsR_ok (X : WCtx K C base size nc st P tbl s₀ B T g)
    (hW : WeaveOk K C base size nc st P B s₀ wv) {i c : Nat} (hi : i < st)
    (hc1 : 1 ≤ c) (hc : c < nc) (hl : c + 1 < nc ∨ i + 1 < st) {s : State}
    (hI : WInv K C base size nc st P B s₀ s g i c) :
    WP isa (.loop (TCombCfg.stepR wv) (.nonzero .x .x19)) s fun s' =>
      WInv K C base size nc st P B s₀ s' g i 0 := by
  have hsum := X.h.sum
  exact countLoop_ok (n := c) (Inv := fun j s => WInv K C base size nc st P B s₀ s g i j) (by omega_using [hc, hsum])
    (fun j s h1 h2 I => WP.mono (stepR_ok X hW hi h1 (by omega_using [h2, hc])
      (by omega_using [h2, hl]) I) fun _ I' => ⟨I', I'.z.x19⟩)
    (fun _ I => I) hc1 hI

/-- Comb `0`'s addition in round `i`, woven with the selection of comb `c`'s entry of round `i'`. -/
theorem lastR_ok (X : WCtx K C base size nc st P tbl s₀ B T g)
    (hW : WeaveOk K C base size nc st P B s₀ wv) {i i' c : Nat} (hi : i < st)
    (hi' : i' < st) (hc : c < nc) {s : State}
    (hI : HInvZ K C base size P s₀ s g (lSum B K.w st nc i 1) c) (hx : s.gpr .x21 = BitVec.ofNat 64 i')
    (hE : HEntZ K C base P s (hDig B K.w st 0 i)) :
    WP isa wv s fun s' =>
      HInvZ K C base size P s₀ s' g (hHi B K.w st nc i) c ∧ s'.gpr .x21 = BitVec.ofNat 64 i' ∧
        HEntZ K C base P s' (hDig B K.w st c i') := by
  have h3 := X.h.nc3
  refine WP.mono (hW hi' hc
    (fun hg => X.safe hg i hi 1 (Nat.le_refl _) (by omega_using [h3]) (by omega_using [h3])) hI hx hE)
    fun s' ⟨I, x, E⟩ => ⟨?_, x, E⟩
  have e := lSum_step (B := B) (st := st) (nc := nc) (w := K.w) (i := i) (j := 1) (Nat.le_refl _) (by omega_using [h3])
  have e0 : lSum B K.w st nc i 0 = hHi B K.w st nc i := by
    rw [lSum, hPartT_zero, hHi_step (r := i) hi]; exact Int.add_comm _ _
  rw [show (1 : Nat) - 1 = 0 from rfl, e0] at e
  change HInvZ K C base size P s₀ s' g (lSum B K.w st nc i 1 + hDig B K.w st 0 i) c at I
  rw [e] at I; exact I

/-! ## The rounds -/

/-- The rest of round `i ≥ 1` and the doubling. -/
theorem roundR_ok {ar : Mod → List FOp → Prog isa} {R : List Reg}
    (har : FieldCompilerOn K.M C R ar size) (hR : ∀ r ∈ R, r ∈ tcombClob K.M.n ∧ r ≠ .x19)
    (X : WCtx K C base size nc st P tbl s₀ B T g)
    (hW : WeaveOk K C base size nc st P B s₀ wv) {i c : Nat} (hi1 : 1 ≤ i) (hi : i < st)
    (hc1 : 1 ≤ c) (hc : c < nc) (hl : c + 1 < nc ∨ i + 1 < st) {s : State}
    (hI : WInv K C base size nc st P B s₀ s g i c) :
    WP isa (K.roundR ar st wv) s fun s' =>
      WInv K C base size nc st P B s₀ s' g (i - 1) (nc - 1) := by
  have hsum := X.h.sum
  have h3 := X.h.nc3
  have hO := X.h.O
  have hL := hO.lay
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) X.h.V.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  unfold TCombCfg.roundR
  rw [X.h.Jdiv]
  refine WP.seq (WP.mono (stepsR_ok X hW hi hc1 hc hl hI) fun s₁ I₁ => ?_)
  refine WP.seq (WP.mono_syms (nextRound_ok s₁ (v := nc - 1) hi1 (by omega_using [hi, hsum]) I₁.x21
    (by omega_using [hsum])) fun s₂ ⟨a₂, b₂, k₂⟩ sy₂ => ?_)
  refine WP.seq (WP.mono (lastR_ok X hW hi (i' := i - 1) (by omega_using [hi]) (c := nc - 1)
    (by omega_using [h3]) (I₁.z.of_keeps k₂ (counters_clob _) (by decide) b₂ sy₂) a₂
    (I₁.e.of_eq fun x _ => by rw [k₂.mem])) fun s₃ ⟨I₃, x₃, E₃⟩ => ?_)
  refine WP.seq (WP.mono_syms (packR_ok I₃.x19 x₃) fun s₄ ⟨b₄, k₄⟩ sy₄ => ?_)
  have I₄ := I₃.of_keeps k₄ (fun r hr => counters_clob _ r (List.mem_cons_of_mem _ hr)) (by decide) b₄ sy₄
  obtain hF₄ := X.fix.of_unch hL X.h.kb X.scr X.mod I₄.unch I₄.syms (by rw [I₄.keep.rd, I₄.keep.wr])
  refine WP.seq (WP.mono (dblInvF_ok hL hO.A hO.law X.h.V.hamb.onP X.h.V.unit har hR hF₄.a
    (hF₄.ro_lt _ (by tcomb_mem)) I₄) fun s₅ ⟨I₅, E₅⟩ => ?_)
  refine WP.mono_syms (unpackR_ok (c := nc - 1) (i := i - 1) (by omega_using [hsum]) (by omega_using [hi, hsum]) I₅.x19)
    fun s₆ ⟨a₆, b₆, k₆⟩ sy₆ => ⟨?_, a₆, E₃.of_eq fun x hx => by rw [k₆.mem, E₅ x hx, k₄.mem]⟩
  have I₆ := I₅.of_keeps k₆ (counters_clob _) (by decide) b₆ sy₆
  have e : lSum B K.w st nc (i - 1) (nc - 1 + 1) = 2 * hHi B K.w st nc i := by
    rw [Nat.sub_add_cancel (by omega_using [h3]), lSum, hPartT_top, Int.add_zero, Nat.sub_add_cancel hi1]
  rw [e]; exact I₆

/-! ## The comb -/

/-- Comb `c`'s entry of round `i` in `E`, by the selection alone (`hentryBy_ok`). -/
theorem entryR_ok (h : HWLoop K C size nc st P tbl) {i c : Nat} (hi : i < st) (hc : c < nc) {s : State}
    (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base)
    (hF : HFixedL K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hx : s.gpr .x19 = BitVec.ofNat 64 c) (hx' : s.gpr .x21 = BitVec.ofNat 64 i) :
    WP isa (K.entryR st) s fun s' => HEntryPost K C base size (zmul (hDig B K.w st c i) P) s s' ∧
      tmv C K.M.n base s' K.E.z = 1 ∧ s'.gpr .x21 = BitVec.ofNat 64 i ∧ s'.syms = s.syms := by
  have hO := h.O
  have hw := hO.lay.w
  obtain ⟨hwi, hst4, hNb⟩ := hO.bits hc
  unfold TCombCfg.entryR
  exact WP.seq (WP.mono_syms (hentryBy_ok (B := B) hO (selectL_ok K hO.n8 hO.xy) h.V hs hM
      (hdigitR_ok K hs (by omega_using [hw]) hw.2 hO.ws hi hwi hNb hst4 hx hx' hF.bits)
      (sg := K.hsignMaskR st)
      (fun hs' hx₁ hk hb' => hsignMaskR_ok K hs' (by omega_using [hw]) hO.ws hi hwi hNb hst4 hx₁
        (by rw [hk _ (.inr h.quiet)]; exact hx') hb')
      hc hx hF.bits hF.zero hF.tsym hF.tbl hF.out)
    fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ h₃ sy₃ => WP.mono_syms h₃ fun s₄ ⟨E₄, z₄, q₄⟩ sy₄ =>
      ⟨E₄, z₄, by rw [q₄ _ h.quiet, hx'], by rw [sy₄, sy₃, sy₂]⟩))

/-- `[hHi 0]P` into `A`, in homogeneous coordinates where `g` holds (`SafeDown`), from the bits of `B` at
`K.bits` (`w J` of them), with `a R mod p` in `S.a`; only `tcombClob` and `tcombW` change. -/
theorem combLWith_ok {ar : Mod → List FOp → Prog isa} {R : List Reg}
    (har : FieldCompilerOn K.M C R ar size) (hR : ∀ r ∈ R, r ∈ tcombClob K.M.n ∧ r ≠ .x19) {s : State}
    (X : WCtx K C base size nc st P tbl s B T g)
    (hW : WeaveOk K C base size nc st P B s wv) :
    WP isa (K.combLWith ar wv st) s fun s' => KeepRegs (tcombClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P)) := by
  have h := X.h
  have hs := X.scr
  have hM := X.mod
  have hsum := h.sum
  have h3 := h.nc3
  have h2 := h.st2
  have hO := h.O
  have hL := hO.lay
  have hn := hs.nowrap
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) h.V.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  unfold TCombCfg.combLWith
  rw [h.Jdiv]
  refine WP.seq (WP.mono_syms (setCounters_ok s (u := st - 1) (v := nc - 1) (by omega_using [hsum])
    (by omega_using [hsum])) fun s₁ ⟨a₁, b₁, k₁⟩ sy₁ => ?_)
  have hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.mem
  have hF₁ := X.fix.of_unch hL h.kb hs hM (s := s₁) (by rw [hm₁]; exact Unch.refl _ _ _) sy₁ (by rw [k₁.rd, k₁.wr])
  -- The first entry, loaded.
  refine WP.seq (WP.mono (entryR_ok h (i := st - 1) (c := nc - 1) (by omega_using [h2]) (by omega_using [h3]) hs₁
    (by rw [hm₁]; exact hM) hF₁ b₁ a₁) fun s₂ ⟨E₂, z₂, a₂, sy₂⟩ => ?_)
  have U₂ : Unch base (combW K.toComb) s.mem s₂.mem := by rw [← hm₁]; exact E₂.unch.mono fun w hw => hEW w hw
  have hM₂ := hM.unch U₂ (combW_mo hL.comb hM) hn
  refine WP.seq (WP.mono (WP.keepsReg (loadE_ok (K := K) hL hO.A E₂.scr hM₂ (E₂.x19.trans b₁) E₂.lt E₂.rep z₂ (g := g))
    h.load) fun s₃ ⟨L₃, q₃⟩ => ?_)
  have I₃ : HInvZ K C base size P s s₃ g (hDig B K.w st (nc - 1) (st - 1)) (nc - 1) :=
    ⟨L₃.scr, L₃.x19, (((Keeps.regs k₁).mono (counters_clob _)).trans E₂.keep).trans L₃.keep,
      ((U₂.mono fun w hw => List.mem_append_left _ hw).trans L₃.unch).mono fun _ hw => (List.mem_append.mp hw).elim id id,
      L₃.mod, L₃.lt, L₃.rep, L₃.syms.trans (sy₂.trans sy₁)⟩
  -- The second.
  refine WP.seq (WP.mono_syms (decCounter_ok s₃ (j := nc - 1) (by omega_using [h3]) (by omega_using [hsum]) I₃.x19)
    fun s₄ ⟨b₄, k₄⟩ sy₄ => ?_)
  have I₄ := I₃.of_keeps k₄ (fun r hr => counters_clob _ r (List.mem_cons_of_mem _ hr)) (by decide) b₄ sy₄
  obtain hF₄ := X.fix.of_unch hL h.kb hs hM I₄.unch I₄.syms (by rw [I₄.keep.rd, I₄.keep.wr])
  have a₄ : s₄.gpr .x21 = BitVec.ofNat 64 (st - 1) := by
    rw [k₄.gpr _ (by decide)]; exact q₃.trans a₂
  refine WP.seq (WP.mono (entryR_ok h (i := st - 1) (c := nc - 1 - 1) (by omega_using [h2]) (by omega_using [h3])
    I₄.scr I₄.mod hF₄ b₄ a₄) fun s₅ ⟨E₅, z₅, a₅, sy₅⟩ => ?_)
  have e₁ : lSum B K.w st nc (st - 1) (nc - 1 - 1 + 1) = hDig B K.w st (nc - 1) (st - 1) := by
    have := lSum_step (B := B) (st := st) (nc := nc) (w := K.w) (i := st - 1) (j := nc) (by omega_using [h3])
      (Nat.le_refl _)
    rw [Nat.sub_add_cancel (by omega_using [h3]), ← this, lSum, hPartT_top, Nat.sub_add_cancel (by omega_using [h2]),
      hHi_top]
    omega_using []
  have I₅ : WInv K C base size nc st P B s s₅ g (st - 1) (nc - 1 - 1) :=
    ⟨by rw [e₁]; exact I₄.entry hL E₅.scr E₅.unch E₅.keep (E₅.x19.trans b₄) sy₅, a₅, ⟨E₅.lt, E₅.rep, z₅⟩⟩
  -- The rounds but the last.
  refine WP.seq (WP.mono (countLoopR_ok (r := .x21) (n := st - 1) (Inv := fun i t => ∃ c, 1 ≤ c ∧ c < nc ∧
      (c + 1 < nc ∨ i + 1 < st) ∧ WInv K C base size nc st P B s t g i c)
    (Q := fun t => ∃ c, 1 ≤ c ∧ c < nc ∧ WInv K C base size nc st P B s t g 0 c) (by omega_using [hsum])
    (fun i t h1 h2' ⟨c, c1, c2, c3, I⟩ => WP.mono (roundR_ok har hR X hW h1 (by omega_using [h2', h2])
      c1 c2 c3 I) fun _ I' => ⟨⟨nc - 1, by omega_using [h3], by omega_using [h3], .inr (by omega_using [h1, h2', h2]), I'⟩,
        I'.x21⟩)
    (fun t ⟨c, c1, c2, _, I⟩ => ⟨c, c1, c2, I⟩) (by omega_using [h2])
    ⟨nc - 1 - 1, by omega_using [h3], by omega_using [h3], .inl (by omega_using [h3]), I₅⟩)
    fun s₆ ⟨c, c1, c2, I₆⟩ => ?_)
  -- The last.
  refine WP.seq (WP.mono (stepsR_ok X hW (i := 0) (by omega_using [h2]) c1 c2 (.inr (by omega_using [h2])) I₆)
    fun s₇ I₇ => ?_)
  refine WP.seq (WP.mono (lastR_ok X hW (i := 0) (i' := 0) (by omega_using [h2]) (by omega_using [h2])
    (c := 0) (by omega_using [h3]) I₇.z I₇.x21 I₇.e) fun s₈ ⟨I₈, _, _⟩ => ?_)
  exact outZW_ok hL har hR hO.A hO.law h.V.unit h.V.one_lt h.V.one hO.pn hs hM X.fix.zero I₈ rfl

/-- `combLWith_ok`, for additions woven whole with the selection's pass (`weaveR_ok`). -/
theorem combLW_ok {ar arM : Mod → List FOp → Prog isa} {R : List Reg} {name : String} {mc : List Instr}
    (har : FieldCompilerOn K.M C R ar size) (hR : ∀ r ∈ R, r ∈ tcombClob K.M.n ∧ r ≠ .x19) {s : State}
    (X : WCtx K C base size nc st P tbl s B T g) (hm : HWMadd K size arM mc) :
    WP isa (K.combLW ar (K.maddCallW name mc) st) s fun s' => KeepRegs (tcombClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P)) :=
  combLWith_ok har hR X fun hi hc hsafe hI hx hE => weaveR_ok (name := name) X.h hm X.scr X.mod X.fix hi hc hsafe hI hx hE

end VG.Proof.Weierstrass.AArch64
