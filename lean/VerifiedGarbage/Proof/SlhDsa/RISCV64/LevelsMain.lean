module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Sz
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Tree
public import VerifiedGarbage.Proof.SlhDsa.LevelsSpec
public import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
public import VerifiedGarbage.Proof.SlhDsa.Fld
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.ReadHalves
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.ForsSpec

-- separate module: `LevelsCT` runs the taint analysis, which needs a `meta import` of each of its imports;
-- keeping the correctness proofs here keeps them out of that.

/-!
# SLH-DSA on RISC-V: `levels` meets its contract

The RISC-V counterpart of AArch64's `LevelsBase.lean`, `LevelsScan.lean`,
`LevelsGroup.lean`, `LevelsHeight.lean` and `LevelsMain.lean`
(`Proof/SlhDsa/AArch64/`), in one module:

* the facts of the entry state the proof uses (`Entry`), what holds at
  every point of the code (`Base`: the registers that hold `scratch` and the
  nodes, the callee-saved registers `levels` never writes, the caller's
  registers and the parameters in frame 3, and the frame of what the
  function may change), the prologue (`pro_ok`) and the alignment of the
  three shifted values to the first height (`align_ok`);
* the scan of a height (`scan_ok`, as `pick`: `scan_pick`), whose masked
  XORs into the authentication path, at any address, are
  `Blocks.xorWordsU_ok`'s;
* lane `k` of the lanes `A` set up for node `j + k` of height `z + 1`
  (`lane_ok`), the four lanes (`lanes_ok`), the call of `thash4` on them by
  its contract (`lcall_ok`, through `WP.callAny`, for any `thash4` that meets
  it within `t4Stack` bytes of stack), the copy of its outputs to the nodes
  (`out_ok`): a group (`group_ok`);
* the loop of the groups of a height (`level_ok`): the nodes of height
  `z + 1` from those of height `z` (`step`), written over the first of them;
  a height (`height_ok`): the scan (`scan_part`), the halving (`halve_ok`),
  the groups; the loop of the heights (`heights_ok`), the restore of the
  caller's registers, and the whole function (`levels_correct`): from a
  state satisfying `levelsContract`'s precondition, it returns in a state
  satisfying its postcondition, keeping what the calling convention keeps.
  It takes the stack its `thash4` takes (`levels_sdepth`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Levels

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64

/-! ## The layout, as numbers -/

theorem oSave3_eq (i : Nat) : Layout.oSave 3 i = 384 + 8 * i := rfl
theorem oVar3_eq (i : Nat) : Layout.oVar 3 i = 472 + 8 * i := rfl
theorem oFrame3_eq : Layout.oFrame 3 = 384 := rfl
theorem frameLen_eq : Layout.frameLen = 128 := rfl
theorem nodeSlots_eq : Layout.nodeSlots = 520 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 29984 := rfl
theorem strideA_eq : Layout.strideA = 128 := rfl
theorem oA_eq : Layout.oA = 1024 := rfl
theorem var_eq (i : Nat) : Tree.var i = 472 + 8 * i := rfl

/-! ## Words -/

theorem sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_using [hb, ha]

theorem shr1 {x : Nat} (hx : x < 2 ^ 64) : BitVec.ofNat 64 x >>> 1 = BitVec.ofNat 64 (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega_using [hx])]

theorem div_pow_succ (x m : Nat) : x / 2 ^ m / 2 = x / 2 ^ (m + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem sub_ne_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = !decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := fun e => h (by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      have h0 : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0] at this
      omega_using [this, ha, hb])
    rw [decide_eq_false h]; simpa using this

/-- A loop's condition, `t0 ≠ 0`, for `t0 = a - b`. -/
theorem eval_nz {s : State} {a b : Nat} (h : s.gpr .t0 = BitVec.ofNat 64 a - BitVec.ofNat 64 b) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) : isa.eval (.nonzero .t0) s = some (!decide (a = b)) := by
  rw [eval_nonzero, h, sub_ne_zero ha hb]

theorem readW_ofNat (m : Mem) (a : Addr) : m.readW a 64 = BitVec.ofNat 64 (m.readW a 64).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The entry state -/

variable (p : Params)

/-- What the proof uses of the entry state `σ`: `scratch` `S`, the
authentication path `AU`, `idx`, the number `c = 2^h` of nodes, the first
height `z₀`, and the parameters of frame 3. -/
structure Entry (σ : State) (S AU : Addr) (idx c h z₀ : Nat) (pkSeed a16 : List Byte) : Prop where
  a0 : σ.gpr .a0 = S
  a1 : σ.gpr .a1 = at' S Layout.oN
  a2 : σ.gpr .a2 = BitVec.ofNat 64 c
  a3 : σ.gpr .a3 = BitVec.ofNat 64 z₀
  a4 : σ.gpr .a4 = AU
  a5 : σ.gpr .a5 = BitVec.ofNat 64 idx
  reg : Regions σ S [] ⟨AU, h * p.n⟩
  env : Env p σ.mem S pkSeed a16
  h_pos : 1 ≤ h
  h_le : z₀ + h ≤ 14
  cnt : c = 2 ^ h
  cap : (c + 8) * p.n ≤ 32 * Layout.nodeSlots
  idx32 : idx < 2 ^ 32
  v0 : (varAt σ.mem S 3 0).toNat < 2 ^ 32
  v1 : (varAt σ.mem S 3 1).toNat < 2 ^ 32
  v2 : (varAt σ.mem S 3 2).toNat < 2 ^ 32
  v3 : (varAt σ.mem S 3 3).toNat < 2 ^ 32

/-- What `levels` may change: the contract's, and the path. -/
abbrev lch (S AU : Addr) (c h : Nat) (sp : Addr) : List Region :=
  levelsChanges p S (at' S Layout.oN) c ++ [⟨AU, h * p.n⟩, below sp t4Stack]

/-- The callee-saved registers `levels` never writes. -/
abbrev KR : List Reg := [.s0, .s1, .s11]

/-- The callee-saved registers `levels` keeps fixed: `scratch`, the nodes, and `KR`. -/
abbrev LR : List Reg := [.s2, .s3, .s0, .s1, .s11]

variable {p} {σ : State} {S AU : Addr} {idx c h z₀ : Nat} {pkSeed a16 : List Byte}

/-- What holds at every point of the code, from the entry state `σ`. -/
structure Base (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  s2 : s.gpr .s2 = S
  s3 : s.gpr .s3 = at' S Layout.oN
  keep : ∀ r ∈ KR, s.gpr r = σ.gpr r
  saved : ∀ i (hi : i < Tree.saved.length), s.mem.readW (at' S (Layout.oSave 3 i)) 64 = σ.gpr Tree.saved[i]
  vars : ∀ i < 4, s.mem.readW (at' S (Layout.oVar 3 i)) 64 = σ.mem.readW (at' S (Layout.oVar 3 i)) 64
  frame : Frame (lch p S AU c h σ.sp) σ.mem s.mem

namespace Entry

variable (hE : Entry p σ S AU idx c h z₀ pkSeed a16)
include hE

theorem scr_fit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hE.reg.scr_fit; simpa [scratchLen] using this

theorem scr_mem {s : State} (hw : s.wr = σ.wr) : (⟨S, 65536⟩ : Region) ∈ s.wr := by
  rw [hw]; exact regions_scr hE.reg

/-- A range of `scratch` is writable. -/
theorem inScr {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) : InRegions s.wr (at' S o) n :=
  in_scr (hE.scr_mem hw) h

theorem inScr' {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (s.rd ++ s.wr) (at' S o) n :=
  in_scr' (hE.scr_mem hw) h

/-- A place in `scratch` is 8-byte aligned. -/
theorem al {o : Nat} (ho : o < 65536) (h8 : o % 8 = 0) : (at' S o).toNat % 8 = 0 :=
  al_at hE.reg.scr_al (by have := hE.scr_fit; omega_using [this, ho]) h8

theorem al4 {o : Nat} (ho : o < 65536) (h4 : o % 4 = 0) : (at' S o).toNat % 4 = 0 :=
  al4_at hE.reg.scr_al (by have := hE.scr_fit; omega_using [this, ho]) h4

/-- The stack the permutation uses is apart from `scratch`. -/
theorem stk : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩ := hE.reg.stk_scr

/-- A range of the path is writable. -/
theorem inAU {s : State} (hw : s.wr = σ.wr) {o n : Nat} (hl : o + n ≤ h * p.n) (hn : 0 < n) :
    InRegions s.wr (AU + BitVec.ofNat 64 o) n :=
  ⟨⟨AU, h * p.n⟩, by rw [hw]; exact regions_out hE.reg, Offset.contains_base AU hl (by
    have hf := hE.reg.out_fit; simp only at hf; omega_using [hf, hl, hn])⟩

/-- A range of the path and one of `scratch` below `oSigTmp`. -/
theorem dAU {o l a m : Nat} (hl : o + l ≤ h * p.n) (ha : a + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨AU + BitVec.ofNat 64 o, l⟩ ⟨at' S a, m⟩ :=
  (hE.reg.out_scr.sub_left (Offset.sub_base AU hl)).sub_right (Offset.sub_base S ha)

theorem c_le (hz : Sz p) : c ≤ 2 ^ 13 := by
  have := hE.cap; rw [nodeSlots_eq] at this
  have h16 : (c + 8) * 16 ≤ (c + 8) * p.n := Nat.mul_le_mul_left _ hz.n16
  omega_using [this, h16]

theorem nodes_fit : Layout.oN + (c + 8) * p.n ≤ 28960 := by
  have := hE.cap; rw [nodeSlots_eq] at this; rw [oN_eq]; omega_using [this]

end Entry

/-! ## `Base`, through writes -/

/-- The saved registers and the parameters, in frame 3. -/
abbrev frameR (S : Addr) : Region := ⟨at' S 384, 128⟩

theorem lr_kr {r : Reg} (h : r ∈ KR) : r ∈ LR := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- `Base` through a block that changes only registers apart from `LR`. -/
theorem Base.only {hE : Entry p σ S AU idx c h z₀ pkSeed a16} {t t' : State} (hb : Base hE t) {rs : List Reg}
    (ho : Only rs t t') (hrs : ∀ r ∈ LR, r ∉ rs) : Base hE t' :=
  ⟨by rw [ho.rd, hb.rd], by rw [ho.wr, hb.wr], by rw [ho.sp, hb.sp], by rw [ho.gpr _ (hrs _ (by simp)), hb.s2],
    by rw [ho.gpr _ (hrs _ (by simp)), hb.s3], fun r hr => by rw [ho.gpr _ (hrs _ (lr_kr hr)), hb.keep r hr],
    fun i hi => by rw [ho.mem, hb.saved i hi], fun i hi => by rw [ho.mem, hb.vars i hi], by rw [ho.mem]; exact hb.frame⟩

/-- `Base` through a change of memory in ranges of `lch` away from frame 3. -/
theorem Base.ofFrame' {hE : Entry p σ S AU idx c h z₀ pkSeed a16} {t t' : State} (hb : Base hE t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ LR, t'.gpr r = t.gpr r)
    {fs : List Region} (hf : Frame fs t.mem t'.mem) (hs : ∀ r ∈ fs, ∃ R ∈ lch p S AU c h σ.sp, Region.Sub r R)
    (hsv : ∀ r ∈ fs, Region.Disjoint (frameR S) r) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.s2],
    by rw [hg _ (by simp), hb.s3], fun r hr => by rw [hg _ (lr_kr hr), hb.keep r hr],
    fun i hi => by
      have hi' : i < 10 := hi
      rw [readW_frame hf fun r hr => (hsv r hr).sub_left (by
          rw [oSave3_eq]; exact Offset.sub S (by omega_using []) (by omega_using [hi'])), hb.saved i hi],
    fun i hi => by
      rw [readW_frame hf fun r hr => (hsv r hr).sub_left (by
          rw [oVar3_eq]; exact Offset.sub S (by omega_using []) (by omega_using [hi])), hb.vars i hi],
    hb.frame.trans (hf.sub hs)⟩

theorem Base.ofFrame {hE : Entry p σ S AU idx c h z₀ pkSeed a16} {t t' : State} (hb : Base hE t) {rs : List Reg}
    (hk : Keep rs t t') (hrs : ∀ r ∈ LR, r ∉ rs)
    {fs : List Region} (hf : Frame fs t.mem t'.mem) (hs : ∀ r ∈ fs, ∃ R ∈ lch p S AU c h σ.sp, Region.Sub r R)
    (hsv : ∀ r ∈ fs, Region.Disjoint (frameR S) r) : Base hE t' :=
  hb.ofFrame' hk.rd hk.wr hk.sp (fun r hr => hk.gpr r (hrs r hr)) hf hs hsv

/-! ## The prologue -/

/-- The parameters of frame 3, at entry. -/
abbrev capB (σ : State) (S : Addr) : Nat := (varAt σ.mem S 3 0).toNat
abbrev baseA (σ : State) (S : Addr) : Nat := (varAt σ.mem S 3 1).toNat
abbrev tyA (σ : State) (S : Addr) : Nat := (varAt σ.mem S 3 2).toNat
abbrev kpA (σ : State) (S : Addr) : Nat := (varAt σ.mem S 3 3).toNat

/-- The shifted values at the `m`-th step of the alignment, and the other
registers of the prologue. -/
structure SH (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (m : Nat) (t : State) : Prop where
  base : Base hE t
  s4 : t.gpr .s4 = AU
  s5 : t.gpr .s5 = BitVec.ofNat 64 z₀
  s6 : t.gpr .s6 = BitVec.ofNat 64 c
  s8 : t.gpr .s8 = BitVec.ofNat 64 (idx / 2 ^ m)
  s9 : t.gpr .s9 = BitVec.ofNat 64 (capB σ S / 2 ^ m)
  s10 : t.gpr .s10 = BitVec.ofNat 64 (baseA σ S / 2 ^ (m + 1))
  fr : Frame [frameR S] σ.mem t.mem

theorem pro_eq : Tree.pro = saveRegsAt 384 .a0 Tree.saved ++
    ([.addi .s2 .a0 0, .addi .s3 .a1 0, .addi .s6 .a2 0, .addi .s5 .a3 0, .addi .s4 .a4 0, .addi .s8 .a5 0,
      .load .d .s9 .s2 472, .load .d .s10 .s2 480, .shift .srl .d .s10 .s10 1] : List Instr) := rfl

theorem pro_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) : WP isa (.block Tree.pro) σ (SH hE 0) := by
  have hfit := hE.scr_fit
  rw [pro_eq]
  refine saveRegsAt_ok (by decide) (by rw [hE.a0]; exact hE.al (o := 384) (by decide) (by decide))
    (by rw [hE.a0]; exact hE.inScr (o := 384) rfl (by decide)) fun s₁ k₁ hs₁ hf₁ => ?_
  rw [hE.a0, show 8 * Tree.saved.length = 80 from rfl] at hf₁
  rw [hE.a0] at hs₁
  refine wp_mv fun s₂ u₂ => wp_mv fun s₃ u₃ => wp_mv fun s₄ u₄ => wp_mv fun s₅ u₅ => wp_mv fun s₆ u₆ =>
    wp_mv fun s₇ u₇ => ?_
  have O₇ : Only [.s2, .s3, .s6, .s5, .s4, .s8] s₁ s₇ :=
    ((upd_only u₂).trans ((upd_only u₃).trans ((upd_only u₄).trans ((upd_only u₅).trans
      ((upd_only u₆).trans (upd_only u₇)))))).mono (by decide)
  have g₁ : ∀ r, s₁.gpr r = σ.gpr r := fun r => k₁.gpr r (by simp)
  have h2 : s₇.gpr .s2 = S := by
    rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.gpr, g₁, hE.a0]
  have hvars : ∀ i < 4, s₇.mem.readW (at' S (Layout.oVar 3 i)) 64 = σ.mem.readW (at' S (Layout.oVar 3 i)) 64 :=
    fun i hi => by
      rw [O₇.mem]
      exact readW_frame hf₁ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        rw [oVar3_eq]
        exact disj_scr S (by omega_using []) (by omega_using [hi]) (by decide)
  have hm₇ : s₇.mem = s₁.mem := O₇.mem
  refine wp_ldo (a := at' S (Layout.oVar 3 0)) (by decide) (by rw [h2]; rfl) (hE.al (by decide) (by decide))
    (hE.inScr' (by rw [O₇.wr, k₁.wr]) (by decide)) fun s₈ o₈ e₈ => ?_
  refine wp_ldo (a := at' S (Layout.oVar 3 1)) (by decide) (by rw [o₈.get _ (by decide), h2]; rfl)
    (hE.al (by decide) (by decide)) (hE.inScr' (by rw [o₈.wr, O₇.wr, k₁.wr]) (by decide)) fun s₉ o₉ e₉ => ?_
  refine wp_srl (by decide) fun s₁₀ u₁₀ => WP.block_nil ?_
  have O : Only [.s2, .s3, .s6, .s5, .s4, .s8, .s9, .s10] s₁ s₁₀ :=
    (O₇.trans (o₈.trans (o₉.trans (upd_only u₁₀)))).mono (by decide)
  have hm : s₁₀.mem = s₁.mem := O.mem
  have k₉ : ∀ r, r ≠ .s9 → r ≠ .s10 → s₁₀.gpr r = s₇.gpr r := fun r a b => by
    rw [u₁₀.other _ b, o₉.get _ (by simpa using b), o₈.get _ (by simpa using a)]
  have hfr : Frame [frameR S] σ.mem s₁.mem := hf₁.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩
  have hlch : Frame (lch p S AU c h σ.sp) σ.mem s₁.mem := hfr.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨⟨at' S (Layout.oFrame 3), Layout.frameLen⟩, by simp [lch, levelsChanges], fun _ h => h⟩
  refine ⟨⟨by rw [O.rd, k₁.rd], by rw [O.wr, k₁.wr], by rw [O.sp, k₁.sp], by rw [k₉ _ (by decide) (by decide), h2],
      by rw [k₉ _ (by decide) (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
        u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), g₁, hE.a1],
      fun r hr => by rw [O.gpr r (by revert hr; revert r; decide), g₁],
      fun i hi => by rw [hm, oSave3_eq]; exact hs₁ i hi,
      fun i hi => by rw [hm, ← hm₇]; exact hvars i hi,
      by rw [hm]; exact hlch⟩,
    by rw [k₉ _ (by decide) (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), g₁, hE.a4],
    by rw [k₉ _ (by decide) (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr,
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), g₁, hE.a3],
    by rw [k₉ _ (by decide) (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), g₁, hE.a2],
    by rw [k₉ _ (by decide) (by decide), u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), g₁, hE.a5, Nat.pow_zero, Nat.div_one],
    ?_, ?_, by rw [hm]; exact hfr⟩
  · rw [u₁₀.other _ (by decide), o₉.get _ (by decide), e₈, hvars 0 (by decide), readW_ofNat, Nat.pow_zero,
      Nat.div_one]; rfl
  · rw [u₁₀.gpr, e₉, o₈.mem, hvars 1 (by decide), readW_ofNat, shr1 (BitVec.isLt _), Nat.zero_add, Nat.pow_one]; rfl

/-! ## The alignment to the first height -/

theorem align_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) {t : State} (ht : SH hE 0 t) :
    WP isa Tree.align t (SH hE z₀) := by
  have hz : z₀ < 15 := by have := hE.h_le; omega_using [this]
  refine WP.ite (decide (z₀ = 0)) (eval_zero_ofNat t .s5 (by omega_using [hz]) ht.s5) (fun e => ?_) (fun e => ?_)
  · have : z₀ = 0 := of_decide_eq_true e
    subst this; exact WP.block_nil ht
  · have hz0 : z₀ ≠ 0 := of_decide_eq_false e
    refine WP.seq (wp_mv fun t₁ u₁ => WP.block_nil ?_)
    have s₁ : SH hE (z₀ - z₀) t₁ := by
      rw [Nat.sub_self]
      have o := upd_only u₁
      exact ⟨ht.base.only o (by decide), by rw [o.get _ (by decide), ht.s4], by rw [o.get _ (by decide), ht.s5],
        by rw [o.get _ (by decide), ht.s6], by rw [o.get _ (by decide), ht.s8], by rw [o.get _ (by decide), ht.s9],
        by rw [o.get _ (by decide), ht.s10], by rw [o.mem]; exact ht.fr⟩
    refine WP.loop (M := isa) (Inv := fun n (u : State) => 1 ≤ n ∧ n ≤ z₀ ∧ SH hE (z₀ - n) u ∧
      u.gpr .t0 = BitVec.ofNat 64 n) (fun n u hI => ?_) z₀ t₁ ⟨by omega_using [hz0], Nat.le_refl _, s₁, by
        rw [u₁.gpr, ht.s5]⟩
    obtain ⟨h₁, h₂, hu, h9⟩ := hI
    refine wp_srl (by decide) fun v₁ w₁ => wp_srl (by decide) fun v₂ w₂ => wp_srl (by decide) fun v₃ w₃ =>
      wp_subi (imm := 1) (by decide) fun v₄ w₄ => WP.block_nil ?_
    have o : Only [.s8, .s9, .s10, .t0] u v₄ :=
      ((upd_only w₁).trans ((upd_only w₂).trans ((upd_only w₃).trans (upd_only w₄)))).mono (by decide)
    have hm : z₀ - n + 1 = z₀ - (n - 1) := by omega_using [h₁, h₂]
    have hidx := hE.idx32
    have hcap : capB σ S < 2 ^ 32 := hE.v0
    have hbase : baseA σ S < 2 ^ 32 := hE.v1
    have hs : SH hE (z₀ - (n - 1)) v₄ := ⟨hu.base.only o (by decide),
      by rw [o.get _ (by decide), hu.s4], by rw [o.get _ (by decide), hu.s5], by rw [o.get _ (by decide), hu.s6],
      by rw [w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), w₁.gpr, hu.s8,
        shr1 (by have := Nat.div_le_self idx (2 ^ (z₀ - n)); omega_using [this, hidx]), div_pow_succ, hm],
      by rw [w₄.other _ (by decide), w₃.other _ (by decide), w₂.gpr, w₁.other _ (by decide), hu.s9,
        shr1 (by have := Nat.div_le_self (capB σ S) (2 ^ (z₀ - n)); omega_using [this, hcap]), div_pow_succ, hm],
      by rw [w₄.other _ (by decide), w₃.gpr, w₂.other _ (by decide), w₁.other _ (by decide), hu.s10,
        shr1 (by have := Nat.div_le_self (baseA σ S) (2 ^ (z₀ - n + 1)); omega_using [this, hbase]), div_pow_succ, hm],
      by rw [o.mem]; exact hu.fr⟩
    have h9' : v₄.gpr .t0 = BitVec.ofNat 64 n - BitVec.ofNat 64 1 := by
      rw [w₄.gpr, w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide), h9]
    have ev := eval_nz h9' (by omega_using [h₂, hz]) (by decide)
    by_cases e1 : n = 1
    · subst e1
      exact Or.inl ⟨by rw [ev]; rfl, by simpa using hs⟩
    · refine Or.inr ⟨by rw [ev, decide_eq_false e1]; rfl, n - 1, by omega_using [h₁], by omega_using [h₁, e1],
        by omega_using [h₂], hs, ?_⟩
      rw [h9', sub_ofNat (by omega_using [h₁]) (by omega_using [h₂, hz])]

/-! ## One pass of the scan -/

/-- The value whose zero `scanBody`'s mask tests. -/
theorem scan_key {A V : Nat} {i : Nat} (hA : A < 2 ^ 32) (hV : V < 2 ^ 33) (hi : i < 2 ^ 32) :
    ((BitVec.ofNat 64 A + BitVec.ofNat 64 i) ^^^ BitVec.ofNat 64 V).toNat < 2 ^ 63 ∧
      (((BitVec.ofNat 64 A + BitVec.ofNat 64 i) ^^^ BitVec.ofNat 64 V) = 0 ↔ A + i = V) := by
  have e : (BitVec.ofNat 64 A + BitVec.ofNat 64 i).toNat = A + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := A) (by omega_using [hA]),
      Nat.mod_eq_of_lt (a := i) (by omega_using [hi]), Nat.mod_eq_of_lt (by omega_using [hA, hi])]
  have eV : (BitVec.ofNat 64 V).toNat = V := by rw [BitVec.toNat_ofNat]; omega_using [hV]
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_xor, e, eV]
    exact Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (n := 34) (by omega_using [hi, hA]) (by omega_using [hV]))
      (Nat.pow_le_pow_right (by decide) (by decide))
  · show _ = 0#64 ↔ _
    rw [BitVec.xor_eq_zero_iff]
    exact ⟨fun h => by rw [← e, h, eV], fun h => BitVec.eq_of_toNat_eq (by rw [e, eV, h])⟩

theorem scanBody_eq (L : Layout) : Tree.scanBody L =
    ([.add .t3 .s9 .s7, .logic .xor .t3 .t3 .t5] : List Instr) ++ maskZero .t3 .t4 ++
      xorWordsU .s4 .t2 0 .t3 (L.n / 8) ++
      ([.addi .t2 .t2 L.n, .addi .s7 .s7 1, .sub .t0 .s7 .s6] : List Instr) := by
  simp only [Tree.scanBody, xorWordsU, Nat.zero_add]

/-- What the scan changes of the registers. -/
abbrev SR : List Reg := [.t0, .t2, .t3, .t4, .t6, .a5, .a6, .a7, .s7]

/-- One pass of the scan, from node `i` of `c` at `ND + i·n` (`t2`), the path's
node at `AP` (`s4`), the sibling `V` in `t5`, and `⌊capBase / 2^z⌋ = A`
in `s9`. -/
theorem scanBody_ok {p : Params} (hz : Sz p) {ND AP : Addr} {i c A V : Nat} {t : State}
    (h2 : t.gpr .t2 = ND + BitVec.ofNat 64 (i * p.n)) (h4 : t.gpr .s4 = AP)
    (h6 : t.gpr .s6 = BitVec.ofNat 64 c) (h7 : t.gpr .s7 = BitVec.ofNat 64 i)
    (h9 : t.gpr .s9 = BitVec.ofNat 64 A) (h5 : t.gpr .t5 = BitVec.ofNat 64 V)
    (hic : i < c) (hc : c < 2 ^ 32) (hA : A < 2 ^ 32) (hV : V < 2 ^ 33)
    (hal : (ND + BitVec.ofNat 64 (i * p.n)).toNat % 8 = 0)
    (hnd : InRegions (t.rd ++ t.wr) (ND + BitVec.ofNat 64 (i * p.n)) p.n)
    (hau : InRegions t.wr AP p.n)
    (hdis : Region.Disjoint ⟨AP, p.n⟩ ⟨ND + BitVec.ofNat 64 (i * p.n), p.n⟩) :
    WP isa (.block (Tree.scanBody ⟨p.n, p.len⟩)) t fun t' =>
      Keep SR t t' ∧
      t'.gpr .s7 = BitVec.ofNat 64 (i + 1) ∧ t'.gpr .t2 = ND + BitVec.ofNat 64 ((i + 1) * p.n) ∧
      t'.gpr .t0 = BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 c ∧
      (∀ j < p.n, t'.mem (AP + BitVec.ofNat 64 j) =
        (if A + i = V then t.mem (ND + BitVec.ofNat 64 (i * p.n) + BitVec.ofNat 64 j) else 0) ^^^
          t.mem (AP + BitVec.ofNat 64 j)) ∧
      Frame [⟨AP, p.n⟩] t.mem t'.mem := by
  have hn := hz.n32
  have e8 : 8 * (p.n / 8) = p.n := by have := hz.n8; omega_using [this]
  have hi32 : i < 2 ^ 32 := by omega_using [hic, hc]
  obtain ⟨hk63, hkey⟩ := scan_key hA hV hi32
  rw [scanBody_eq]
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine wp_add fun s₁ u₁ => wp_xor fun s₂ u₂ => ?_
  have a2 : s₂.gpr .t3 = (BitVec.ofNat 64 A + BitVec.ofNat 64 i) ^^^ BitVec.ofNat 64 V := by
    rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide), h9, h7, h5]
  refine maskZero_ok (by decide) (by rw [a2]; exact hk63) fun s₃ o₃ m₃ => ?_
  have O₃ : Only [.t3, .t4] t s₃ := ((upd_only u₁).trans ((upd_only u₂).trans o₃)).mono (by decide)
  have hmask : s₃.gpr .t3 = if decide (A + i = V) then BitVec.allOnes 64 else 0 := by
    rw [m₃, a2]
    by_cases hc' : A + i = V
    · rw [ite_eq_left (hkey.mpr hc'), decide_eq_true hc']; rfl
    · rw [ite_eq_right (fun h => hc' (hkey.mp h)), decide_eq_false hc']; rfl
  have g2 : s₃.gpr .t2 + BitVec.ofNat 64 0 = ND + BitVec.ofNat 64 (i * p.n) := by
    rw [O₃.get _ (by decide), h2, BitVec.add_zero]
  have g4 : s₃.gpr .s4 = AP := by rw [O₃.get _ (by decide), h4]
  refine xorWordsU_ok (s := s₃) (dst := .s4) (src := .t2) (m := .t3) (e := 0) (W := p.n / 8)
    (c := decide (A + i = V)) ⟨by decide, by decide, by decide, hmask, by omega_using [e8, hn], by omega_using [e8, hn],
      by rw [g2]; exact hal, ⟨by rw [g2, e8, O₃.rd, O₃.wr]; exact hnd, by rw [g4, e8, O₃.wr]; exact hau,
        by rw [g2, g4, e8]; exact hdis, by omega_using [e8, hn]⟩⟩ fun s₄ c₄ => ?_
  rw [g4, g2, e8] at c₄
  refine wp_addi (by omega_using [hn]) fun s₅ u₅ => wp_addi (by decide) fun s₆ u₆ => wp_sub fun s₇ u₇ =>
    WP.block_nil ?_
  have K : Keep SR t s₇ :=
    ((O₃.keep.trans c₄.keep).trans ((upd_only u₅).trans ((upd_only u₆).trans (upd_only u₇))).keep).mono
      (by decide)
  have hs7 : s₆.gpr .s7 = BitVec.ofNat 64 (i + 1) := by
    rw [u₆.gpr, u₅.other _ (by decide), c₄.keep.gpr _ (by decide), O₃.get _ (by decide), h7, ← BitVec.ofNat_add]
  have hm₃ : s₃.mem = t.mem := O₃.mem
  refine ⟨K, by rw [u₇.other _ (by decide), hs7], ?_, by rw [u₇.gpr, hs7, u₆.other _ (by decide),
      u₅.other _ (by decide), c₄.keep.gpr _ (by decide), O₃.get _ (by decide), h6], fun j hj => ?_, ?_⟩
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, c₄.keep.gpr _ (by decide), O₃.get _ (by decide), h2,
      addr_add, Nat.succ_mul]
  · rw [u₇.mem, u₆.mem, u₅.mem, c₄.bytes j hj, hm₃]
    by_cases hc' : A + i = V
    · rw [decide_eq_true hc', ite_eq_left rfl, ite_eq_left hc']
    · rw [decide_eq_false hc', ite_eq_right (by decide), ite_eq_right hc']
  · rw [u₇.mem, u₆.mem, u₅.mem, ← hm₃]
    exact c₄.frame

/-! ## The scan of a height -/

/-- The bytes XORed into the path's node after `i` passes of the scan: byte
`j` of node `sib - first`, if it is among the first `i`. -/
def acc (m : Mem) (ND : Addr) (n first sib i j : Nat) : Byte :=
  if first ≤ sib ∧ sib < first + i then m (ND + BitVec.ofNat 64 ((sib - first) * n) + BitVec.ofNat 64 j) else 0

theorem acc_zero (m : Mem) (ND : Addr) (n first sib j : Nat) : acc m ND n first sib 0 j = 0 := by
  simp only [acc, Nat.add_zero]; exact ite_eq_right (fun h => absurd h.2 (by omega_using [h.1]))

theorem acc_succ (m : Mem) (ND : Addr) (n first sib i j : Nat) :
    (if first + i = sib then m (ND + BitVec.ofNat 64 (i * n) + BitVec.ofNat 64 j) else 0) ^^^ acc m ND n first sib i j =
      acc m ND n first sib (i + 1) j := by
  simp only [acc]
  by_cases h : first + i = sib
  · rw [ite_eq_left h, ite_eq_right (by omega_using [h]), ite_eq_left (by omega_using [h]),
      show sib - first = i by omega_using [h]]
    simp
  · rw [ite_eq_right h]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.zero_xor]
    by_cases h' : first ≤ sib ∧ sib < first + i
    · rw [ite_eq_left h', ite_eq_left (by omega_using [h'])]
    · rw [ite_eq_right h', ite_eq_right (by omega_using [h, h'])]

theorem ofNat_xor1 {I : Nat} (hI : I < 2 ^ 32) : BitVec.ofNat 64 I ^^^ BitVec.ofNat 64 1 =
    BitVec.ofNat 64 (I ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega_using [hI]), Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (n := 33) (by omega_using [hI]) (by decide)) (by decide))]

theorem scanInit_eq : Tree.scanInit = [.li .t0 1, .logic .xor .t5 .s8 .t0, .li .s7 0, .addi .t2 .s3 0] := rfl

/-- The scan of a height (`scanInit`, then the loop of `scanBody`): the `c`
nodes at `ND` (`s3`), the path's node at `AP` (`s4`), `⌊idx / 2^z⌋ = I` in
`s8` and `⌊capBase / 2^z⌋ = A` in `s9`. Byte `j` of the path's node is
XORed with byte `j` of the node whose index in its tree, `A + i`, is the
sibling `I ⊕ 1`, if one is. -/
theorem scan_ok {p : Params} (hz : Sz p) {ND AP : Addr} {c I A : Nat} {t : State} {Q : State → Prop}
    (h3 : t.gpr .s3 = ND) (h4 : t.gpr .s4 = AP) (h6 : t.gpr .s6 = BitVec.ofNat 64 c)
    (h8 : t.gpr .s8 = BitVec.ofNat 64 I) (h9 : t.gpr .s9 = BitVec.ofNat 64 A)
    (hc0 : 1 ≤ c) (hc : c < 2 ^ 32) (hI : I < 2 ^ 32) (hA : A < 2 ^ 32)
    (hal : ∀ i < c, (ND + BitVec.ofNat 64 (i * p.n)).toNat % 8 = 0)
    (hnd : ∀ i < c, InRegions (t.rd ++ t.wr) (ND + BitVec.ofNat 64 (i * p.n)) p.n)
    (hau : InRegions t.wr AP p.n)
    (hdis : ∀ i < c, Region.Disjoint ⟨AP, p.n⟩ ⟨ND + BitVec.ofNat 64 (i * p.n), p.n⟩)
    (k : ∀ t', Keep (.t5 :: SR) t t' →
      (∀ j < p.n, t'.mem (AP + BitVec.ofNat 64 j) = acc t.mem ND p.n A (I ^^^ 1) c j ^^^ t.mem (AP + BitVec.ofNat 64 j)) →
      Frame [⟨AP, p.n⟩] t.mem t'.mem → Q t') :
    WP isa (.seq (.block Tree.scanInit) (.loop (.block (Tree.scanBody ⟨p.n, p.len⟩)) (.nonzero .t0))) t Q := by
  have hn := hz.n32
  have hV : I ^^^ 1 < 2 ^ 33 := Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (n := 33) (by omega_using [hI]) (by decide))
    (by decide)
  rw [scanInit_eq]
  refine WP.seq (wp_li (imm := 1) (by decide) fun s₁ u₁ => wp_xor fun s₂ u₂ => wp_li (imm := 0) (by decide)
    fun s₃ u₃ => wp_mv fun s₄ u₄ => WP.block_nil ?_)
  have O₄ : Only [.t0, .t5, .s7, .t2] t s₄ :=
    ((upd_only u₁).trans ((upd_only u₂).trans ((upd_only u₃).trans (upd_only u₄)))).mono (by decide)
  let Inv : Nat → State → Prop := fun m s => ∃ i, m = c - i ∧ i < c ∧
    Keep (.t5 :: SR) t s ∧ s.gpr .t5 = BitVec.ofNat 64 (I ^^^ 1) ∧
    s.gpr .s7 = BitVec.ofNat 64 i ∧ s.gpr .t2 = ND + BitVec.ofNat 64 (i * p.n) ∧
    (∀ j < p.n, s.mem (AP + BitVec.ofNat 64 j) = acc t.mem ND p.n A (I ^^^ 1) i j ^^^ t.mem (AP + BitVec.ofNat 64 j)) ∧
    Frame [⟨AP, p.n⟩] t.mem s.mem
  refine WP.loop (M := isa) Inv (fun m s hI' => ?_) c s₄ ⟨0, by omega_using [], hc0, O₄.keep.mono (by decide), ?_,
    by rw [u₄.other _ (by decide), u₃.gpr], ?_,
    fun j hj => by rw [acc_zero, O₄.mem]; exact BitVec.zero_xor.symm,
    by rw [O₄.mem]; exact Frame.refl _ _⟩
  rotate_left
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, u₁.other _ (by decide), h8, ofNat_xor1 hI]
  · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h3, Nat.zero_mul,
      BitVec.add_zero]
  obtain ⟨i, rfl, hic, hK, h5, h7, h2, hacc, hf⟩ := hI'
  have hnode : ∀ j < p.n, s.mem (ND + BitVec.ofNat 64 (i * p.n) + BitVec.ofNat 64 j) =
      t.mem (ND + BitVec.ofNat 64 (i * p.n) + BitVec.ofNat 64 j) :=
    fun j hj => hf.bytes (R := ⟨ND + BitVec.ofNat 64 (i * p.n), p.n⟩) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (hdis i hic).symm) (by show p.n ≤ 2 ^ 64; omega_using [hn]) hj
  refine WP.mono (scanBody_ok hz (ND := ND) (AP := AP) (i := i) (c := c) (A := A) (V := I ^^^ 1) h2
    (by rw [hK.gpr _ (by decide), h4]) (by rw [hK.gpr _ (by decide), h6]) h7
    (by rw [hK.gpr _ (by decide), h9]) h5 hic hc hA hV (hal i hic) (by rw [hK.rd, hK.wr]; exact hnd i hic)
    (by rw [hK.wr]; exact hau) (hdis i hic)) fun s' ⟨K', s7', t2', t0', by', f'⟩ => ?_
  have hI'' : ∀ j < p.n, s'.mem (AP + BitVec.ofNat 64 j) =
      acc t.mem ND p.n A (I ^^^ 1) (i + 1) j ^^^ t.mem (AP + BitVec.ofNat 64 j) := by
    intro j hj
    rw [by' j hj, hacc j hj, hnode j hj, ← BitVec.xor_assoc, acc_succ]
  have hf' : Frame [⟨AP, p.n⟩] t.mem s'.mem := hf.trans f'
  have hK' : Keep (.t5 :: SR) t s' := (hK.trans K').mono (by decide)
  have ev := eval_nz t0' (by omega_using [hic, hc]) (by omega_using [hc])
  by_cases he : i + 1 = c
  · refine .inl ⟨by rw [ev, decide_eq_true he]; rfl, k s' hK' ?_ hf'⟩
    rw [← he]; exact hI''
  · refine .inr ⟨by rw [ev, decide_eq_false he]; rfl, c - (i + 1), by omega_using [hic, he], i + 1, rfl,
      by omega_using [hic, he], hK', by rw [K'.gpr _ (by decide), h5], s7', t2', hI'', hf'⟩

theorem getD_xorB {a b : List Byte} {j : Nat} (ha : j < a.length) (hb : j < b.length) :
    (xorB a b).getD j 0 = a.getD j 0 ^^^ b.getD j 0 := by
  simp [xorB, List.getD_eq_getElem?_getD, List.getElem?_zipWith, ha, hb]

theorem length_pick {n : Nat} {L : List (List Byte)} (hL : ∀ i < L.length, (L.getD i []).length = n)
    (first idx z : Nat) : (pick n L first idx z).length = n := by
  simp only [pick]
  by_cases h : first ≤ idx / 2 ^ z ^^^ 1 ∧ idx / 2 ^ z ^^^ 1 < first + L.length
  · rw [ite_eq_left h]; exact hL _ (by omega_using [h])
  · rw [ite_eq_right h]; exact Proof.SlhDsa.length_toByte 0 n

/-- The scan's bytes are those of `pick`. -/
theorem scan_pick {m m' : Mem} {ND AP : Addr} {n first idx z c : Nat} {L : List (List Byte)}
    (hlen : L.length = c) (hL : ∀ i < c, bytesAt m (ND + BitVec.ofNat 64 (i * n)) n = L.getD i [])
    (h : ∀ j < n, m' (AP + BitVec.ofNat 64 j) =
      acc m ND n first (idx / 2 ^ z ^^^ 1) c j ^^^ m (AP + BitVec.ofNat 64 j)) :
    bytesAt m' AP n = xorB (bytesAt m AP n) (pick n L first idx z) := by
  have hl : ∀ i < L.length, (L.getD i []).length = n := fun i hi => by
    rw [← hL i (by omega_using [hi, hlen])]; simp [bytesAt]
  refine bytesAt_eq_of (by simp [xorB, bytesAt, length_pick hl]) fun j hj => ?_
  rw [h j hj, getD_xorB (by simp [bytesAt]; omega_using [hj]) (by rw [length_pick hl]; exact hj),
    bytesAt_getD _ _ hj, BitVec.xor_comm]
  congr 1
  simp only [pick, acc]
  by_cases hc : first ≤ idx / 2 ^ z ^^^ 1 ∧ idx / 2 ^ z ^^^ 1 < first + c
  · rw [ite_eq_left hc, ite_eq_left (by rw [hlen]; exact hc), ← hL _ (by omega_using [hc]), bytesAt_getD _ _ hj]
  · rw [ite_eq_right hc, ite_eq_right (by rw [hlen]; exact hc), Proof.SlhDsa.getD_toByte_zero]

end VG.Proof.SlhDsa.RISCV64.Levels

namespace VG.Proof.SlhDsa.RISCV64.Levels

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64

variable {p : Params} {σ : State} {S AU : Addr} {idx c h z₀ : Nat} {pkSeed a16 : List Byte}

/-! ## Bytes of `scratch` -/

/-- A range of `scratch` that a write of `l` bytes elsewhere in it leaves. -/
theorem keepScr {m m' : Mem} {S : Addr} {a l b k : Nat} (hf : Frame [⟨at' S a, l⟩] m m')
    (h : a + l ≤ b ∨ b + k ≤ a) (ha : a + l ≤ 65536) (hb : b + k ≤ 65536) :
    bytesAt m' (at' S b) k = bytesAt m (at' S b) k :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S (Or.symm h) hb ha) (by omega_using [hb])

theorem bytesAt_split (m : Mem) (S : Addr) (a x y : Nat) :
    bytesAt m (at' S a) (x + y) = bytesAt m (at' S a) x ++ bytesAt m (at' S (a + x)) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, at_add, Nat.add_assoc]

/-- A lane's `PK.seed`, address and message. -/
theorem lane_msg (m : Mem) (S : Addr) (b n L : Nat) :
    bytesAt m (at' S b) (n + 32 + L) = bytesAt m (at' S b) n ++ (bytesAt m (at' S (b + n)) 16 ++
      (bytesAt m (at' S (b + n + 16)) 4 ++ (bytesAt m (at' S (b + n + 20)) 4 ++ (bytesAt m (at' S (b + n + 24)) 4 ++
        (bytesAt m (at' S (b + n + 28)) 4 ++ bytesAt m (at' S (b + n + 32)) L))))) := by
  rw [show n + 32 + L = n + (16 + (4 + (4 + (4 + (4 + L))))) by omega_using [], bytesAt_split, bytesAt_split,
    bytesAt_split, bytesAt_split, bytesAt_split, bytesAt_split]

theorem mod8_mul {a b : Nat} (h : b % 8 = 0) : (a * b) % 8 = 0 := by
  rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

/-- Frames that follow each other. -/
theorem frame_cat {rs rs' : List Region} {m₁ m₂ m₃ : Mem} (h₁ : Frame rs m₁ m₂) (h₂ : Frame rs' m₂ m₃) :
    Frame (rs ++ rs') m₁ m₃ :=
  (h₁.mono fun _ hr => List.mem_append_left _ hr).trans (h₂.mono fun _ hr => List.mem_append_right _ hr)

/-! ## A lane -/

/-- `l` bytes at `off` (from 16) after lane `k`'s `PK.seed` in `A`. -/
abbrev la (p : Params) (m : Mem) (S : Addr) (k off l : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneA k + p.n + off)) l

/-- The fields and message of lane `k` of `A`. -/
abbrev lR (p : Params) (S : Addr) (k : Nat) : Region := ⟨at' S (Layout.laneA k + p.n + 16), 16 + 2 * p.n⟩

theorem lR_mem (S AU : Addr) (c h : Nat) (sp : Addr) {k : Nat} (hk : k < 4) : lR p S k ∈ lch p S AU c h sp := by
  simp only [lch, levelsChanges, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

/-- Lane `k` of `A`: the type `ty`, key pair `κ`, height `z`, index `x`, message `M`. -/
structure LaneL (p : Params) (m : Mem) (S : Addr) (k ty κ z x : Nat) (M : List Byte) : Prop where
  f16 : la p m S k 16 4 = toByte ty 4
  f20 : la p m S k 20 4 = toByte κ 4
  f24 : la p m S k 24 4 = toByte z 4
  f28 : la p m S k 28 4 = toByte x 4
  msg : la p m S k 32 (2 * p.n) = M

theorem lR_sub {S : Addr} {k o l : Nat} (h₁ : 16 ≤ o) (h₂ : o + l ≤ 2 * p.n + 32) :
    Region.Sub ⟨at' S (Layout.laneA k + p.n + o), l⟩ (lR p S k) := by
  have e : at' S (Layout.laneA k + p.n + o) = at' S (Layout.laneA k + p.n + 16) + BitVec.ofNat 64 (o - 16) := by
    rw [at_add, show Layout.laneA k + p.n + 16 + (o - 16) = Layout.laneA k + p.n + o by omega_using [h₁]]
  rw [e]; exact Offset.sub_base _ (by omega_using [h₁, h₂])

theorem lR_frame (S : Addr) {k : Nat} (hk : k < 4) (hz : Sz p) : Region.Disjoint (frameR S) (lR p S k) := by
  have hn := hz.n32
  exact disj_scr S (Or.inl (by rw [laneA_eq]; omega_using [])) (by decide) (by rw [laneA_eq]; omega_using [hk, hn])

/-- A range of lane `k₂` that a change of a range of lane `k₁` leaves. -/
theorem ll_keep (hz : Sz p) {m m' : Mem} {S : Addr} {k₁ o₁ l₁ k₂ o₂ l₂ : Nat}
    (hf : Frame [⟨at' S (Layout.laneA k₁ + p.n + o₁), l₁⟩] m m') (hk₁ : k₁ < 4) (hk₂ : k₂ < 4)
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ 2 * p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ 2 * p.n + 32)
    (h : k₁ ≠ k₂ ∨ o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) : la p m' S k₂ o₂ l₂ = la p m S k₂ o₂ l₂ := by
  have hn := hz.n32
  exact keepScr hf (by rw [laneA_eq, laneA_eq]; omega_using [h, hk₁, hk₂, h₁, h₁', h₂, h₂', hn])
    (by rw [laneA_eq]; omega_using [hk₁, h₁', hn]) (by rw [laneA_eq]; omega_using [hk₂, h₂', hn])

theorem readW32_toNat {m : Mem} {a : Addr} (h : (m.readW a 64).toNat < 2 ^ 32) :
    ((m.readW a 32).setWidth 64).toNat = (m.readW a 64).toNat := by
  rw [Mem.readW_lo32 rfl, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega_using [h]),
    Nat.mod_eq_of_lt (by omega_using [h])]

theorem nodeLane_eq (L : Layout) : Tree.nodeLane L =
    ([.load .w .t1 .s2 (Tree.var 2)] : List Instr) ++ setFieldR .t5 (L.n + 16) .t1 ++
    ([.load .w .t1 .s2 (Tree.var 3)] : List Instr) ++ setFieldR .t5 (L.n + 20) .t1 ++
    setFieldR .t5 (L.n + 24) .t2 ++ setFieldR .t5 (L.n + 28) .t3 ++
    copyWords .t5 (L.n + 32) .t4 0 (2 * L.n / 8) ++
    ([.addi .t3 .t3 1, .addi .t4 .t4 (2 * L.n), .addi .t5 .t5 Layout.strideA,
      .addi .t1 .t5 (-(Layout.laneA 4 : Int)), .sub .t1 .t1 .s2] : List Instr) := by
  simp only [Tree.nodeLane, Layout.adrsOff, Layout.msgOff]

/-- A field of lane `k` (at `t5`) set from a register other than `t0`, with `Base`. -/
theorem fieldL_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {t : State} (hb : Base hE t)
    {k o : Nat} (hk : k < 4) (ho : o = 16 ∨ o = 20 ∨ o = 24 ∨ o = 28) {r : Reg} (hr0 : r ≠ .t0)
    (h5 : t.gpr .t5 = at' S (Layout.laneA k)) {is : List Instr} {Q : State → Prop}
    (kk : ∀ t', Base hE t' → Keep [.t0] t t' →
      la p t'.mem S k o 4 = toByte (t.gpr r).toNat 4 → Frame [⟨at' S (Layout.laneA k + p.n + o), 4⟩] t.mem t'.mem →
      WP isa (.block is) t' Q) :
    WP isa (.block (setFieldR .t5 (p.n + o) r ++ is)) t Q := by
  have hn := hz.n32
  have hoo : 16 ≤ o ∧ o ≤ 28 := by rcases ho with rfl | rfl | rfl | rfl <;> decide
  have hlt : Layout.laneA k + p.n + o + 4 ≤ 2048 := by rw [laneA_eq]; omega_using [hk, hn, hoo]
  have ha : t.gpr .t5 + BitVec.ofNat 64 (p.n + o) = at' S (Layout.laneA k + p.n + o) := by
    rw [h5, at_add, Nat.add_assoc]
  refine setFieldR_ok (by decide) hr0 (by omega_using [hlt]) (by rw [ha]; exact hE.inScr hb.wr (by omega_using [hlt]))
    fun t' f => ?_
  rw [ha] at f
  exact kk t' (hb.ofFrame f.keep (by decide) f.frame (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, lR_mem S AU c h _ hk, lR_sub hoo.1 (by omega_using [hoo, hn])⟩)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (lR_frame S hk hz).sub_right (lR_sub hoo.1 (by omega_using [hoo, hn]))))
    f.keep f.bytes f.frame

/-- `t1` at the end of lane `k`'s body: zero after the fourth lane. -/
theorem lane_end (S : Addr) {k : Nat} (hk : k < 4) :
    (at' S (Layout.laneA (k + 1)) - BitVec.ofNat 64 (Layout.laneA 4) - S != 0) = decide (k + 1 ≠ 4) := by
  rw [at', BitVec.sub_sub, BitVec.add_comm (BitVec.ofNat 64 _) S, ← BitVec.sub_sub, BitVec.add_comm S,
    BitVec.add_sub_cancel]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl <;> decide

/-- The lane `k` at `t5` for the node `x + k` of height `z` (`t2`; `x + k`
in `t3`), its message the `2n` bytes at `t4 = S + b + 2nk`, among the
nodes; then the next lane's registers, and `t1 = 0` after the fourth. -/
theorem lane_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {k z x b : Nat} {t : State}
    (hk : k < 4) (hb : Base hE t) (h2 : t.gpr .t2 = BitVec.ofNat 64 z) (hz32 : z < 2 ^ 32)
    (h3 : t.gpr .t3 = BitVec.ofNat 64 (x + k)) (hx : x + k < 2 ^ 32) (h4 : t.gpr .t4 = at' S (b + 2 * p.n * k))
    (h5 : t.gpr .t5 = at' S (Layout.laneA k))
    (hb₁ : Layout.oN ≤ b) (hb₂ : b + 2 * p.n * k + 2 * p.n ≤ 65536) (hb8 : b % 8 = 0) :
    WP isa (.block (Tree.nodeLane ⟨p.n, p.len⟩)) t fun t' => Base hE t' ∧
      Keep [.t0, .t1, .t3, .t4, .t5, .t6] t t' ∧ t'.gpr .t3 = BitVec.ofNat 64 (x + (k + 1)) ∧
      t'.gpr .t4 = at' S (b + 2 * p.n * (k + 1)) ∧ t'.gpr .t5 = at' S (Layout.laneA (k + 1)) ∧
      (t'.gpr .t1 != 0) = decide (k + 1 ≠ 4) ∧
      LaneL p t'.mem S k (tyA σ S) (kpA σ S) z (x + k) (bytesAt t.mem (at' S (b + 2 * p.n * k)) (2 * p.n)) ∧
      Frame [lR p S k] t.mem t'.mem := by
  have hn := hz.n32
  have h8 := hz.n8
  rw [nodeLane_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have v2 : t.mem.readW (at' S (Layout.oVar 3 2)) 64 = varAt σ.mem S 3 2 := hb.vars 2 (by decide)
  refine wp_lwu (a := at' S (Layout.oVar 3 2)) (by decide) (by rw [hb.s2]; rfl) (hE.al4 (by decide) (by decide))
    (hE.inScr' hb.wr (by rw [oVar3_eq]; omega_using [])) fun t₁ u₁ => ?_
  have o₁ := upd_only u₁
  have hb₁' : Base hE t₁ := hb.only o₁ (by decide)
  have hty : (t₁.gpr .t1).toNat = tyA σ S := by rw [u₁.gpr, readW32_toNat (by rw [v2]; exact hE.v2), v2]
  have g5₁ : t₁.gpr .t5 = at' S (Layout.laneA k) := by rw [u₁.other _ (by decide), h5]
  refine fieldL_ok hE hz hb₁' hk (o := 16) (by decide) (by decide) g5₁ fun t₂ b₂ g₂ y₂ f₂ => ?_
  rw [hty] at y₂
  refine wp_lwu (a := at' S (Layout.oVar 3 3)) (by decide) (by rw [b₂.s2]; rfl) (hE.al4 (by decide) (by decide))
    (hE.inScr' b₂.wr (by rw [oVar3_eq]; omega_using [])) fun t₃ u₃ => ?_
  have o₃ := upd_only u₃
  have hb₃ : Base hE t₃ := b₂.only o₃ (by decide)
  have hkp : (t₃.gpr .t1).toNat = kpA σ S := by
    rw [u₃.gpr, readW32_toNat (by rw [b₂.vars 3 (by decide)]; exact hE.v3), b₂.vars 3 (by decide)]; rfl
  have K₃ : Keep [.t0, .t1] t t₃ := (o₁.keep.trans (g₂.trans o₃.keep)).mono (by decide)
  refine fieldL_ok hE hz hb₃ hk (o := 20) (by decide) (by decide) (by rw [K₃.gpr _ (by decide), h5])
    fun t₄ b₄ g₄ y₄ f₄ => ?_
  rw [hkp] at y₄
  have K₄ : Keep [.t0, .t1] t t₄ := (K₃.trans g₄).mono (by decide)
  have h2₄ : t₄.gpr .t2 = BitVec.ofNat 64 z := by rw [K₄.gpr _ (by decide), h2]
  have hzv : (t₄.gpr .t2).toNat = z := by rw [h2₄, BitVec.toNat_ofNat]; omega_using [hz32]
  refine fieldL_ok hE hz b₄ hk (o := 24) (by decide) (by decide) (by rw [K₄.gpr _ (by decide), h5])
    fun t₅ b₅ g₅ y₅ f₅ => ?_
  rw [hzv] at y₅
  have K₅ : Keep [.t0, .t1] t t₅ := (K₄.trans g₅).mono (by decide)
  have hxv : (t₅.gpr .t3).toNat = x + k := by
    rw [K₅.gpr _ (by decide), h3, BitVec.toNat_ofNat]; omega_using [hx]
  refine fieldL_ok hE hz b₅ hk (o := 28) (by decide) (by decide) (by rw [K₅.gpr _ (by decide), h5])
    fun t₇ b₇ g₇ y₇ f₇ => ?_
  rw [hxv] at y₇
  have K₇ : Keep [.t0, .t1] t t₇ := (K₅.trans g₇).mono (by decide)
  have h4₇ : t₇.gpr .t4 = at' S (b + 2 * p.n * k) := by rw [K₇.gpr _ (by decide), h4]
  have hw8 : 8 * (2 * p.n / 8) = 2 * p.n := by omega_using [h8]
  have hd8 : (2 * p.n * k) % 8 = 0 := by
    rw [Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_mod, h8, Nat.zero_mul, Nat.zero_mod]
  have hnk : 2 * p.n * k ≤ 2 * 32 * 3 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) (by omega_using [hk])
  have hsrc : t₇.gpr .t4 + BitVec.ofNat 64 0 = at' S (b + 2 * p.n * k) := by rw [h4₇, BitVec.add_zero]
  have hdst : t₇.gpr .t5 + BitVec.ofNat 64 (p.n + 32) = at' S (Layout.laneA k + p.n + 32) := by
    rw [K₇.gpr _ (by decide), h5, at_add, Nat.add_assoc]
  have hfit := hE.scr_fit
  refine copyWords_ok (s := t₇) (by decide) (by decide) (by omega_using [hw8, hn])
    (by omega_using [hw8, hn])
    (by rw [hsrc]; exact hE.al (by have := hz.n16; omega_using [hb₂, this]) (by omega_using [hb8, hd8]))
    (by rw [hdst]; exact hE.al (by rw [laneA_eq]; omega_using [hk, hn]) (by rw [laneA_eq]; omega_using [h8]))
    ⟨by rw [hsrc, hw8]; exact hE.inScr' b₇.wr (by omega_using [hb₂]),
      by rw [hdst, hw8]; exact hE.inScr b₇.wr (by rw [laneA_eq]; omega_using [hk, hn]),
      by rw [hsrc, hdst, hw8]
         exact disj_scr S (Or.inl (by rw [laneA_eq]; rw [oN_eq] at hb₁; omega_using [hk, hn, hb₁]))
           (by rw [laneA_eq]; omega_using [hk, hn]) (by omega_using [hb₂]),
      by omega_using [hw8, hn]⟩ fun t' k' fm cp => ?_
  rw [hdst, hw8] at fm cp
  rw [hsrc] at cp
  -- the next lane's registers
  refine wp_addi (imm := 1) (by decide) fun u₁' e₁ => wp_addi (imm := 2 * p.n) (by omega_using [hn])
    fun u₂' e₂ => wp_addi (imm := Layout.strideA) (by decide) fun u₃' e₃ =>
    wp_subi (imm := Layout.laneA 4) (by decide) fun u₄' e₄ => wp_sub fun u₅' e₅ => WP.block_nil ?_
  have O' : Only [.t3, .t4, .t5, .t1] t' u₅' :=
    ((upd_only e₁).trans ((upd_only e₂).trans ((upd_only e₃).trans ((upd_only e₄).trans (upd_only e₅))))).mono
      (by decide)
  have Kt' : Keep [.t0, .t1, .t6] t t' := (K₇.trans k').mono (by decide)
  have hb' : Base hE t' := b₇.ofFrame k' (by decide) fm (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, lR_mem S AU c h _ hk, lR_sub (by decide) (by omega_using [])⟩)
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (lR_frame S hk hz).sub_right (lR_sub (by decide) (by omega_using [])))
  have g5' : u₃'.gpr .t5 = at' S (Layout.laneA (k + 1)) := by
    rw [e₃.gpr, e₂.other _ (by decide), e₁.other _ (by decide), Kt'.gpr _ (by decide), h5, at_add]; rfl
  have hm' : u₅'.mem = t'.mem := O'.mem
  -- the source bytes, as at `t`
  have hsrcB : bytesAt t₇.mem (at' S (b + 2 * p.n * k)) (2 * p.n) = bytesAt t.mem (at' S (b + 2 * p.n * k)) (2 * p.n) := by
    have far : ∀ {m m' : Mem} {o : Nat}, 16 ≤ o → o ≤ 28 → Frame [⟨at' S (Layout.laneA k + p.n + o), 4⟩] m m' →
        bytesAt m' (at' S (b + 2 * p.n * k)) (2 * p.n) = bytesAt m (at' S (b + 2 * p.n * k)) (2 * p.n) :=
      fun h₁ h₂ hf => keepScr hf (Or.inl (by rw [laneA_eq]; rw [oN_eq] at hb₁; omega_using [hk, hn, hb₁, h₂]))
        (by rw [laneA_eq]; omega_using [hk, hn, h₂]) (by omega_using [hb₂])
    rw [far (by decide) (by decide) f₇, far (by decide) (by decide) f₅, far (by decide) (by decide) f₄,
      o₃.mem, far (by decide) (by decide) f₂, o₁.mem]
  -- the fields, through the later writes
  have K := fun {m m' : Mem} {o₁ l₁ o₂ l₂ : Nat} (hf : Frame [⟨at' S (Layout.laneA k + p.n + o₁), l₁⟩] m m')
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ 2 * p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ 2 * p.n + 32)
    (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) => ll_keep hz hf hk hk h₁ h₁' h₂ h₂' (Or.inr h)
  refine ⟨hb'.only O' (by decide), ((Kt'.trans O'.keep)).mono (by decide), ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide), e₁.gpr,
      Kt'.gpr _ (by decide), h3, ← BitVec.ofNat_add, Nat.add_assoc]
  · rw [e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, e₁.other _ (by decide),
      Kt'.gpr _ (by decide), h4, at_add, Nat.mul_succ, Nat.add_assoc]
  · rw [e₅.other _ (by decide), e₄.other _ (by decide), g5']
  · rw [e₅.gpr, e₄.gpr, e₄.other .s2 (by decide), e₃.other .s2 (by decide), e₂.other .s2 (by decide),
      e₁.other .s2 (by decide), hb'.s2, g5']
    exact lane_end S hk
  · rw [hm', K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₇ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₅ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₄ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []), o₃.mem]
    exact y₂
  · rw [hm', K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₇ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₅ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using [])]
    exact y₄
  · rw [hm', K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₇ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using [])]
    exact y₅
  · rw [hm', K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using [])]
    exact y₇
  · rw [hm', ← hsrcB]; exact cp
  · have s : ∀ {o l : Nat}, 16 ≤ o → o + l ≤ 2 * p.n + 32 → ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + o), l⟩ : Region)],
        ∃ R ∈ [lR p S k], Region.Sub r R := fun h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, lR_sub h₁ h₂⟩
    rw [o₁.mem] at f₂
    rw [o₃.mem] at f₄
    rw [hm']
    exact ((((f₂.sub (s (by decide) (by omega_using [hn]))).trans (f₄.sub (s (by decide) (by omega_using [hn])))).trans
      (f₅.sub (s (by decide) (by omega_using [hn])))).trans (f₇.sub (s (by decide) (by omega_using [hn])))).trans
      (fm.sub (s (by decide) (by omega_using [])))

/-! ## What `levels` never changes -/

/-- A range of `scratch` apart from every change `levels` makes. -/
theorem head_disj (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {a l : Nat}
    (h₁ : Layout.oA ≤ a) (h₂ : a + l ≤ Layout.oN) (hw : a + l ≤ Layout.oW ∨ Layout.oW + workUsed ≤ a)
    (h₃ : ∀ k < 4, a + l ≤ Layout.laneA k + p.n + 16 ∨ Layout.laneA k + p.n + 16 + (16 + 2 * p.n) ≤ a) :
    ∀ R ∈ lch p S AU c h σ.sp, Region.Disjoint ⟨at' S a, l⟩ R := by
  have hn := hz.n32
  have hfit := hE.nodes_fit
  intro R hR
  simp only [lch, levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hR
  have ha : 1024 ≤ a := h₁
  have ha' : a + l ≤ 12320 := h₂
  have hw' : a + l ≤ 2048 ∨ 2048 + 1392 ≤ a := hw
  rcases hR with (⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl
  · exact disj_scr S (h₃ k hk) (by omega_using [ha']) (by rw [laneA_eq]; omega_using [hk, hn])
  · exact disj_scr S (by simp only [Layout.oW, workUsed]; omega_using [hw']) (by omega_using [ha']) (by decide)
  · exact disj_scr S (Or.inr (by rw [oFrame3_eq, frameLen_eq]; omega_using [ha])) (by omega_using [ha']) (by decide)
  · exact disj_scr S (Or.inl (by rw [oN_eq]; omega_using [ha'])) (by omega_using [ha']) (by omega_using [hfit])
  · exact (hE.reg.out_scr.sub_right (Offset.sub_base S (by rw [oSigTmp_eq]; omega_using [ha']))).symm
  · exact (hE.stk.sub_right (Offset.sub_base S (by omega_using [ha']))).symm

theorem Base.env {hE : Entry p σ S AU idx c h z₀ pkSeed a16} (hz : Sz p) {t : State} (hb : Base hE t) :
    Env p t.mem S pkSeed a16 := by
  have hn := hz.n32
  refine env_frame hn hE.env hb.frame fun {o l} hr => ?_
  rcases hr with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine head_disj hE hz (by rw [laneA_eq, oA_eq]; omega_using []) (by rw [laneA_eq, oN_eq]; omega_using [hk, hn])
      (Or.inl (by rw [laneA_eq, oW_eq]; omega_using [hk, hn])) fun k' hk' => ?_
    rw [laneA_eq, laneA_eq]
    rcases Nat.lt_or_ge k' k with h' | h'
    · exact Or.inr (by omega_using [h', hn, hk, hk'])
    · exact Or.inl (by omega_using [h', hn, hk, hk'])
  · exact head_disj hE hz (by rw [laneB_eq, oA_eq]; omega_using []) (by rw [laneB_eq, oN_eq]; omega_using [hk, hn])
      (Or.inr (by rw [laneB_eq, oW_eq]; simp only [workUsed]; omega_using [])) fun k' hk' => by
        rw [laneA_eq, laneB_eq]; exact Or.inr (by omega_using [hk', hn])
  · exact head_disj hE hz (by rw [oW_eq, oMid_eq, oA_eq]; omega_using []) (by rw [oW_eq, oMid_eq, oN_eq]; omega_using [])
      (Or.inr (by rw [oW_eq, oMid_eq]; simp only [workUsed]; omega_using [])) fun k' hk' => by
        rw [laneA_eq]; exact Or.inr (by rw [oW_eq, oMid_eq]; omega_using [hk', hn])

/-! ## The four lanes -/

theorem levelLanes_eq (L : Layout) : Tree.levelLanes L =
    .seq (.block (([.addi .t2 .s5 1, .add .t3 .s10 .s7, .addi .t4 .s7 0] : List Instr) ++ mulN L.n .t4 .t5 ++
      ([.add .t4 .t4 .t4, .add .t4 .t4 .s3] : List Instr) ++ lea .t5 .s2 (Layout.laneA 0)))
      (.loop (.block (Tree.nodeLane L)) (.nonzero .t1)) := rfl

/-- The temporaries of the lanes and outputs. -/
abbrev GT : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5, .t6]

/-- `S + oN + 2jn`, as the lanes' messages' base. -/
theorem nodes2 {S : Addr} {j n : Nat} :
    BitVec.ofNat 64 j * BitVec.ofNat 64 n + BitVec.ofNat 64 j * BitVec.ofNat 64 n + at' S Layout.oN =
      at' S (Layout.oN + 2 * j * n) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.add_comm, at_add, show j * n + j * n = 2 * j * n by
    rw [Nat.mul_assoc, Nat.two_mul]]

/-- The loop of the lanes of nodes `j` to `j + 3`, with `m` of the four left. -/
structure LnI (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (t : State) (z B j m : Nat) (u : State) : Prop where
  pos : 0 < m
  le : m ≤ 4
  base : Base hE u
  keep : Keep GT t u
  t2 : u.gpr .t2 = BitVec.ofNat 64 (z + 1)
  t3 : u.gpr .t3 = BitVec.ofNat 64 (B + j + (4 - m))
  t4 : u.gpr .t4 = at' S (Layout.oN + 2 * j * p.n + 2 * p.n * (4 - m))
  t5 : u.gpr .t5 = at' S (Layout.laneA (4 - m))
  lanes : ∀ k < 4 - m, LaneL p u.mem S k (tyA σ S) (kpA σ S) (z + 1) (B + j + k)
    (bytesAt t.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * k)) (2 * p.n))
  frame : Frame ((List.range (4 - m)).map (lR p S)) t.mem u.mem

/-- The lanes of nodes `j` to `j + 3` of height `z + 1`. -/
theorem lanes_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {z B j : Nat} {t : State}
    (hb : Base hE t) (h5 : t.gpr .s5 = BitVec.ofNat 64 z) (hz14 : z < 14)
    (h10 : t.gpr .s10 = BitVec.ofNat 64 B) (h7 : t.gpr .s7 = BitVec.ofNat 64 j) (hB : B + j + 3 < 2 ^ 32)
    (hj : Layout.oN + 2 * j * p.n + 8 * p.n ≤ 65536) :
    WP isa (Tree.levelLanes ⟨p.n, p.len⟩) t fun t' => Base hE t' ∧ Keep GT t t' ∧
      (∀ k < 4, LaneL p t'.mem S k (tyA σ S) (kpA σ S) (z + 1) (B + j + k)
        (bytesAt t.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * k)) (2 * p.n))) ∧
      Frame ((List.range 4).map (lR p S)) t.mem t'.mem := by
  have hn := hz.n32
  have h8 := hz.n8
  rw [levelLanes_eq]
  refine WP.seq ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_addi (imm := 1) (by decide) fun t₁ u₁ => wp_add fun t₂ u₂ => wp_mv fun t₃ u₃ =>
    mulN_ok hz.nv (r := .t4) (tmp := .t5) (by decide) fun t₄ o₄ e₄ => ?_
  rw [← List.append_nil (lea .t5 .s2 _)]
  refine wp_add fun t₅ u₅ => wp_add fun t₆ u₆ => lea_ok (.inl (by decide)) (by decide) fun t₇ o₇ e₇ =>
    WP.block_nil ?_
  have O₇ : Only [.t2, .t3, .t4, .t5] t t₇ :=
    ((upd_only u₁).trans ((upd_only u₂).trans ((upd_only u₃).trans (o₄.trans ((upd_only u₅).trans
      ((upd_only u₆).trans o₇)))))).mono (by decide)
  have hb₇ : Base hE t₇ := hb.only O₇ (by decide)
  have h2 : t₇.gpr .t2 = BitVec.ofNat 64 (z + 1) := by
    rw [o₇.get _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), o₄.get _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h5, ← BitVec.ofNat_add]
  have h3 : t₇.gpr .t3 = BitVec.ofNat 64 (B + j) := by
    rw [o₇.get _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), o₄.get _ (by decide),
      u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), u₁.other _ (by decide), h10, h7, ← BitVec.ofNat_add]
  have ht4₃ : t₃.gpr .t4 = BitVec.ofNat 64 j := by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h7]
  have hs3₄ : t₄.gpr .s3 = at' S Layout.oN := by
    rw [o₄.get _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb.s3]
  have ht4₅ : t₅.gpr .t4 = BitVec.ofNat 64 j * BitVec.ofNat 64 p.n + BitVec.ofNat 64 j * BitVec.ofNat 64 p.n := by
    rw [u₅.gpr, e₄, ht4₃]
  have h4 : t₇.gpr .t4 = at' S (Layout.oN + 2 * j * p.n) := by
    rw [o₇.get _ (by decide), u₆.gpr, ht4₅, u₅.other _ (by decide), hs3₄, nodes2]
  have h5' : t₇.gpr .t5 = at' S (Layout.laneA 0) := by
    rw [e₇, u₆.other _ (by decide), u₅.other _ (by decide), o₄.get _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hb.s2]
  have hm₇ : t₇.mem = t.mem := O₇.mem
  have hoN8 : (Layout.oN + 2 * j * p.n) % 8 = 0 := by rw [Nat.add_mod, mod8_mul h8]; rfl
  refine wpLoop (I := LnI hE t z B j) (fun m => !decide (m = 1)) (fun m => m - 1) (fun m u hu => ?_) 4
    ⟨by decide, Nat.le_refl _, hb₇, O₇.keep.mono (by decide), h2, by rw [h3]; rfl,
      by rw [h4, Nat.sub_self, Nat.mul_zero, Nat.add_zero], h5', fun _ h => absurd h (by omega_using []),
      by rw [Nat.sub_self, hm₇]; simpa using Frame.refl [] t.mem⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = 4 - m := ⟨_, rfl⟩
  have hK : K < 4 := by omega_using [hKd, hu.pos, hu.le]
  have hnK : 2 * p.n * K ≤ 2 * p.n * 3 := Nat.mul_le_mul_left _ (by omega_using [hK])
  refine WP.mono (lane_ok hE hz (k := K) (z := z + 1) (x := B + j) (b := Layout.oN + 2 * j * p.n) hK hu.base
      hu.t2 (by omega_using [hz14]) (by rw [hu.t3, hKd]) (by omega_using [hB, hK])
      (by rw [hu.t4, hKd]) (by rw [hu.t5, hKd]) (by omega_using []) (by omega_using [hj, hnK]) hoN8)
    fun u' ⟨hb', hg', h3', h4', h5'', h1', hl', hf'⟩ => ?_
  have hfu : Frame ((List.range K).map (lR p S)) t.mem u.mem := by rw [hKd]; exact hu.frame
  have hlu : ∀ k < K, LaneL p u.mem S k (tyA σ S) (kpA σ S) (z + 1) (B + j + k)
      (bytesAt t.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * k)) (2 * p.n)) := by rw [hKd]; exact hu.lanes
  have hsrc : bytesAt u.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * K)) (2 * p.n) =
      bytesAt t.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * K)) (2 * p.n) :=
    bytesAt_frame hfu (fun r hr => by
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
      have := List.mem_range.mp hk'
      exact disj_scr S (Or.inr (by rw [laneA_eq, oN_eq]; omega_using [this, hK, hn]))
        (by omega_using [hj, hnK]) (by rw [laneA_eq]; omega_using [this, hK, hn])) (by omega_using [hn])
  rw [hsrc] at hl'
  have hL : ∀ k < K + 1, LaneL p u'.mem S k (tyA σ S) (kpA σ S) (z + 1) (B + j + k)
      (bytesAt t.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * k)) (2 * p.n)) := fun k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · have l := hlu k hk'
      have K' := fun {o l : Nat} (h₁ : 16 ≤ o) (h₂ : o + l ≤ 2 * p.n + 32) =>
        ll_keep hz (o₁ := 16) (l₁ := 16 + 2 * p.n) (k₁ := K) (k₂ := k) (o₂ := o) (l₂ := l) hf' hK
          (by omega_using [hk', hK]) (by decide) (by omega_using []) h₁ h₂ (Or.inl (by omega_using [hk']))
      exact ⟨by rw [K' (by decide) (by omega_using [hn])]; exact l.f16, by rw [K' (by decide) (by omega_using [hn])]; exact l.f20,
        by rw [K' (by decide) (by omega_using [hn])]; exact l.f24, by rw [K' (by decide) (by omega_using [hn])]; exact l.f28,
        by rw [K' (by decide) (by omega_using [])]; exact l.msg⟩
    · exact hl'
  have hF : Frame ((List.range (K + 1)).map (lR p S)) t.mem u'.mem := by
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact frame_cat hfu hf'
  have hG : Keep GT t u' := (hu.keep.trans hg').mono (by decide)
  refine ⟨by rw [eval_nonzero, h1']; congr 1; by_cases e : m = 1 <;> simp [e] <;> omega_using [hKd, hu.pos, hu.le, e],
    fun hc => ?_, fun hc => ⟨by omega_using [hu.pos], ?_⟩⟩
  · have hm : m = 1 := by simpa using hc
    have e' : K + 1 = 4 := by omega_using [hKd, hm]
    rw [e'] at hL hF
    exact ⟨hb', hG, hL, hF⟩
  · have hm : m ≠ 1 := by simpa using hc
    have e' : 4 - (m - 1) = K + 1 := by omega_using [hKd, hu.pos, hu.le, hm]
    refine ⟨by omega_using [hu.pos, hm], by omega_using [hu.le], hb', hG, by rw [hg'.gpr _ (by decide), hu.t2],
      by rw [e', h3', Nat.add_assoc], by rw [e', h4'], by rw [e', h5''], by rw [e']; exact hL, by rw [e']; exact hF⟩

/-! ## The outputs to the nodes -/

theorem levelOut_eq (L : Layout) : Tree.levelOut L =
    ([.addi .t2 .s7 0] : List Instr) ++ mulN L.n .t2 .t3 ++ ([.add .t2 .t2 .s3] : List Instr) ++
      (List.range 4).flatMap (fun k => copyWords .t2 (L.n * k) .s2 (Layout.laneA k + L.n + 32) (L.n / 8)) ++
      ([.addi .s7 .s7 4, .sub .t0 .s7 .s6, .shift .srl .d .t0 .t0 63] : List Instr) := by
  simp only [Tree.levelOut, Thash4.mov, Layout.msgOff, Nat.add_assoc]

/-- Node `j + k`'s place. -/
abbrev oR (p : Params) (S : Addr) (j k : Nat) : Region := ⟨at' S (Layout.oN + j * p.n + p.n * k), p.n⟩

theorem oR_off (n j k : Nat) : Layout.oN + j * n + n * k = Layout.oN + (j + k) * n := by
  rw [Nat.add_mul, Nat.mul_comm n k]; omega_using []

theorem node_fit (hE : Entry p σ S AU idx c h z₀ pkSeed a16) {i : Nat} (hi : i + 1 ≤ c + 8) :
    Layout.oN + i * p.n + p.n ≤ 28960 := by
  have hcap := hE.nodes_fit
  have := Nat.mul_le_mul_right p.n hi
  rw [Nat.succ_mul] at this
  omega_using [this, hcap]

/-- The outputs of the four lanes to nodes `j` to `j + 3`, and `j + 4`. -/
theorem out_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {j P : Nat} {t : State}
    (hb : Base hE t) (h7 : t.gpr .s7 = BitVec.ofNat 64 j) (h6 : t.gpr .s6 = BitVec.ofNat 64 P)
    (hj : j + 4 ≤ c + 8) :
    WP isa (.block (Tree.levelOut ⟨p.n, p.len⟩)) t fun t' => Base hE t' ∧ Keep (.s7 :: GT) t t' ∧
      t'.gpr .s7 = BitVec.ofNat 64 (j + 4) ∧ t'.gpr .t0 = (BitVec.ofNat 64 (j + 4) - BitVec.ofNat 64 P) >>> 63 ∧
      (∀ k < 4, bytesAt t'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = la p t.mem S k 32 p.n) ∧
      Frame ((List.range 4).map (oR p S j)) t.mem t'.mem := by
  have hn := hz.n32
  have h8 := hz.n8
  have hcap := hE.nodes_fit
  have hjn : j * p.n + 4 * p.n ≤ (c + 8) * p.n := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hj
  rw [levelOut_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_mv fun t₁ u₁ => mulN_ok hz.nv (r := .t2) (tmp := .t3) (by decide) fun t₂ o₂ e₂ => ?_
  refine wp_add fun t₃ u₃ => ?_
  have O₃ : Only [.t2, .t3] t t₃ := ((upd_only u₁).trans (o₂.trans (upd_only u₃))).mono (by decide)
  have hb₃ : Base hE t₃ := hb.only O₃ (by decide)
  have h2 : t₃.gpr .t2 = at' S (Layout.oN + j * p.n) := by
    rw [u₃.gpr, e₂, u₃.other _ (by decide) |>.symm.trans (u₃.other _ (by decide)), o₂.get _ (by decide), u₁.gpr,
      u₁.other _ (by decide), h7, hb.s3, ← BitVec.ofNat_mul, BitVec.add_comm, at_add]
  have hm₃ : t₃.mem = t.mem := O₃.mem
  have hfS := hE.scr_fit
  refine WP.block_append (WP.mono (wp_range_flatMap 4 (P := fun K u => Base hE u ∧ Keep [.t6] t₃ u ∧
      (∀ k < K, bytesAt u.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = la p t.mem S k 32 p.n) ∧
      Frame ((List.range K).map (oR p S j)) t₃.mem u.mem)
    ⟨hb₃, Keep.refl _ _, fun _ h => absurd h (by omega_using []), by simpa using Frame.refl [] t₃.mem⟩
    fun K hK u hu => ?_) fun u hu => ?_)
  · obtain ⟨hbu, hgu, hnu, hfu⟩ := hu
    have hw8 : 8 * (p.n / 8) = p.n := by omega_using [h8]
    have hnK : p.n * K ≤ p.n * 3 := Nat.mul_le_mul_left _ (by omega_using [hK])
    have hK8 : (p.n * K) % 8 = 0 := by rw [Nat.mul_mod, h8, Nat.zero_mul, Nat.zero_mod]
    have h2u : u.gpr .t2 = at' S (Layout.oN + j * p.n) := by rw [hgu.gpr _ (by decide), h2]
    have hdst : u.gpr .t2 + BitVec.ofNat 64 (p.n * K) = at' S (Layout.oN + (j + K) * p.n) := by
      rw [h2u, at_add, show Layout.oN + j * p.n + p.n * K = Layout.oN + (j + K) * p.n by
        rw [Nat.add_mul, Nat.mul_comm p.n K]; omega_using []]
    have hsrc : u.gpr .s2 + BitVec.ofNat 64 (Layout.laneA K + p.n + 32) = at' S (Layout.laneA K + p.n + 32) := by
      rw [hbu.s2]
    have hfit : Layout.oN + (j + K) * p.n + p.n ≤ 28960 := by
      have : (j + K) * p.n + p.n ≤ j * p.n + 4 * p.n := by
        rw [Nat.add_mul]; have := Nat.mul_le_mul_right p.n (show K + 1 ≤ 4 by omega_using [hK])
        rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this]
      omega_using [this, hjn, hcap]
    have h8j : (Layout.oN + (j + K) * p.n) % 8 = 0 := by rw [Nat.add_mod, mod8_mul h8]; rfl
    rw [← List.append_nil (copyWords _ _ _ _ _)]
    refine copyWords_ok (by decide) (by decide) (by rw [laneA_eq]; omega_using [hK, hn, hw8])
      (by omega_using [hnK, hn, hw8])
      (by rw [hsrc]; exact hE.al (by rw [laneA_eq]; omega_using [hK, hn]) (by rw [laneA_eq]; omega_using [h8]))
      (by rw [hdst]; exact hE.al (by omega_using [hfit]) h8j)
      ⟨by rw [hsrc, hw8]; exact hE.inScr' hbu.wr (by rw [laneA_eq]; omega_using [hK, hn]),
        by rw [hdst, hw8]; exact hE.inScr hbu.wr (by omega_using [hfit]),
        by rw [hdst, hsrc, hw8]
           exact disj_scr S (Or.inr (by rw [laneA_eq, oN_eq]; omega_using [hK, hn])) (by omega_using [hfit])
             (by rw [laneA_eq]; omega_using [hK, hn]),
        by omega_using [hw8, hn]⟩ fun u' k' fm cp => WP.block_nil ?_
    rw [hdst, hw8] at fm cp
    rw [hsrc] at cp
    have hf' : Frame [oR p S j K] u.mem u'.mem := by
      rwa [show Layout.oN + (j + K) * p.n = Layout.oN + j * p.n + p.n * K by
        rw [Nat.add_mul, Nat.mul_comm K]; omega_using []] at fm
    refine ⟨hbu.ofFrame k' (by decide) hf'
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        refine ⟨⟨at' S Layout.oN, (c + 8) * p.n⟩, by simp [lch, levelsChanges], Offset.sub S (by omega_using []) ?_⟩
        rw [show Layout.oN + j * p.n + p.n * K = Layout.oN + (j + K) * p.n by rw [Nat.add_mul, Nat.mul_comm K]; omega_using []]
        have : (j + K) * p.n + p.n ≤ (c + 8) * p.n := by
          have := Nat.mul_le_mul_right p.n (show j + K + 1 ≤ c + 8 by omega_using [hK, hj])
          rwa [Nat.add_mul, Nat.one_mul] at this
        omega_using [this])
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (Or.inl (by rw [oN_eq]; omega_using [])) (by decide)
          (by rw [show Layout.oN + j * p.n + p.n * K = Layout.oN + (j + K) * p.n by
            rw [Nat.add_mul, Nat.mul_comm K]; omega_using []]; omega_using [hfit])),
      (hgu.trans k').mono (by decide), fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · rw [bytesAt_frame hf' (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            dsimp only [oR]; rw [oR_off]
            have hf₁ := node_fit hE (i := j + k) (by omega_using [hk', hK, hj])
            refine disj_scr S (Or.inl ?_) (by omega_using [hf₁]) (by omega_using [hfit])
            have := Nat.mul_le_mul_right p.n (show j + k + 1 ≤ j + K by omega_using [hk'])
            rw [Nat.succ_mul] at this; omega_using [this]) (by omega_using [hn]),
          hnu k hk']
      · rw [cp, ← hm₃]
        exact bytesAt_frame hfu (fun r hr => by
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
          have := List.mem_range.mp hk'
          dsimp only [oR]; rw [oR_off]
          have hf₁ := node_fit hE (i := j + k') (by omega_using [this, hK, hj])
          exact disj_scr S (Or.inl (by rw [laneA_eq, oN_eq]; omega_using [hK, hn])) (by rw [laneA_eq]; omega_using [hK, hn])
            (by omega_using [hf₁])) (by omega_using [hn])
    · rw [List.range_succ, List.map_append, List.map_singleton]
      exact frame_cat hfu hf'
  · obtain ⟨hbu, hgu, hnu, hfu⟩ := hu
    refine wp_addi (imm := 4) (by decide) fun v₁ w₁ => wp_sub fun v₂ w₂ => wp_srl (by decide) fun v₃ w₃ =>
      WP.block_nil ?_
    have O : Only [.s7, .t0] u v₃ := ((upd_only w₁).trans ((upd_only w₂).trans (upd_only w₃))).mono (by decide)
    have h7' : v₁.gpr .s7 = BitVec.ofNat 64 (j + 4) := by
      rw [w₁.gpr, hgu.gpr _ (by decide), O₃.get _ (by decide), h7, ← BitVec.ofNat_add]
    refine ⟨hbu.only O (by decide), ((O₃.keep.trans hgu).trans O.keep).mono (by decide),
      by rw [w₃.other _ (by decide), w₂.other _ (by decide), h7'], ?_,
      fun k hk => by rw [O.mem]; exact hnu k hk, by rw [O.mem, ← hm₃]; exact hfu⟩
    rw [w₃.gpr, w₂.gpr, h7', w₁.other _ (by decide), hgu.gpr _ (by decide), O₃.get _ (by decide), h6]

/-! ## The call of `thash4` on the lanes `A` -/

/-- The regions a call of `thash4` on the lanes `A` is given: the lanes and `work`. -/
abbrev t4wr (S : Addr) : List Region := [⟨at' S 1024, 4 * 128⟩, ⟨at' S Layout.oW, workLen⟩]

/-- What a call of `thash4` on the lanes `A` changes, from a state whose
stack pointer is `sp`. -/
abbrev t4ch (p : Params) (S : Addr) (sp : Addr) : List Region :=
  (List.range 4).map (fun j => (⟨at' S (Layout.laneA j + p.n + 32), p.n⟩ : Region)) ++
    [⟨at' S Layout.oW, workUsed⟩, below sp t4Stack]

theorem thashArgs_eq (L : Layout) : thashArgs L Layout.oA Layout.strideA (3 * L.n + 32) =
    lea .a0 .s2 1024 ++ (movV .a1 128 ++ (movV .a2 (3 * L.n + 32) ++
      ((.addi .a3 .a0 ((L.n + 32 : Nat) : Int) : Instr) :: lea .a4 .s2 2048))) := by
  simp only [thashArgs, Layout.msgOff, Layout.oA, Layout.strideA, Layout.oW, List.append_assoc, List.cons_append,
    List.nil_append]

/-- What the arguments of a call of `thash4` on `A` leave. -/
structure LArgs (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (u : State) : Prop where
  base : Base hE u
  a0 : u.gpr .a0 = at' S 1024
  a1 : u.gpr .a1 = BitVec.ofNat 64 128
  a2 : u.gpr .a2 = BitVec.ofNat 64 (3 * p.n + 32)
  a3 : u.gpr .a3 = at' S (1024 + p.n + 32)
  a4 : u.gpr .a4 = at' S Layout.oW

theorem largs_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {t : State} (hb : Base hE t) :
    WP isa (.block (thashArgs ⟨p.n, p.len⟩ Layout.oA Layout.strideA (3 * p.n + 32))) t
      fun u => LArgs hE u ∧ Only [.a0, .a1, .a2, .a3, .a4] t u := by
  have hn := hz.n32
  rw [thashArgs_eq, ← List.append_nil (lea .a4 .s2 2048)]
  refine lea_ok (Or.inl (by decide)) (by decide) fun t₁ o₁ e₁ => movV_ok (by decide) fun t₂ o₂ e₂ =>
    movV_ok (by show 3 * p.n + 32 < 2 ^ 31; omega_using [hn]) fun t₃ o₃ e₃ =>
    wp_addi (by show p.n + 32 < 2048; omega_using [hn]) fun t₄ u₄ =>
    lea_ok (Or.inr (by decide)) (by decide) fun t₅ o₅ e₅ => WP.block_nil ?_
  have O : Only [.a0, .a1, .a2, .a3, .a4] t t₅ :=
    (o₁.trans (o₂.trans (o₃.trans ((upd_only u₄).trans o₅)))).mono (by decide)
  have h0 : t₃.gpr .a0 = at' S 1024 := by rw [o₃.get _ (by decide), o₂.get _ (by decide), e₁, hb.s2]
  refine ⟨⟨hb.only O (by decide), ?_, ?_, ?_, ?_, ?_⟩, O⟩
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), h0]
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide), e₂]
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), e₃]
  · rw [o₅.get _ (by decide), u₄.gpr, h0, at_add, Nat.add_assoc]
  · rw [e₅, u₄.other _ (by decide), o₃.get _ (by decide), o₂.get _ (by decide), o₁.get _ (by decide), hb.s2]; rfl

theorem ce_gpr {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

theorem largs_pre (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {u : State} (ha : LArgs hE u) :
    (thash4Contract (famOf p) 4 p.n).pre (u.callEntry.withRegions [] (t4wr S)) ∧
      Covers ([] ++ t4wr S) (u.rd ++ u.wr) ∧ Covers (t4wr S) u.wr := by
  have hn := hz.n32
  have h8 := hz.n8
  have hfit := hE.scr_fit
  have g0 : (u.callEntry.withRegions [] (t4wr S)).gpr .a0 = at' S 1024 := by rw [ce_gpr _ _ (by decide), ha.a0]
  have g1 : (u.callEntry.withRegions [] (t4wr S)).gpr .a1 = BitVec.ofNat 64 128 := by
    rw [ce_gpr _ _ (by decide), ha.a1]
  have g2 : (u.callEntry.withRegions [] (t4wr S)).gpr .a2 = BitVec.ofNat 64 (3 * p.n + 32) := by
    rw [ce_gpr _ _ (by decide), ha.a2]
  have g3 : (u.callEntry.withRegions [] (t4wr S)).gpr .a3 = at' S (1024 + p.n + 32) := by
    rw [ce_gpr _ _ (by decide), ha.a3]
  have g4 : (u.callEntry.withRegions [] (t4wr S)).gpr .a4 = at' S Layout.oW := by rw [ce_gpr _ _ (by decide), ha.a4]
  have h128 : (BitVec.ofNat 64 128).toNat = 128 := rfl
  have hlen : (BitVec.ofNat 64 (3 * p.n + 32)).toNat = 3 * p.n + 32 := by
    rw [BitVec.toNat_ofNat]; omega_using [hn]
  have henv := ha.base.env hz
  have hseed : bytesAt u.mem (at' S 1024) p.n = pkSeed := henv.seedA 0 (by decide)
  have hsp := ha.base.sp
  have hscr := hE.scr_mem ha.base.wr
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try simp only [g0, g1, g2, g3, g4, h128, hlen, State.withRegions_sp, State.callEntry_sp,
    State.withRegions_mem, State.callEntry_mem, State.withRegions_wr, hsp]
  · exact disj_scr S (Or.inl (by decide)) (by decide) (by decide)
  · rw [toNat_at (by omega_using [hfit])]; omega_using [hfit]
  · rw [toNat_at (by rw [oW_eq]; omega_using [hfit]), oW_eq]; simp only [workLen]; omega_using [hfit]
  · exact hE.al (by decide) (by decide)
  · exact hE.al (by decide) (by decide)
  · omega_using []
  · omega_using [h8]
  · omega_using [hn]
  · rw [at_add, Nat.add_assoc]
  · omega_using [hn]
  · exact hE.reg.sp_al
  · exact hE.reg.sp_le
  · exact hE.stk.sub_right (sub_scr S (by decide))
  · exact hE.stk.sub_right (sub_scr S (by decide))
  · exact (FamOk.of_fam7 hz.fam).lenH
  · rw [hseed]; exact henv.ready
  · exact Covers.of_sub fun r hr => by
      simp only [t4wr, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_append_right _ hscr, 1024, rfl, by show (1024 + 4 * 128 : Nat) ≤ 65536; decide⟩
      · exact ⟨_, List.mem_append_right _ hscr, 2048, rfl, by show (2048 + workLen : Nat) ≤ 65536; decide⟩
  · exact Covers.of_sub fun r hr => by
      simp only [t4wr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, hscr, 1024, rfl, by show (1024 + 4 * 128 : Nat) ≤ 65536; decide⟩
      · exact ⟨_, hscr, 2048, rfl, by show (2048 + workLen : Nat) ≤ 65536; decide⟩

/-- What a call of `thash4` on `A` changes is in `lch`, away from frame 3. -/
theorem t4ch_ok (hz : Sz p) (S AU : Addr) (c h : Nat) {sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) :
    ∀ r ∈ t4ch p S sp, (∃ R ∈ lch p S AU c h sp, Region.Sub r R) ∧ Region.Disjoint (frameR S) r := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · exact ⟨⟨_, lR_mem S AU c h _ hj, lR_sub (by decide) (by omega_using [])⟩,
      (lR_frame S hj hz).sub_right (lR_sub (by decide) (by omega_using []))⟩
  · exact ⟨⟨_, by simp [lch, levelsChanges], fun _ h => h⟩, disj_scr S (Or.inl (by decide)) (by decide) (by decide)⟩
  · exact ⟨⟨_, by simp [lch], fun _ h => h⟩, (hstk.sub_right (sub_scr S (by decide))).symm⟩

theorem lr_pres : ∀ r ∈ LR, r ∈ preserved := by decide

/-- A call of `thash4` (any code `t4` meeting its contract with at most
`t4Stack` bytes of stack) on the lanes `A`, messages of `3n + 32` bytes,
from a state with `Base`. -/
theorem lcall_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String)
    {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', Base hE t' → (∀ r ∈ preserved, t'.gpr r = t.gpr r) →
      (∀ j < 4, bytesAt t'.mem (at' S (Layout.laneA j + p.n + 32)) p.n =
        (famOf p).th pkSeed (bytesAt t.mem (at' S (Layout.laneA j)) (3 * p.n + 32)) p.n) →
      Frame (t4ch p S σ.sp) t.mem t'.mem → Q t') :
    WP isa (thashCall ⟨p.n, p.len⟩ name t4 Layout.oA Layout.strideA (3 * p.n + 32)) t Q := by
  have hn := hz.n32
  refine WP.seq (WP.mono (largs_ok hE hz hb) fun u ⟨ha, O⟩ => ?_)
  obtain ⟨hpre, hc, hw⟩ := largs_pre hE hz ha
  refine WP.callAny hv.1 hpre hc hw (fun t' hrd hwr hsp _ hpres hpost => ?_)
    (by have : t4Stack = 608 := rfl; omega_using [hd, this])
  obtain ⟨hout, hfr⟩ := hpost
  have hm : u.mem = t.mem := O.mem
  have hseed : bytesAt t.mem (at' S 1024) p.n = pkSeed := by rw [← hm]; exact (ha.base.env hz).seedA 0 (by decide)
  have h128 : (BitVec.ofNat 64 128).toNat = 128 := rfl
  have hlen : (BitVec.ofNat 64 (3 * p.n + 32)).toNat = 3 * p.n + 32 := by
    rw [BitVec.toNat_ofNat]; omega_using [hn]
  have hl : ∀ j, 1024 + p.n + 32 + j * 128 = Layout.laneA j + p.n + 32 := fun j => by
    rw [laneA_eq]; omega_using []
  have hl' : ∀ j, 1024 + j * 128 = Layout.laneA j := fun j => by rw [laneA_eq]; omega_using []
  simp only [outAt, msg, key, thash4Changes, ce_gpr _ _ (show Reg.a0 ∉ linkRegs by decide),
    ce_gpr _ _ (show Reg.a1 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.a2 ∉ linkRegs by decide),
    ce_gpr _ _ (show Reg.a3 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.a4 ∉ linkRegs by decide),
    ha.a0, ha.a1, ha.a2, ha.a3, ha.a4, h128, hlen, State.withRegions_mem, State.callEntry_mem,
    State.withRegions_sp, State.callEntry_sp, at_add, hl, hl', hseed, hm] at hout hfr
  have hfr' : Frame (t4ch p S σ.sp) t.mem t'.mem := by rw [ha.base.sp] at hfr; exact hfr
  have hc' := t4ch_ok hz S AU c h hE.stk
  exact k t' (ha.base.ofFrame' hrd hwr hsp (fun r hr => hpres r (lr_pres r hr)) (by rw [hm]; exact hfr')
      (fun r hr => (hc' r hr).1) fun r hr => (hc' r hr).2)
    (fun r hr => by rw [hpres r hr, O.gpr r (by revert hr; revert r; decide)]) hout hfr'

/-! ## A group of four nodes -/

/-- The message of lane `k` of `A` to `thash4`. -/
theorem laneL_msg {m : Mem} (henv : Env p m S pkSeed a16) {k ty κ z x : Nat} {M : List Byte} (hk : k < 4)
    (hl : LaneL p m S k ty κ z x M) :
    bytesAt m (at' S (Layout.laneA k)) (3 * p.n + 32) = pkSeed ++ VG.Proof.SlhDsa.fld a16 ty κ z x ++ M := by
  rw [show 3 * p.n + 32 = p.n + 32 + 2 * p.n by omega_using [], lane_msg, henv.seedA k hk, henv.adrsA k hk]
  obtain ⟨f16, f20, f24, f28, fm⟩ := hl
  simp only [la] at f16 f20 f24 f28 fm
  rw [f16, f20, f24, f28, fm]
  simp only [VG.Proof.SlhDsa.fld, List.append_assoc]

/-- What a group does. -/
structure GroupPost (p : Params) (S : Addr) (pkSeed a16 : List Byte) (t t' : State) (z B j P ty κ : Nat) : Prop where
  keep : ∀ g ∈ [Reg.s4, .s5, .s6, .s8, .s9, .s10], t'.gpr g = t.gpr g
  s7 : t'.gpr .s7 = BitVec.ofNat 64 (j + 4)
  t0 : t'.gpr .t0 = (BitVec.ofNat 64 (j + 4) - BitVec.ofNat 64 P) >>> 63
  nodes : ∀ k < 4, bytesAt t'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n =
    (famOf p).th pkSeed (pkSeed ++ VG.Proof.SlhDsa.fld a16 ty κ (z + 1) (B + j + k) ++
      bytesAt t.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * k)) (2 * p.n)) p.n
  frame : Frame ((List.range 4).map (lR p S) ++ [⟨at' S Layout.oW, workUsed⟩] ++ (List.range 4).map (oR p S j) ++
    [below t.sp t4Stack]) t.mem t'.mem

theorem group_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String)
    {z B j P : Nat} {t : State} (hb : Base hE t) (h5 : t.gpr .s5 = BitVec.ofNat 64 z) (hz14 : z < 14)
    (h10 : t.gpr .s10 = BitVec.ofNat 64 B) (h7 : t.gpr .s7 = BitVec.ofNat 64 j)
    (h6 : t.gpr .s6 = BitVec.ofNat 64 P) (hB : B + j + 3 < 2 ^ 32) (hj : 2 * j + 8 ≤ c + 8) :
    WP isa (Tree.levelBody ⟨p.n, p.len⟩ name t4) t fun t' => Base hE t' ∧
      GroupPost p S pkSeed a16 t t' z B j P (tyA σ S) (kpA σ S) := by
  have hroom : Layout.oN + 2 * j * p.n + 8 * p.n ≤ 65536 := by
    have := node_fit hE (i := 2 * j + 7) (by omega_using [hj])
    rw [show (2 * j + 7) * p.n = 2 * j * p.n + 7 * p.n by rw [Nat.add_mul]] at this; omega_using [this]
  refine WP.seq (WP.mono (lanes_ok hE hz hb h5 hz14 h10 h7 hB hroom) fun t₁ ⟨hb₁, hg₁, hl₁, hf₁⟩ => ?_)
  refine WP.seq (lcall_ok hE hz hv hd name hb₁ fun t₂ hb₂ hg₂ hout₂ hf₂ => ?_)
  refine WP.mono (out_ok hE hz hb₂ (j := j) (P := P)
    (by rw [hg₂ _ (by decide), hg₁.gpr _ (by decide), h7])
    (by rw [hg₂ _ (by decide), hg₁.gpr _ (by decide), h6]) (by omega_using [hj]))
    fun t₃ ⟨hb₃, hg₃, h7₃, h0₃, hn₃, hf₃⟩ => ⟨hb₃, ?_⟩
  refine ⟨fun g hg => ?_, h7₃, h0₃, fun k hk => ?_, ?_⟩
  · have hg' : g ∉ (.s7 :: GT) ∧ g ∈ preserved ∧ g ∉ GT := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hg₃.gpr g hg'.1, hg₂ g hg'.2.1, hg₁.gpr g hg'.2.2]
  · rw [hn₃ k hk]; exact (hout₂ k hk).trans (by rw [laneL_msg (hb₁.env hz) hk (hl₁ k hk)])
  · refine ((frame_cat (frame_cat hf₁ hf₂) hf₃).sub fun r hr => ?_)
    simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact ⟨r, by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hr)), fun _ h => h⟩
    · simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl
      · refine ⟨lR p S k, by simp only [List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inl (Or.inl ⟨k, hk, rfl⟩)), ?_⟩
        exact lR_sub (by decide) (by omega_using [])
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨_, by simp [hb.sp], fun _ h => h⟩
    · exact ⟨r, by simp only [List.mem_append]; exact Or.inl (Or.inr hr), fun _ h => h⟩

end VG.Proof.SlhDsa.RISCV64.Levels

namespace VG.Proof.SlhDsa.RISCV64.Levels

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa.X86_64.Levels (step getD_step length_step upNodes_succ length_upNodes)

variable {p : Params} {σ : State} {S AU : Addr} {idx c h z₀ : Nat} {pkSeed a16 : List Byte}

/-- `H`, as the family's tweakable hash of `PK.seed ‖ ADRS ‖ M`. -/
theorem H_th (hz : Sz p) {pk : List Byte} {a : Adrs} (M : List Byte) (hpk : pk.length = p.n) (ha : a.length = 32) :
    H p pk a M = (famOf p).th pk (pk ++ a ++ M) p.n :=
  ((FamOk.of_fam7 hz.fam).tw.H _ _ _ hpk ha).symm

/-- The condition of the groups' loop: `j + 4` below the nodes' number. -/
theorem eval_lt {s : State} {a b : Nat} (h : s.gpr .t0 = (BitVec.ofNat 64 a - BitVec.ofNat 64 b) >>> 63)
    (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : isa.eval (.nonzero .t0) s = some (decide (a < b)) := by
  rw [eval_nonzero, h]
  have e : ((BitVec.ofNat 64 a - BitVec.ofNat 64 b) >>> 63).toNat = if a < b then 1 else 0 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega_using [ha]), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega_using [hb]),
      Nat.shiftRight_eq_div_pow]
    split <;> rename_i hab <;> omega_using [hab, ha, hb]
  by_cases hab : a < b
  · rw [decide_eq_true hab]
    have : (BitVec.ofNat 64 a - BitVec.ofNat 64 b) >>> 63 ≠ 0 := fun h' => by
      have := congrArg BitVec.toNat h'; rw [e, ite_eq_left hab] at this; exact absurd this (by decide)
    simpa using this
  · rw [decide_eq_false hab]
    have : (BitVec.ofNat 64 a - BitVec.ofNat 64 b) >>> 63 = 0 := BitVec.eq_of_toNat_eq (by rw [e, ite_eq_right hab]; rfl)
    simp [this]

/-! ## The groups of a height -/

/-- What a height's groups may change. -/
abbrev lvF (p : Params) (S : Addr) (c : Nat) (sp : Addr) : List Region :=
  (List.range 4).map (lR p S) ++ [⟨at' S Layout.oW, workUsed⟩, ⟨at' S Layout.oN, (c + 8) * p.n⟩, below sp t4Stack]

/-- Before group `j` of height `z + 1`, from the state `t₀` at the level's start. -/
structure LvI (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (t₀ : State) (L : List (List Byte)) (z P j : Nat)
    (u : State) : Prop where
  base : Base hE u
  keep : ∀ g ∈ [Reg.s4, .s5, .s6, .s8, .s9, .s10], u.gpr g = t₀.gpr g
  s7 : u.gpr .s7 = BitVec.ofNat 64 j
  new : ∀ i < j, i < P → bytesAt u.mem (at' S (Layout.oN + i * p.n)) p.n =
    (step p pkSeed a16 (tyA σ S) (kpA σ S) (baseA σ S) z L).getD i []
  old : ∀ i, 2 * j ≤ i → i < 2 * P → bytesAt u.mem (at' S (Layout.oN + i * p.n)) p.n = L.getD i []
  fr : Frame (lvF p S c σ.sp) t₀.mem u.mem

theorem bytesAt_two (m : Mem) (S : Addr) (o n : Nat) :
    bytesAt m (at' S o) (2 * n) = bytesAt m (at' S o) n ++ bytesAt m (at' S (o + n)) n := by
  rw [Nat.two_mul, bytesAt_split]

/-- What a height's groups start from: the state `t₀` after the scan and the halving. -/
structure LvStart (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (t₀ : State) (L : List (List Byte)) (z P : Nat) :
    Prop where
  base : Base hE t₀
  s5 : t₀.gpr .s5 = BitVec.ofNat 64 z
  z14 : z < 14
  s10 : t₀.gpr .s10 = BitVec.ofNat 64 (baseA σ S / 2 ^ (z + 1))
  s7 : t₀.gpr .s7 = BitVec.ofNat 64 0
  s6 : t₀.gpr .s6 = BitVec.ofNat 64 P
  P1 : 1 ≤ P
  Pc : 2 * P ≤ c
  len : L.length = 2 * P
  nodes : ∀ i < 2 * P, bytesAt t₀.mem (at' S (Layout.oN + i * p.n)) p.n = L.getD i []

theorem LvStart.lvi0 {hE : Entry p σ S AU idx c h z₀ pkSeed a16} {t₀ : State} {L : List (List Byte)} {z P : Nat}
    (hs : LvStart hE t₀ L z P) : LvI hE t₀ L z P 0 t₀ :=
  ⟨hs.base, fun _ _ => rfl, by rw [hs.s7], fun i hi => absurd hi (by omega_using []), fun i _ hi => hs.nodes i hi,
    Frame.refl _ _⟩

section
variable {t4 : Prog isa} (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
  (hd : sdepth t4 ≤ t4Stack) (name : String)
include hv hd

/-- A group of height `z + 1`. -/
theorem levelStep_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p)
    {z P : Nat} {L : List (List Byte)} {t₀ : State} (hs : LvStart hE t₀ L z P) {g : Nat} (hjP : 4 * g < P) {u : State}
    (hI : LvI hE t₀ L z P (4 * g) u) :
    WP isa (Tree.levelBody ⟨p.n, p.len⟩ name t4) u fun u' => LvI hE t₀ L z P (4 * (g + 1)) u' ∧
      u'.gpr .t0 = (BitVec.ofNat 64 (4 * g + 4) - BitVec.ofNat 64 P) >>> 63 := by
  have hn := hz.n32
  have h16 := env_a16 hE.env
  have hc13 := hE.c_le hz
  have hbase : baseA σ S < 2 ^ 32 := hE.v1
  have hB : baseA σ S / 2 ^ (z + 1) ≤ baseA σ S / 2 := by
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
  have hz14 := hs.z14
  have hPc := hs.Pc
  have hlen := hs.len
  have hu5 : u.gpr .s5 = BitVec.ofNat 64 z := by rw [hI.keep _ (by decide), hs.s5]
  have hu10 : u.gpr .s10 = BitVec.ofNat 64 (baseA σ S / 2 ^ (z + 1)) := by rw [hI.keep _ (by decide), hs.s10]
  have hu6 : u.gpr .s6 = BitVec.ofNat 64 P := by rw [hI.keep _ (by decide), hs.s6]
  refine WP.mono (group_ok hE hz hv hd name (j := 4 * g) hI.base hu5 hz14 hu10 hI.s7 hu6
    (by omega_using [hB, hbase, hjP, hc13, hPc]) (by omega_using [hjP, hPc])) fun u' ⟨hb', gp⟩ => ?_
  -- the group's frame, as the nodes' places it leaves
  have hfit : ∀ i, i + 1 ≤ c + 8 → Layout.oN + i * p.n + p.n ≤ 28960 := fun i hi => node_fit hE hi
  have keepN : ∀ i, i < 2 * P → (i < 4 * g ∨ 4 * g + 4 ≤ i) →
      bytesAt u'.mem (at' S (Layout.oN + i * p.n)) p.n = bytesAt u.mem (at' S (Layout.oN + i * p.n)) p.n := by
    intro i hi hii
    have hf₁ := hfit i (by omega_using [hi, hPc])
    refine bytesAt_frame gp.frame (fun r hr => ?_) (by omega_using [hn])
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl
    · exact disj_scr S (Or.inr (by rw [laneA_eq, oN_eq]; omega_using [hk, hn])) (by omega_using [hf₁])
        (by rw [laneA_eq]; omega_using [hk, hn])
    · exact disj_scr S (Or.inr (by rw [oN_eq, oW_eq]; simp only [workUsed]; omega_using [])) (by omega_using [hf₁])
        (by decide)
    · dsimp only [oR]; rw [oR_off]
      have hf₂ := hfit (4 * g + k) (by omega_using [hk, hjP, hPc])
      rcases hii with hii | hii
      · refine disj_scr S (Or.inl ?_) (by omega_using [hf₁]) (by omega_using [hf₂])
        have := Nat.mul_le_mul_right p.n (show i + 1 ≤ 4 * g + k by omega_using [hii])
        rw [Nat.succ_mul] at this; omega_using [this]
      · refine disj_scr S (Or.inr ?_) (by omega_using [hf₁]) (by omega_using [hf₂])
        have := Nat.mul_le_mul_right p.n (show 4 * g + k + 1 ≤ i by omega_using [hii, hk])
        rw [Nat.succ_mul] at this; omega_using [this]
    · rw [hI.base.sp]; exact (hE.stk.sub_right (sub_scr S (by omega_using [hf₁]))).symm
  have hI' : LvI hE t₀ L z P (4 * (g + 1)) u' := by
    refine ⟨hb', fun r hr => by rw [gp.keep r hr, hI.keep r hr], by rw [gp.s7]; rfl,
      fun i hi hiP => ?_, fun i hi hiP => ?_, ?_⟩
    · by_cases hlo : i < 4 * g
      · rw [keepN i (by omega_using [hiP]) (Or.inl hlo), hI.new i hlo hiP]
      · have hk : i - 4 * g < 4 := by omega_using [hi, hlo]
        have e := gp.nodes (i - 4 * g) hk
        rw [show 4 * g + (i - 4 * g) = i by omega_using [hlo]] at e
        rw [e, getD_step _ _ _ _ _ _ _ _ (by rw [hlen]; omega_using [hiP]), X86_64.Fors.nodeAdrs_fld h16,
          H_th hz _ (env_pk hE.env) (VG.Proof.SlhDsa.fld_length h16 _ _ _ _),
          show baseA σ S / 2 ^ (z + 1) + 4 * g + (i - 4 * g) = baseA σ S / 2 ^ (z + 1) + i by omega_using [hlo]]
        congr 2
        rw [show Layout.oN + 2 * (4 * g) * p.n + 2 * p.n * (i - 4 * g) = Layout.oN + 2 * i * p.n by
            rw [show 2 * i = 2 * (4 * g) + 2 * (i - 4 * g) by omega_using [hlo], Nat.add_mul,
              Nat.mul_comm 2 (i - 4 * g), Nat.mul_assoc (i - 4 * g), Nat.mul_comm (i - 4 * g)]; omega_using [],
          bytesAt_two, hI.old (2 * i) (by omega_using [hlo]) (by omega_using [hiP]),
          show Layout.oN + 2 * i * p.n + p.n = Layout.oN + (2 * i + 1) * p.n by
            rw [Nat.add_mul (2 * i) 1 p.n, Nat.one_mul]; omega_using [],
          hI.old (2 * i + 1) (by omega_using [hlo]) (by omega_using [hiP])]
    · rw [keepN i hiP (Or.inr (by omega_using [hi])), hI.old i (by omega_using [hi]) hiP]
    · refine hI.fr.trans (gp.frame.sub fun r hr => ?_)
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl
      · exact ⟨_, by simp only [lvF, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl ⟨k, hk, rfl⟩,
          fun _ h => h⟩
      · exact ⟨_, by simp [lvF], fun _ h => h⟩
      · refine ⟨⟨at' S Layout.oN, (c + 8) * p.n⟩, by simp [lvF], ?_⟩
        dsimp only [oR]; rw [oR_off]
        refine Offset.sub S (by omega_using []) ?_
        have := Nat.mul_le_mul_right p.n (show 4 * g + k + 1 ≤ c + 8 by omega_using [hk, hjP, hPc])
        rw [Nat.succ_mul] at this; omega_using [this]
      · exact ⟨_, by simp [lvF, hI.base.sp], fun _ h => h⟩
  exact ⟨hI', gp.t0⟩

/-- The groups of height `z + 1`, from the `2P` nodes `L` of height `z`. -/
theorem level_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p)
    {z P : Nat} {L : List (List Byte)} {t₀ : State} (hs : LvStart hE t₀ L z P) :
    WP isa (.loop (Tree.levelBody ⟨p.n, p.len⟩ name t4) (.nonzero .t0)) t₀ fun t' =>
      ∃ j, P ≤ j ∧ LvI hE t₀ L z P j t' := by
  have hc13 := hE.c_le hz
  have hPc := hs.Pc
  let G := (P + 3) / 4
  refine WP.loop (M := isa) (Inv := fun m u => ∃ g, m = G - g ∧ g < G ∧ LvI hE t₀ L z P (4 * g) u)
    (fun m u hI => ?_) G t₀ ⟨0, by omega_using [], by have := hs.P1; omega_using [this], hs.lvi0⟩
  obtain ⟨g, rfl, hg, hI⟩ := hI
  have hjP : 4 * g < P := by omega_using [hg]
  refine WP.mono (levelStep_ok hv hd name hE hz hs hjP hI) fun u' ⟨hI', h9⟩ => ?_
  have ev := eval_lt h9 (by omega_using [hjP, hc13, hPc]) (by omega_using [hjP, hc13, hPc])
  by_cases hc' : 4 * g + 4 < P
  · exact Or.inr ⟨by rw [ev, decide_eq_true hc'], G - (g + 1), by omega_using [hg, hc'], g + 1, rfl,
      by omega_using [hc'], hI'⟩
  · exact Or.inl ⟨by rw [ev, decide_eq_false hc'], 4 * (g + 1), by omega_using [hc'], hI'⟩

end

/-! ## A height -/

/-- The nodes at the entry state, and those of height `z₀ + r` above them. -/
abbrev L0 (p : Params) (σ : State) (S : Addr) (c : Nat) : List (List Byte) := nodesAt p σ.mem (at' S Layout.oN) c
abbrev up (p : Params) (σ : State) (S : Addr) (c z₀ : Nat) (pkSeed a16 : List Byte) (r : Nat) : List (List Byte) :=
  upNodes p pkSeed a16 (tyA σ S) (kpA σ S) (baseA σ S) z₀ (L0 p σ S c) r

/-- The authentication path's node `r` at the entry state. -/
abbrev oldA (p : Params) (σ : State) (AU : Addr) (r : Nat) : List Byte := bytesAt σ.mem (AU + BitVec.ofNat 64 (r * p.n)) p.n

/-- Before height `z₀ + r`. -/
structure HI (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (r : Nat) (u : State) : Prop where
  base : Base hE u
  s4 : u.gpr .s4 = AU + BitVec.ofNat 64 (r * p.n)
  s5 : u.gpr .s5 = BitVec.ofNat 64 (z₀ + r)
  s6 : u.gpr .s6 = BitVec.ofNat 64 (2 ^ (h - r))
  s8 : u.gpr .s8 = BitVec.ofNat 64 (idx / 2 ^ (z₀ + r))
  s9 : u.gpr .s9 = BitVec.ofNat 64 (capB σ S / 2 ^ (z₀ + r))
  s10 : u.gpr .s10 = BitVec.ofNat 64 (baseA σ S / 2 ^ (z₀ + r + 1))
  nodes : ∀ i < 2 ^ (h - r), bytesAt u.mem (at' S (Layout.oN + i * p.n)) p.n = (up p σ S c z₀ pkSeed a16 r).getD i []
  auth : ∀ r' < h, bytesAt u.mem (AU + BitVec.ofNat 64 (r' * p.n)) p.n =
    if r' < r then xorB (oldA p σ AU r') (pick p.n (up p σ S c z₀ pkSeed a16 r') (capB σ S / 2 ^ (z₀ + r')) idx (z₀ + r'))
    else oldA p σ AU r'

theorem length_L0 : (L0 p σ S c).length = c := by simp [L0, nodesAt]

theorem length_up (hE : Entry p σ S AU idx c h z₀ pkSeed a16) {r : Nat} (hr : r ≤ h) :
    (up p σ S c z₀ pkSeed a16 r).length = 2 ^ (h - r) := by
  rw [up, length_upNodes, length_L0, hE.cnt, Nat.pow_div hr (by decide)]

theorem pow_half {h r : Nat} (hr : r < h) : 2 ^ (h - r) / 2 = 2 ^ (h - (r + 1)) := by
  rw [show h - r = h - (r + 1) + 1 by omega_using [hr], Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]

theorem pow_lt {h r : Nat} (hh : h ≤ 14) : 2 ^ (h - r) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega_using [hh])

theorem path_disj (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {r : Nat} (hr : r < h) :
    ∀ R ∈ lvF p S c σ.sp, Region.Disjoint ⟨AU + BitVec.ofNat 64 (r * p.n), p.n⟩ R := by
  have hn := hz.n32
  have hfit := hE.nodes_fit
  have hl : r * p.n + p.n ≤ h * p.n := by
    have := Nat.mul_le_mul_right p.n (show r + 1 ≤ h by omega_using [hr]); rwa [Nat.succ_mul] at this
  intro R hR
  simp only [lvF, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · exact hE.dAU hl (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])
  · exact hE.dAU hl (by rw [oW_eq, oSigTmp_eq]; simp only [workUsed]; omega_using [])
  · exact hE.dAU hl (by rw [oSigTmp_eq]; omega_using [hfit])
  · exact (hE.reg.stk_out.sub_right (Offset.sub_base AU hl)).symm

/-- Two nodes of the path. -/
theorem path_two (hE : Entry p σ S AU idx c h z₀ pkSeed a16) {r r' : Nat} (hr : r < h) (hr' : r' < h) (hne : r ≠ r') :
    Region.Disjoint ⟨AU + BitVec.ofNat 64 (r * p.n), p.n⟩ ⟨AU + BitVec.ofNat 64 (r' * p.n), p.n⟩ := by
  have hfit := hE.reg.out_fit; simp only at hfit
  have hl : ∀ {x}, x < h → x * p.n + p.n ≤ h * p.n := fun {x} hx => by
    have := Nat.mul_le_mul_right p.n (show x + 1 ≤ h by omega_using [hx]); rwa [Nat.succ_mul] at this
  have hc : r * p.n + p.n ≤ r' * p.n ∨ r' * p.n + p.n ≤ r * p.n := by
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · left; have := Nat.mul_le_mul_right p.n (show r + 1 ≤ r' by omega_using [h']); rwa [Nat.succ_mul] at this
    · right; have := Nat.mul_le_mul_right p.n (show r' + 1 ≤ r by omega_using [h']); rwa [Nat.succ_mul] at this
  exact Offset.disjoint AU hc (by omega_using [hl hr, hfit]) (by omega_using [hl hr', hfit])

/-- After the scan of height `z₀ + r`, from `u`. -/
def ScanQ0 (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (r : Nat) (u t₁ : State) : Prop :=
  Base hE t₁ ∧ Keep (.t5 :: SR) u t₁ ∧
    bytesAt t₁.mem (AU + BitVec.ofNat 64 (r * p.n)) p.n = xorB (bytesAt u.mem (AU + BitVec.ofNat 64 (r * p.n)) p.n)
      (pick p.n (up p σ S c z₀ pkSeed a16 r) (capB σ S / 2 ^ (z₀ + r)) idx (z₀ + r)) ∧
    Frame [⟨AU + BitVec.ofNat 64 (r * p.n), p.n⟩] u.mem t₁.mem

/-- The scan of height `z₀ + r`. -/
theorem scan_part (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {r : Nat} (hr : r < h) {u : State}
    (hI : HI hE r u) :
    WP isa (.seq (.block Tree.scanInit) (.loop (.block (Tree.scanBody ⟨p.n, p.len⟩)) (.nonzero .t0))) u
      (ScanQ0 hE r u) := by
  have hn := hz.n32
  have h8 := hz.n8
  have hc13 := hE.c_le hz
  have hcnt := hE.cnt
  have hidx := hE.idx32
  have hcap : capB σ S < 2 ^ 32 := hE.v0
  have hpow : 2 ^ (h - r) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega_using [])
  have hl : r * p.n + p.n ≤ h * p.n := by
    have := Nat.mul_le_mul_right p.n (show r + 1 ≤ h by omega_using [hr]); rwa [Nat.succ_mul] at this
  let c' := 2 ^ (h - r)
  have hfitn : ∀ i < c', Layout.oN + i * p.n + p.n ≤ 28960 := fun i hi => node_fit hE (by omega_using [hi, hpow, hcnt])
  have hal : ∀ i < c', (at' S Layout.oN + BitVec.ofNat 64 (i * p.n)).toNat % 8 = 0 := fun i hi => by
    rw [at_add]
    exact hE.al (by have := hfitn i hi; omega_using [this, hn]) (by rw [Nat.add_mod, mod8_mul h8]; rfl)
  have hnd : ∀ i < c', InRegions (u.rd ++ u.wr) (at' S Layout.oN + BitVec.ofNat 64 (i * p.n)) p.n := fun i hi => by
    rw [at_add]; exact hE.inScr' hI.base.wr (by have := hfitn i hi; omega_using [this])
  have hdis : ∀ i < c', Region.Disjoint ⟨AU + BitVec.ofNat 64 (r * p.n), p.n⟩
      ⟨at' S Layout.oN + BitVec.ofNat 64 (i * p.n), p.n⟩ := fun i hi => by
    rw [at_add]; exact hE.dAU hl (by rw [oSigTmp_eq]; have := hfitn i hi; omega_using [this])
  exact scan_ok hz (ND := at' S Layout.oN) (AP := AU + BitVec.ofNat 64 (r * p.n))
    (c := c') (I := idx / 2 ^ (z₀ + r)) (A := capB σ S / 2 ^ (z₀ + r)) hI.base.s3 hI.s4 hI.s6 hI.s8 hI.s9
    (Nat.one_le_two_pow) (by omega_using [hpow, hcnt, hc13]) (by have := Nat.div_le_self idx (2 ^ (z₀ + r)); omega_using [this, hidx])
    (by have := Nat.div_le_self (capB σ S) (2 ^ (z₀ + r)); omega_using [this, hcap])
    hal hnd (hE.inAU hI.base.wr hl (by have := hz.n16; omega_using [this])) hdis
    fun t₁ K₁ by₁ f₁ => ⟨hI.base.ofFrame K₁ (by decide) f₁ (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          exact ⟨⟨AU, h * p.n⟩, by simp [lch], Offset.sub_base AU hl⟩)
        (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          exact (hE.dAU hl (by rw [oSigTmp_eq]; decide)).symm),
      K₁, scan_pick (length_up hE (by omega_using [hr])) (fun i hi => by rw [at_add]; exact hI.nodes i hi) by₁, f₁⟩

/-- The halving after the scan: what the groups start from. -/
theorem halve_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {r : Nat} (hr : r < h) {u t₁ : State}
    (hI : HI hE r u) (hq : ScanQ0 hE r u t₁) :
    WP isa (.block Tree.halve) t₁ fun t₃ => LvStart hE t₃ (up p σ S c z₀ pkSeed a16 r) (z₀ + r) (2 ^ (h - (r + 1))) ∧
      Keep (.s6 :: .t5 :: SR) u t₃ ∧ t₃.mem = t₁.mem := by
  have hn := hz.n32
  have hh := hE.h_le
  have hcnt := hE.cnt
  have hpow : 2 ^ (h - r) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega_using [])
  have hl : r * p.n + p.n ≤ h * p.n := by
    have := Nat.mul_le_mul_right p.n (show r + 1 ≤ h by omega_using [hr]); rwa [Nat.succ_mul] at this
  let c' := 2 ^ (h - r)
  have hfitn : ∀ i < c', Layout.oN + i * p.n + p.n ≤ 28960 := fun i hi => node_fit hE (by omega_using [hi, hpow, hcnt])
  obtain ⟨hb₁, hg₁, -, hf₁⟩ := hq
  let P := 2 ^ (h - (r + 1))
  have hPc : 2 * P = c' := by
    show 2 * 2 ^ (h - (r + 1)) = 2 ^ (h - r)
    rw [show h - r = h - (r + 1) + 1 by omega_using [hr], Nat.pow_succ, Nat.mul_comm]
  refine wp_srl (by decide) fun t₂ u₂ => wp_li (imm := 0) (by decide) fun t₃ u₃ => WP.block_nil ?_
  have O : Only [.s6, .s7] t₁ t₃ := ((upd_only u₂).trans (upd_only u₃)).mono (by decide)
  have K₃ : Keep (.s6 :: .t5 :: SR) u t₃ := (hg₁.trans O.keep).mono (by decide)
  have h6 : t₃.gpr .s6 = BitVec.ofNat 64 P := by
    rw [u₃.other _ (by decide), u₂.gpr, hg₁.gpr _ (by decide), hI.s6,
      shr1 (by have := pow_lt (h := h) (r := r) (by omega_using [hh]); omega_using [this]), pow_half hr]
  have hnodes₁ : ∀ i < c', bytesAt t₁.mem (at' S (Layout.oN + i * p.n)) p.n = (up p σ S c z₀ pkSeed a16 r).getD i [] :=
    fun i hi => by
      rw [bytesAt_frame hf₁ (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          exact (hE.dAU hl (by rw [oSigTmp_eq]; omega_using [hfitn i hi])).symm) (by omega_using [hn]),
        hI.nodes i hi]
  exact ⟨⟨hb₁.only O (by decide), by rw [K₃.gpr _ (by decide), hI.s5], by omega_using [hr, hh],
    by rw [K₃.gpr _ (by decide), hI.s10], by rw [u₃.gpr], h6, Nat.one_le_two_pow,
    by rw [hPc]; omega_using [hpow, hcnt], by rw [hPc]; exact length_up hE (by omega_using [hr]),
    fun i hi => by rw [O.mem]; exact hnodes₁ i (by omega_using [hi, hPc])⟩, K₃, O.mem⟩

theorem nextHeight_eq (L : Layout) : Tree.nextHeight L =
    [.addi .s4 .s4 L.n, .addi .s5 .s5 1, .shift .srl .d .s8 .s8 1, .shift .srl .d .s9 .s9 1,
      .shift .srl .d .s10 .s10 1, .addi .t0 .s6 (-((1 : Nat) : Int))] := rfl

theorem wp_seq_seq {a b c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa (.seq a b) s fun t => WP isa c t Q) : WP isa (.seq a (.seq b c)) s Q :=
  WP.seq (WP.mono (WP.seq_iff.mp h) fun _ h' => WP.seq h')

section
variable {t4 : Prog isa} (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
  (hd : sdepth t4 ≤ t4Stack) (name : String)
include hv hd

/-- Height `z₀ + r`: the scan, then the nodes of the height above. -/
theorem height_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p)
    {r : Nat} (hr : r < h) {u : State} (hI : HI hE r u) :
    WP isa (Tree.heightBody ⟨p.n, p.len⟩ name t4) u fun u' => HI hE (r + 1) u' ∧
      u'.gpr .t0 = BitVec.ofNat 64 (2 ^ (h - (r + 1))) - BitVec.ofNat 64 1 := by
  have hn := hz.n32
  have hh := hE.h_le
  have hidx := hE.idx32
  have hcap : capB σ S < 2 ^ 32 := hE.v0
  have hbase : baseA σ S < 2 ^ 32 := hE.v1
  unfold Tree.heightBody
  refine wp_seq_seq (WP.mono (scan_part hE hz hr hI) fun t₁ hq => ?_)
  have hp₁ := hq.2.2.1
  have hf₁ := hq.2.2.2
  refine WP.seq (WP.mono (halve_ok hE hz hr hI hq) fun t₃ ⟨hs₃, K₃, hm₃⟩ => ?_)
  refine WP.seq (WP.mono (level_ok hv hd name hE hz hs₃) fun t₄ ⟨j, hj, hLv⟩ => ?_)
  rw [nextHeight_eq]
  refine wp_addi (by show p.n < 2048; omega_using [hn]) fun v₁ w₁ => wp_addi (imm := 1) (by decide) fun v₂ w₂ =>
    wp_srl (by decide) fun v₃ w₃ => wp_srl (by decide) fun v₄ w₄ => wp_srl (by decide) fun v₅ w₅ =>
      wp_subi (imm := 1) (by decide) fun v₆ w₆ => WP.block_nil ?_
  have O : Only [.s4, .s5, .s8, .s9, .s10, .t0] t₄ v₆ :=
    ((upd_only w₁).trans ((upd_only w₂).trans ((upd_only w₃).trans ((upd_only w₄).trans ((upd_only w₅).trans
      (upd_only w₆)))))).mono (by decide)
  have k₄ : ∀ g ∈ [Reg.s4, .s5, .s6, .s8, .s9, .s10], t₄.gpr g = t₃.gpr g := hLv.keep
  have hshr : ∀ {x m : Nat}, x < 2 ^ 32 → BitVec.ofNat 64 (x / 2 ^ m) >>> 1 = BitVec.ofNat 64 (x / 2 ^ (m + 1)) :=
    fun {x m} hx => by
      rw [shr1 (by have := Nat.div_le_self x (2 ^ m); omega_using [this, hx]), div_pow_succ]
  have h6 : v₅.gpr .s6 = BitVec.ofNat 64 (2 ^ (h - (r + 1))) := by
    rw [w₅.other _ (by decide), w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide),
      w₁.other _ (by decide), k₄ _ (by decide), hs₃.s6]
  refine ⟨⟨hLv.base.only O (by decide), ?_, ?_, by rw [w₆.other _ (by decide), h6], ?_, ?_, ?_,
    fun i hi => ?_, fun r' hr' => ?_⟩, by rw [w₆.gpr, h6]⟩
  · rw [w₆.other _ (by decide), w₅.other _ (by decide), w₄.other _ (by decide), w₃.other _ (by decide),
      w₂.other _ (by decide), w₁.gpr, k₄ _ (by decide), K₃.gpr _ (by decide), hI.s4, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.succ_mul]
  · rw [w₆.other _ (by decide), w₅.other _ (by decide), w₄.other _ (by decide), w₃.other _ (by decide), w₂.gpr,
      w₁.other _ (by decide), k₄ _ (by decide), K₃.gpr _ (by decide), hI.s5, ← BitVec.ofNat_add, Nat.add_assoc]
  · rw [w₆.other _ (by decide), w₅.other _ (by decide), w₄.other _ (by decide), w₃.gpr, w₂.other _ (by decide),
      w₁.other _ (by decide), k₄ _ (by decide), K₃.gpr _ (by decide), hI.s8, hshr hidx, Nat.add_assoc]
  · rw [w₆.other _ (by decide), w₅.other _ (by decide), w₄.gpr, w₃.other _ (by decide), w₂.other _ (by decide),
      w₁.other _ (by decide), k₄ _ (by decide), K₃.gpr _ (by decide), hI.s9, hshr hcap, Nat.add_assoc]
  · rw [w₆.other _ (by decide), w₅.gpr, w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide),
      w₁.other _ (by decide), k₄ _ (by decide), hs₃.s10, hshr hbase, Nat.add_assoc z₀ r 1]
  · rw [O.mem, hLv.new i (by omega_using [hi, hj]) hi, up, up, upNodes_succ]
  · rw [O.mem, bytesAt_frame hLv.fr (path_disj hE hz hr') (by omega_using [hn]), hm₃]
    by_cases e : r' = r
    · subst e
      rw [hp₁, hI.auth r' hr', ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
    · rw [bytesAt_frame hf₁ (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact path_two hE hr' hr e) (by omega_using [hn]),
        hI.auth r' hr']
      by_cases hlt : r' < r
      · rw [ite_eq_left hlt, ite_eq_left (by omega_using [hlt])]
      · rw [ite_eq_right hlt, ite_eq_right (by omega_using [hlt, e])]

end

/-! ## The heights -/

theorem pow_eq_one {k : Nat} : 2 ^ k = 1 ↔ k = 0 := by
  constructor
  · intro e; rcases Nat.eq_zero_or_pos k with h | h
    · exact h
    · have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp h); omega_using [this, e]
  · intro e; rw [e]

section
variable {t4 : Prog isa} (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
  (hd : sdepth t4 ≤ t4Stack) (name : String)
include hv hd

theorem heights_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {u : State} (hI : HI hE 0 u) :
    WP isa (.loop (Tree.heightBody ⟨p.n, p.len⟩ name t4) (.nonzero .t0)) u (HI hE h) := by
  have hh := hE.h_le
  have h1 := hE.h_pos
  refine WP.loop (M := isa) (Inv := fun m v => ∃ r, m = h - r ∧ r < h ∧ HI hE r v) (fun m v hv' => ?_) h u
    ⟨0, by omega_using [], by omega_using [h1], hI⟩
  obtain ⟨r, rfl, hr, hv'⟩ := hv'
  refine WP.mono (height_ok hv hd name hE hz hr hv') fun v' ⟨hv'', h9⟩ => ?_
  have hp : 2 ^ (h - (r + 1)) < 2 ^ 64 := by
    have := pow_lt (h := h) (r := r + 1) (by omega_using [hh]); omega_using [this]
  have ev := eval_nz h9 hp (by decide)
  by_cases e : r + 1 = h
  · subst e
    exact Or.inl ⟨by rw [ev, decide_eq_true (pow_eq_one.mpr (by omega_using []))]; rfl, hv''⟩
  · exact Or.inr ⟨by rw [ev, decide_eq_false (fun h' => e (by have := pow_eq_one.mp h'; omega_using [this, hr]))]; rfl,
      h - (r + 1), by omega_using [hr, e], r + 1, rfl, by omega_using [hr, e], hv''⟩

end

/-! ## The epilogue -/

theorem restore_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', Only Tree.saved t t' → abiPreserved σ t' → Q t') :
    WP isa (.block (restoreRegs 3 Tree.saved)) t Q := by
  rw [← List.append_nil (restoreRegs 3 Tree.saved)]
  refine restoreRegsAt_ok (o := 384) (by decide) (by decide)
    (by rw [hb.s2]; exact hE.al (o := 384) (by decide) (by decide))
    (by rw [hb.s2]; exact hE.inScr' (o := 384) hb.wr (by decide)) fun t' O hR => WP.block_nil ?_
  have hval : ∀ i (hi : i < Tree.saved.length), t'.gpr Tree.saved[i] = σ.gpr Tree.saved[i] := fun i hi => by
    rw [hR i hi, hb.s2]; exact hb.saved i hi
  refine k t' O ⟨fun r hr => ?_, by rw [O.sp, hb.sp], hval 9 (by decide)⟩
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (O.gpr _ (by decide)).trans (hb.keep _ (by decide))
  · exact (O.gpr _ (by decide)).trans (hb.keep _ (by decide))
  · exact hval 0 (by decide)
  · exact hval 1 (by decide)
  · exact hval 2 (by decide)
  · exact hval 3 (by decide)
  · exact hval 4 (by decide)
  · exact hval 5 (by decide)
  · exact hval 6 (by decide)
  · exact hval 7 (by decide)
  · exact hval 8 (by decide)
  · exact (O.gpr _ (by decide)).trans (hb.keep _ (by decide))

/-! ## The whole function -/

theorem getD_nodesAt (m : Mem) (a : Addr) {i : Nat} (hi : i < c) :
    (nodesAt p m a c).getD i [] = bytesAt m (a + BitVec.ofNat 64 (i * p.n)) p.n := by
  simp [nodesAt, List.getD_eq_getElem?_getD, hi]

/-- The heights' invariant at the first height, from the state after the alignment. -/
theorem hi0 (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {u : State} (hs : SH hE z₀ u) : HI hE 0 u := by
  have hn := hz.n32
  have hcnt := hE.cnt
  refine ⟨hs.base, by rw [hs.s4, Nat.zero_mul, BitVec.add_zero], by rw [hs.s5, Nat.add_zero],
    by rw [hs.s6, Nat.sub_zero, hcnt], by rw [hs.s8, Nat.add_zero], by rw [hs.s9, Nat.add_zero],
    by rw [hs.s10, Nat.add_zero], fun i hi => ?_, fun r' hr' => ?_⟩
  · have hic : i < c := by rw [hcnt]; omega_using [hi]
    have hf₁ := node_fit hE (i := i) (by omega_using [hic])
    rw [bytesAt_frame hs.fr (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact disj_scr S (Or.inr (by rw [oN_eq]; omega_using [])) (by omega_using [hf₁]) (by decide)) (by omega_using [hn]),
      up, upNodes, L0, getD_nodesAt _ _ hic, at_add]
  · rw [ite_eq_right (Nat.not_lt_zero _)]
    have hl : r' * p.n + p.n ≤ h * p.n := by
      have := Nat.mul_le_mul_right p.n (show r' + 1 ≤ h by omega_using [hr']); rwa [Nat.succ_mul] at this
    exact bytesAt_frame hs.fr (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact hE.dAU hl (by rw [oSigTmp_eq]; decide)) (by omega_using [hn])

/-- What `levels` does, from the entry state `σ`. -/
structure LevelsPost (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (t : State) : Prop where
  abi : abiPreserved σ t
  frame : Frame (lch p S AU c h σ.sp) σ.mem t.mem
  env : Env p t.mem S pkSeed a16
  top : bytesAt t.mem (at' S Layout.oN) p.n = (up p σ S c z₀ pkSeed a16 h).getD 0 []
  auth : ∀ r < h, bytesAt t.mem (AU + BitVec.ofNat 64 (r * p.n)) p.n =
    xorB (oldA p σ AU r) (pick p.n (up p σ S c z₀ pkSeed a16 r) (capB σ S / 2 ^ (z₀ + r)) idx (z₀ + r))

theorem levels_wp (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String) :
    WP isa (Tree.levels ⟨p.n, p.len⟩ name t4) σ (LevelsPost hE) := by
  refine WP.seq (WP.mono (pro_ok hE) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (align_ok hE h₁) fun t₂ h₂ => ?_)
  refine WP.seq (WP.mono (heights_ok hv hd name hE hz (hi0 hE hz h₂)) fun t₃ h₃ => ?_)
  refine restore_ok hE h₃.base fun t₄ O abi => ⟨abi, by rw [O.mem]; exact h₃.base.frame,
    by rw [O.mem]; exact h₃.base.env hz, ?_, fun r hr => ?_⟩
  · have := h₃.nodes 0 (by rw [Nat.sub_self]; decide)
    rw [Nat.zero_mul, Nat.add_zero] at this
    rw [O.mem]; exact this
  · rw [O.mem, h₃.auth r hr, ite_eq_left hr]

/-- The entry facts of a state of the precondition. -/
theorem entry_of {s : State} (h : (levelsContract p).pre s) :
    ∃ pkSeed a16, Entry p s (s.gpr .a0) (s.gpr .a4) (s.gpr .a5).toNat (s.gpr .a2).toNat (heightsOf s) (s.gpr .a3).toNat
      pkSeed a16 := by
  obtain ⟨hreg, ⟨pkSeed, a16, henv⟩, hx1, h1, hle, hcnt, hcap, hidx, v0, v1, v2, v3⟩ := h
  exact ⟨pkSeed, a16, rfl, hx1, by simp, by simp, rfl, by simp, hreg, henv, h1, hle, hcnt, hcap, hidx, v0, v1, v2, v3⟩

/-- The stack `levels` takes: its `thash4`'s. -/
theorem levels_sdepth (L : Layout) (name : String) (t4 : Prog isa) : sdepth (Tree.levels L name t4) = sdepth t4 := by
  simp [Tree.levels, Tree.align, Tree.heightBody, Tree.levelBody, Tree.levelLanes, thashCall, sdepth]

/-- The first part of `Verified`: from every state of the precondition,
`levels` returns, keeping what the calling convention keeps, in a state of
the postcondition, for any `thash4` meeting its contract within `t4Stack`
bytes of stack. -/
theorem levels_correct (hz : Sz p) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String) :
    ∀ s, (levelsContract p).pre s → ∃ t s', Exec isa (Tree.levels ⟨p.n, p.len⟩ name t4) s t s' ∧
      abiPreserved s s' ∧ (levelsContract p).post s s' := by
  intro s hpre
  obtain ⟨pkSeed, a16, hE⟩ := entry_of hpre
  have hx1 := hE.a1
  obtain ⟨t, s', he, q⟩ := levels_wp hE hz hv hd name
  refine ⟨t, s', he, q.abi, ?_⟩
  intro pkSeed' a16' henv'
  obtain ⟨e₁, e₂⟩ := env_unique hE.env henv'
  subst e₁ e₂
  refine ⟨q.env, ?_, fun r hr => ?_, ?_⟩
  · rw [hx1]; exact q.top
  · rw [q.auth r hr, hx1]
  · rw [hx1]; exact q.frame

end VG.Proof.SlhDsa.RISCV64.Levels
