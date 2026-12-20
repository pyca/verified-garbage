module

-- separate module: a stage of xmssPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsBase
public import VerifiedGarbage.Proof.SlhDsa.Arm.XmssDigits
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7, `xmssPk`: the values, and the prologue

`xmssPk(scratch = r0, idx = r1, sig = r2)` (`Impl/SlhDsa/Arm/Verify.lean`)
computes the root an XMSS signature gives, one chain and one height at a
time. Here: the values it computes, in terms of the entry state `σ` (the
digits `Dg` of the message at `oMsg`, the chains' ends `cEnd`, the WOTS⁺
public key `wpk`, the nodes of the path `pnode`), what every state after its
prologue keeps (`XB`), and its prologue: the saves and the digits
(`entry_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyXmss

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa (adrsOf path)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.VerifyFors (fA mA rB at'_shift toNat_add32 changes_sub InCh inCh_laneA0 inCh_laneB0
  frame_ch low low_sub low_disj)

variable {p : Params}

/-- Arithmetic on the layout's offsets. -/
macro "xlay" : tactic => `(tactic| ((try simp only [fA, mA, rB, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB,
  Layout.strideA, Layout.strideB, Layout.oFidx, Layout.oMsg, Layout.oDigest, Layout.oDigits, Layout.oSave,
  Layout.oFrame, Layout.oVars, Layout.frameLen, Layout.oN, Layout.workLen, workUsed, scratchLen]) <;> omega))

/-! ## The values -/

/-- The message at `oMsg`, at the entry state. -/
def Msg (p : Params) (σ : State) : List Byte := bytesAt σ.mem (at' (σ.gpr .r0) Layout.oMsg) p.n

/-- Its WOTS⁺ digits. -/
def Dg (p : Params) (σ : State) (i : Nat) : Nat := (wotsDigits p (Msg p σ)).getD i 0

/-- The key pair, `idx`. -/
abbrev idxOf (σ : State) : Nat := (σ.gpr .r1).toNat

/-- Piece `i` of the signature: chain `i`'s value (`i < len`), then the
authentication path. -/
def sigX (p : Params) (σ : State) (i : Nat) : Addr := at' (σ.gpr .r2) (i * p.n)

/-- The end of chain `i`. -/
def cEnd (p : Params) (σ : State) (pk a : List Byte) (i : Nat) : List Byte :=
  chain p (bytesAt σ.mem (sigX p σ i) p.n) (Dg p σ i) (15 - Dg p σ i) pk (adrsOf a 0 (idxOf σ) i 0)

/-- The WOTS⁺ public key. -/
def wpk (p : Params) (σ : State) (pk a : List Byte) : List Byte :=
  T p pk (adrsOf a 1 (idxOf σ) 0 0) ((List.range p.len).flatMap fun i => cEnd p σ pk a i)

/-- Node `z` of the path, from the WOTS⁺ public key: the root at `z = h′`. -/
def pnode (p : Params) (σ : State) (pk a : List Byte) (z : Nat) : List Byte :=
  path p pk a 2 0 (idxOf σ) (bytesAt σ.mem (sigX p σ p.len) (p.hp * p.n)) z (wpk p σ pk a)

theorem dg_lt (hP : VP p) (σ : State) (i : Nat) : Dg p σ i < 16 := by
  have := Proof.SlhDsa.wotsDigits_getD_lt (p := p) (Msg p σ) i
  have hw : p.w = 2 ^ p.lgw := rfl
  rw [hw, hP.lgw] at this
  exact this

/-! ## The entry state -/

/-- What the precondition gives. -/
structure Ctx (p : Params) (σ : State) : Prop where
  reg : Regions σ (σ.gpr .r0) [⟨State.addr (σ.gpr .r2), p.xmssSigLen⟩] ⟨State.addr (σ.gpr .r0), 0⟩
  idx : (σ.gpr .r1).toNat < 2 ^ p.hp

theorem Ctx.fit {σ : State} (c : Ctx p σ) : (σ.gpr .r0).toNat + 65536 ≤ 2 ^ 32 := c.reg.scr_fit

theorem Ctx.scr {σ : State} (c : Ctx p σ) : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ σ.wr := by
  rw [c.reg.wr_eq]; exact List.mem_cons_self

theorem Ctx.sig_fit {σ : State} (c : Ctx p σ) : (σ.gpr .r2).toNat + p.xmssSigLen ≤ 2 ^ 32 := by
  have := c.reg.rd_fit _ List.mem_cons_self
  simp only at this
  rwa [addr_toNat] at this

theorem Ctx.sig_rd {σ : State} (c : Ctx p σ) : (⟨State.addr (σ.gpr .r2), p.xmssSigLen⟩ : Region) ∈ σ.rd := by
  rw [c.reg.rd_eq]; exact List.mem_cons_self

theorem xmssSigLen_le (hP : VP p) : p.xmssSigLen ≤ 76 * 32 := by
  simp only [Params.xmssSigLen]
  refine Nat.mul_le_mul ?_ hP.n32
  have := hP.len; have := hP.hp; have := hP.n32; omega

/-- The signature's bytes are outside the changes. -/
theorem sig_keep (hP : VP p) {σ : State} (c : Ctx p σ) {m : Mem} {W : List Region} (hf : Frame W σ.mem m)
    (hW : ∀ r ∈ W, Region.Sub r ⟨State.addr (σ.gpr .r0), 65536⟩) {x l : Nat} (h : x + l ≤ p.xmssSigLen) :
    bytesAt m (at' (σ.gpr .r2) x) l = bytesAt σ.mem (at' (σ.gpr .r2) x) l := by
  have hd := c.reg.rd_scr _ List.mem_cons_self
  have hsl := xmssSigLen_le hP
  refine bytesAt_frame hf (fun r hr => ?_) (by omega)
  exact (hd.sub_left (Offset.sub_base _ h)).sub_right (hW r hr)

/-! ## What every state after the prologue keeps -/

/-- The registers `xmssPk` saves, in frame 1. -/
abbrev xsaved : List Reg := Impl.SlhDsa.Arm.Verify.xsaved

/-- What `xmssPk`'s states keep, from the entry state `σ`, for `PK.seed` `pk`
and the tree's `a16` `a`. -/
structure XB (p : Params) (σ : State) (pk a : List Byte) (u : State) : Prop where
  r4 : u.gpr .r4 = σ.gpr .r0
  r5 : u.gpr .r5 = σ.gpr .r1
  r6 : u.gpr .r6 = σ.gpr .r2
  sp : u.sp = σ.sp
  rd : u.rd = σ.rd
  wr : u.wr = σ.wr
  env : Env p u.mem (σ.gpr .r0) pk a
  saved : ∀ i (h : i < xsaved.length),
    u.mem.readW (at' (σ.gpr .r0) (Layout.oSave 1 0) + BitVec.ofNat 64 (4 * i)) 32 = σ.gpr xsaved[i]
  dig : ∀ i < p.len, digitAt u.mem (σ.gpr .r0) i = Dg p σ i
  frame : Frame (changes p (σ.gpr .r0)) σ.mem u.mem

theorem XB.mono (hP : VP p) {σ u u' : State} {pk a : List Byte} (h : XB p σ pk a u)
    (hsp : u'.sp = u.sp) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr) (g4 : u'.gpr .r4 = u.gpr .r4)
    (g5 : u'.gpr .r5 = u.gpr .r5) (g6 : u'.gpr .r6 = u.gpr .r6)
    {W : List Region} (hf : Frame W u.mem u'.mem) (hin : ∀ r ∈ W, InCh p (σ.gpr .r0) r)
    (hd : ∀ r ∈ W, Region.Disjoint (low (σ.gpr .r0)) r) : XB p σ pk a u' := by
  have hl := hP.len
  have hn := hP.n32
  have fc := frame_ch hf hin
  refine ⟨by rw [g4, h.r4], by rw [g5, h.r5], by rw [g6, h.r6], by rw [hsp, h.sp], by rw [hrd, h.rd],
    by rw [hwr, h.wr], env_changes hP h.env fc, fun i hi => ?_, fun i hi => ?_, h.frame.trans fc⟩
  · have hi9 : i < 9 := hi
    rw [readW_keep hf fun r hr => (hd r hr).sub_left (by
      rw [← at'_add]; exact low_sub _ (by simp only [Layout.oSave, Layout.oFrame, Layout.oVars]; omega)
        (by simp only [Layout.oSave, Layout.oFrame, Layout.oVars, Layout.frameLen]; omega))]
    exact h.saved i hi
  · simp only [digitAt]
    rw [frame_byte hf fun r hr => (hd r hr).sub_left (low_sub _ (by xlay) (by xlay))]
    exact h.dig i hi

/-! ## The prologue -/

/-- Before chain `c`: the chains below it computed, their ends in lane 0 of
`B`; `r7` the chain, `r9` its signature value. -/
structure CI (p : Params) (σ : State) (pk a : List Byte) (c : Nat) (u : State) : Prop where
  xb : XB p σ pk a u
  cl : c ≤ p.len
  r7 : u.gpr .r7 = BitVec.ofNat 32 c
  r9 : u.gpr .r9 = σ.gpr .r2 + BitVec.ofNat 32 (c * p.n)
  ends : ∀ i < c, bytesAt u.mem (at' (σ.gpr .r0) (rB p i)) p.n = cEnd p σ pk a i

/-- The ends so far, in lane 0 of `B`. -/
abbrev endsR (p : Params) (S : BitVec 32) : Region := ⟨at' S (rB p 0), p.len * p.n⟩

theorem CI.mono (hP : VP p) {σ u u' : State} {pk a : List Byte} {c : Nat}
    (h : CI p σ pk a c u) (hsp : u'.sp = u.sp) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr)
    (g : ∀ r, r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r7 ∨ r = .r9 → u'.gpr r = u.gpr r)
    {W : List Region} (hf : Frame W u.mem u'.mem) (hin : ∀ r ∈ W, InCh p (σ.gpr .r0) r)
    (hd : ∀ r ∈ W, Region.Disjoint (low (σ.gpr .r0)) r)
    (hr : ∀ r ∈ W, Region.Disjoint (endsR p (σ.gpr .r0)) r) : CI p σ pk a c u' := by
  have hn := hP.n32
  have hl := hP.len
  refine ⟨h.xb.mono hP hsp hrd hwr (g _ (by simp)) (g _ (by simp)) (g _ (by simp)) hf hin hd, h.cl,
    by rw [g _ (by simp), h.r7], by rw [g _ (by simp), h.r9], fun i hi => ?_⟩
  have hsub : Region.Sub ⟨at' (σ.gpr .r0) (rB p i), p.n⟩ (endsR p (σ.gpr .r0)) := by
    have : i * p.n + p.n ≤ p.len * p.n := by
      have := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.len by have := h.cl; omega); rw [Nat.succ_mul] at this
      exact this
    exact sub_scr _ (by simp only [rB, Nat.zero_mul]; omega) (by simp only [rB, Nat.zero_mul]; omega)
  rw [bytesAt_keep hf (fun r hr' => (hr r hr').sub_left hsub) (by omega)]
  exact h.ends i hi

/-- The prologue: the saves, the arguments to `r4`–`r6`, the digits, and the
first chain. -/
theorem entry_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (hE : Env p σ.mem (σ.gpr .r0) pk a) :
    WP isa (.seq (.block Impl.SlhDsa.Arm.Verify.xpro) (.seq (Impl.SlhDsa.Arm.Xmss.digits (Impl.SlhDsa.Arm.Shake.layout p))
      (.block ([.mov .r7 (.imm 0), Impl.SlhDsa.Arm.mov .r9 .r6] : List Instr)))) σ (CI p σ pk a 0) := by
  have hfit := c.fit
  have hl := hP.len
  have hn := hP.n32
  unfold Impl.SlhDsa.Arm.Verify.xpro Impl.SlhDsa.Arm.saveRegs
  rw [show Impl.SlhDsa.Arm.Shake.layout p = ⟨p.n, p.len⟩ from rfl]
  refine WP.seq ?_
  refine WP.block_append (WP.mono (saveRegsAt_ok (b := .r0) (o := Layout.oSave 1 0) (rs := xsaved) (by decide)
    (by rw [show xsaved.length = 9 from rfl]; simp only [Layout.oSave, Layout.oFrame, Layout.oVars, Layout.frameLen]
        omega)
    (in_scr c.scr (by decide))) fun s₀ h₀ => ?_)
  refine wp_movr fun s₁ u₁ => wp_movr fun s₂ u₂ => wp_movr fun s₃ u₃ => WP.block_nil ?_
  have k3 : Keep σ s₃ := h₀.keep.trans ((upd_keep u₁).trans ((upd_keep u₂).trans (upd_keep u₃)))
  have m3 : s₃.mem = s₀.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have r4 : s₃.gpr .r4 = σ.gpr .r0 := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h₀.gpr]
  have r5 : s₃.gpr .r5 = σ.gpr .r1 := by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h₀.gpr]
  have r6 : s₃.gpr .r6 = σ.gpr .r2 := by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h₀.gpr]
  have fs : Frame [⟨at' (σ.gpr .r0) (Layout.oSave 1 0), 36⟩] σ.mem s₃.mem := by
    rw [m3]; exact h₀.frame
  have hmsg : bytesAt s₃.mem (at' (σ.gpr .r0) Layout.oMsg) p.n = Msg p σ :=
    keepB fs (by xlay) (by xlay) (by xlay)
  refine WP.seq (WP.mono (Xmss.digits_ok hP.nn hP.len hP.lgw r4 ⟨hfit, by rw [k3.wr]; exact c.scr⟩)
    fun s₄ ⟨hd₄, fd₄, g₄, k₄⟩ => ?_)
  rw [hmsg] at hd₄
  refine wp_mov (eval_imm (by decide)) fun s₅ u₅ => wp_movr fun s₆ u₆ => WP.block_nil ?_
  have k6 : Xmss.KeepM σ s₆ := (Xmss.KeepM.of k3).trans (k₄.trans (Xmss.KeepM.of ((upd_keep u₅).trans (upd_keep u₆))))
  have m6 : s₆.mem = s₄.mem := by rw [u₆.mem, u₅.mem]
  have g6 : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → r ≠ .r7 → r ≠ .r9 → s₆.gpr r = s₃.gpr r :=
    fun r h0 h1 h2 h3 h12 h7 h9 => by rw [u₆.other _ h9, u₅.other _ h7, g₄ r h0 h1 h2 h3 h12]
  have fr : Frame (changes p (σ.gpr .r0)) σ.mem s₆.mem := by
    rw [m6]
    refine (frame_ch fs fun r hr => ?_).trans (frame_ch fd₄ fun r hr => ?_)
    · rw [List.mem_singleton.mp hr]
      refine ⟨⟨at' (σ.gpr .r0) Layout.oVars, 4 * Layout.frameLen⟩,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
      exact sub_scr _ (by decide) (by decide)
    · rw [List.mem_singleton.mp hr]
      refine ⟨⟨at' (σ.gpr .r0) Layout.oDigits, 128⟩, List.mem_append_right _ List.mem_cons_self, ?_⟩
      exact sub_scr _ (Nat.le_refl _) (by omega)
  refine ⟨⟨by rw [g6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r4],
    by rw [g6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r5],
    by rw [g6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r6],
    k6.sp, k6.rd, k6.wr, env_changes hP hE fr, fun i hi => ?_, fun i hi => by rw [m6]; exact hd₄ i hi, fr⟩,
    Nat.zero_le _, by rw [u₆.other _ (by decide), u₅.gpr]; rfl, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · have hi9 : i < 9 := hi
    have hd : ∀ r ∈ [(⟨at' (σ.gpr .r0) Layout.oDigits, p.len⟩ : Region)],
        Region.Disjoint ⟨at' (σ.gpr .r0) (Layout.oSave 1 0) + BitVec.ofNat 64 (4 * i), 4⟩ r := fun r hr => by
      rw [List.mem_singleton.mp hr, ← at'_add]
      exact disj_scr _ (.inl (by xlay)) (by xlay) (by xlay)
    rw [m6, readW_keep fd₄ hd, m3]
    exact h₀.words i hi
  · rw [u₆.gpr, u₅.other _ (by decide), g₄ _ (by decide) (by decide) (by decide) (by decide) (by decide), r6, Nat.zero_mul,
      BitVec.add_zero]

end VG.Proof.SlhDsa.Arm.VerifyXmss
