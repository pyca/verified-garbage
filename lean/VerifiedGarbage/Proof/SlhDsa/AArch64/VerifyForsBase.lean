module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.AArch64.ForsFront
public import VerifiedGarbage.Proof.Framework.AArch64.Spill
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Verify
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
public import VerifiedGarbage.Proof.SlhDsa.VerifyTopSpec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA (SHAKE) on AArch64, `forsPk`: what holds throughout, the prologue, a lane's tree

`forsPk(scratch = x0, sig = x1, kp = x2)` (`Impl/SlhDsa/AArch64/Verify.lean`)
saves the caller's `x19`–`x25` and `x30` in frame 2 (`slotsF`), keeps
`scratch`, `kp` and `sig` in `x19`–`x21` and computes the FORS indices
(`entry_ok`). Throughout (`FK`), it keeps those, the caller's `x26`–`x28`, the
stack pointer, the permissions, the low halves of `v8`–`v15`, `Env`, the
saved registers and the indices, and changes memory only in `changes p S`.
A group's steps write only `gw` (`work`, the lanes `A` but their `PK.seed`
and `a16`, the roots in lane 0 of `B`), which keeps all of that (`FK.keep`).

A lane's tree `t₀ + k` (`tOf`) and its signature (`treeSig_ok`); a loop over
the four lanes (`overLanes_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.ForsPk

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt shake256)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Proof.SlhDsa.AArch64.TreeBase (in_scr in_scr' disj_scr bytesAt_frame readW_frame byte_frame env_frame
  regions_scr)
open VG.Proof.MlKem.AArch64 (Only Keep)

variable {p : Params}

/-! ## The parameters -/

/-- The parameters `forsPk` is proved for (`X86_64.FPar`, with `Sz`). -/
structure FP (p : Params) : Prop where
  sz : Sz p
  a1 : 1 ≤ p.a
  a : p.a ≤ 14
  k1 : 1 ≤ p.k
  k : p.k ≤ 35
  md : p.mdLen = (p.k * p.a + 7) / 8
  ka : p.k * p.a ≤ 8 * 61
  k8 : 8 ≤ p.k

theorem fp_of (hz : Sz p) (hp : X86_64.ForsCT.P6 p) : FP p := by
  have hmd : p.mdLen = (p.k * p.a + 7) / 8 := rfl
  rcases hp with ⟨_, ha, hk⟩ | ⟨_, ha, hk⟩ | ⟨_, ha, hk⟩ | ⟨_, ha, hk⟩ | ⟨_, ha, hk⟩ | ⟨_, ha, hk⟩ <;>
    exact ⟨hz, by omega, by omega, by omega, by omega, hmd, by rw [ha, hk]; decide, by omega⟩

theorem FP.n32 (h : FP p) : p.n ≤ 32 := h.sz.n32
theorem FP.n16 (h : FP p) : 16 ≤ p.n := h.sz.n16
theorem FP.n8 (h : FP p) : p.n % 8 = 0 := h.sz.n8
theorem FP.nv (h : FP p) : p.n = 16 ∨ p.n = 24 ∨ p.n = 32 := h.sz.nv

theorem FP.pa (h : FP p) : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) h.a

theorem FP.kn (h : FP p) : p.k * p.n ≤ 35 * 32 := Nat.mul_le_mul h.k h.n32

/-- A tree's leaves, below `2³²`. -/
theorem FP.leaf (h : FP p) {t i : Nat} (ht : t < p.k) (hi : i < 2 ^ p.a) : t * 2 ^ p.a + i < 2 ^ 32 := by
  have : (t + 1) * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul (by have := h.k; omega) h.pa
  rw [Nat.succ_mul] at this; omega

theorem forsSigLen_eq (p : Params) : p.forsSigLen = p.n * (p.k * (p.a + 1)) := by
  simp only [Params.forsSigLen, Nat.add_comm 1 p.a, Nat.mul_comm _ p.n]

/-- Tree `t`'s nodes in the signature: node `j ≤ a` (0 its private key value). -/
theorem forsSig_le {t : Nat} (ht : t < p.k) {j : Nat} (hj : j ≤ p.a) :
    p.n * (t * (p.a + 1)) + p.n * j + p.n ≤ p.forsSigLen := by
  rw [forsSigLen_eq, ← Nat.mul_add, ← Nat.mul_succ]
  refine Nat.mul_le_mul_left _ ?_
  have : (t + 1) * (p.a + 1) ≤ p.k * (p.a + 1) := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at this; omega

/-! ## The layout -/

theorem laneA_eq (k : Nat) : Layout.laneA k = 3136 + 128 * k := rfl
theorem laneB0_eq : Layout.laneB 0 = 3648 := rfl
theorem oFidx_eq : Layout.oFidx = 2048 := rfl
theorem oDigest_eq : Layout.oDigest = 1792 := rfl
theorem oMsg_eq : Layout.oMsg = 1984 := rfl

/-- Frame 2's slots of the registers `forsPk` saves. -/
def slotsF : List (Reg × Nat) :=
  [(.x19, 1280), (.x20, 1288), (.x21, 1296), (.x22, 1304), (.x23, 1312), (.x24, 1320), (.x25, 1328), (.x30, 1336)]

theorem fpro_eq : Impl.SlhDsa.AArch64.Verify.fpro =
    Spill.saveCode .x0 slotsF ++ ([.addImm .x .x19 .x0 0, .addImm .x .x21 .x1 0, .addImm .x .x20 .x2 0] : List Instr) :=
  rfl

theorem slotsF_in : ∀ q ∈ slotsF, 1280 ≤ q.2 ∧ q.2 + 8 ≤ 1360 := by decide
theorem slotsF_ok : ∀ q ∈ slotsF, q.2 % 8 = 0 ∧ q.2 < 32768 := by decide

/-! ## What holds throughout -/

/-- The entry state `σ`, with `scratch` at `S` and the signature at `sig`. -/
structure Ctx (p : Params) (σ : State) (S sig : Addr) : Prop where
  x0 : σ.gpr .x0 = S
  x1 : σ.gpr .x1 = sig
  R : Regions σ S [⟨sig, p.forsSigLen⟩] ⟨S, 0⟩
  kp : (σ.gpr .x2).toNat < 2 ^ 32

theorem Ctx.scr {σ : State} {S sig : Addr} (c : Ctx p σ S sig) : (⟨S, 65536⟩ : Region) ∈ σ.wr := regions_scr c.R

theorem Ctx.fit {σ : State} {S sig : Addr} (c : Ctx p σ S sig) : S.toNat + 65536 ≤ 2 ^ 64 := c.R.scr_fit

theorem Ctx.sigR {σ : State} {S sig : Addr} (c : Ctx p σ S sig) : (⟨sig, p.forsSigLen⟩ : Region) ∈ σ.rd := by
  rw [c.R.rd_eq]; exact List.mem_singleton_self _

theorem Ctx.sfit {σ : State} {S sig : Addr} (c : Ctx p σ S sig) : sig.toNat + p.forsSigLen ≤ 2 ^ 64 :=
  c.R.rd_fit _ (List.mem_singleton_self _)

theorem Ctx.sss {σ : State} {S sig : Addr} (c : Ctx p σ S sig) : Region.Disjoint ⟨sig, p.forsSigLen⟩ ⟨S, 65536⟩ :=
  c.R.rd_scr _ (List.mem_singleton_self _)

/-- What holds throughout, with `PK.seed` `pk`, the tree's `a16` `a`, the indices `I`. -/
structure FK (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t : State) : Prop where
  x19 : t.gpr .x19 = S
  x20 : t.gpr .x20 = σ.gpr .x2
  x21 : t.gpr .x21 = sig
  cs : ∀ r ∈ [Reg.x26, .x27, .x28], t.gpr r = σ.gpr r
  sp : t.sp = σ.sp
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  vcs : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64
  env : Env p t.mem S pk a
  saved : Spill.Saved S σ.gpr slotsF t.mem
  fidx : ∀ i < p.k, t.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (I i)
  frame : Frame (changes p S ++ [below σ.sp t4Stack]) σ.mem t.mem
  sp_le : t4Stack ≤ σ.sp.toNat
  stk : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩

theorem FK.spLe {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t : State}
    (h : FK p σ S sig pk a I t) : t4Stack ≤ t.sp.toNat := by rw [h.sp]; exact h.sp_le

theorem FK.stkS {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t : State}
    (h : FK p σ S sig pk a I t) : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩ := by rw [h.sp]; exact h.stk

/-- What a group's steps write. -/
def tailA (p : Params) (S : Addr) (k : Nat) : Region := ⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩

def gw (p : Params) (S sp : Addr) : List Region :=
  ⟨S, workUsed⟩ :: ((List.range 4).map (tailA p S) ++ [below sp t4Stack] ++
    [⟨at' S (Layout.laneB 0 + p.n + 32), p.k * p.n⟩])

theorem tailA_gw (S sp : Addr) {k : Nat} (hk : k < 4) : tailA p S k ∈ gw p S sp :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))

theorem work_gw (S sp : Addr) : (⟨S, workUsed⟩ : Region) ∈ gw p S sp := List.mem_cons_self

theorem roots_gw (S sp : Addr) : (⟨at' S (Layout.laneB 0 + p.n + 32), p.k * p.n⟩ : Region) ∈ gw p S sp :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem stk_gw (S sp : Addr) : below sp t4Stack ∈ gw p S sp :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))

theorem gw_changes (hF : FP p) (S sp : Addr) :
    ∀ r ∈ gw p S sp, ∃ R ∈ changes p S ++ [below sp t4Stack], Region.Sub r R := by
  have hn := hF.n32
  have hkn := hF.kn
  intro r hr
  simp only [gw, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | (⟨k, hk, rfl⟩ | rfl) | rfl
  · exact ⟨_, List.mem_append_left _ (by simp [changes]), fun _ h => h⟩
  · refine ⟨_, List.mem_append_left _ ?_, fun _ h => h⟩
    simp only [changes, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
    exact .inl (.inr ⟨k, hk, List.mem_cons_self⟩)
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), fun _ h => h⟩
  · refine ⟨⟨at' S (Layout.laneB 0 + p.n + 16), Layout.strideB - p.n - 16⟩, List.mem_append_left _ ?_, ?_⟩
    · simp only [changes, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
      exact .inl (.inr ⟨0, by decide, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    · exact Offset.sub S (by omega) (by simp only [Layout.strideB, laneB0_eq]; omega)

/-- A part of `scratch` past `work`, outside the lanes `A`'s tails and the roots, is outside `gw`. -/
theorem gw_disj (hF : FP p) (S : Addr) {sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {o l : Nat}
    (h₀ : workUsed ≤ o) (h₁ : o + l ≤ 65536)
    (hA : ∀ k < 4, o + l ≤ 3136 + 128 * k + p.n + 16 ∨ 3136 + 128 * (k + 1) ≤ o)
    (hB : o + l ≤ 3648 + p.n + 32 ∨ 3648 + p.n + 32 + p.k * p.n ≤ o) :
    ∀ r ∈ gw p S sp, Region.Disjoint ⟨at' S o, l⟩ r := by
  have hn := hF.n32
  have hkn := hF.kn
  intro r hr
  simp only [gw, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | (⟨k, hk, rfl⟩ | rfl) | rfl
  · have := disj_scr (o := o) (l := l) (o' := 0) (l' := workUsed) S (by omega) h₁ (by simp only [workUsed]; omega)
    simpa using this
  · have := hA k hk
    simp only [tailA, laneA_eq, Layout.strideA]
    exact disj_scr S (by omega) h₁ (by omega)
  · exact (hstk.sub_right (TreeBase.sub_scr S h₁)).symm
  · rw [laneB0_eq]; exact disj_scr S hB h₁ (by omega)

theorem changes_scr (hF : FP p) (S : Addr) : ∀ r ∈ changes p S, Region.Sub r ⟨S, 65536⟩ := by
  have hn := hF.n32
  intro r hr
  simp only [changes, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((h | h) | ⟨k, hk, h | h⟩) | (h | h | h | h | h) <;> subst h
  · exact Region.sub_prefix (by simp [workUsed])
  all_goals first
    | exact Offset.sub_base S (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
    | exact Offset.sub_base S (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oVars, Layout.frameLen]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oDigits]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oN, Layout.nodeSlots]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oMsg]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oFidx]; omega)

/-- `Env` past a frame apart from the lanes' `PK.seed` and `a16`. -/
theorem env_keep {m m' : Mem} {S : Addr} {pk a : List Byte} {rs : List Region} (he : Env p m S pk a)
    (hf : Frame rs m m')
    (hd : ∀ k < 4, ∀ r ∈ rs, Region.Disjoint ⟨at' S (Layout.laneA k), p.n + 16⟩ r ∧
      Region.Disjoint ⟨at' S (Layout.laneB k), p.n + 16⟩ r) (ht : ∀ r ∈ rs, Region.Disjoint (tabR S) r)
    (hn : p.n ≤ 32) : Env p m' S pk a := by
  have sub : ∀ (o x l : Nat), x + l ≤ p.n + 16 →
      Region.Sub ⟨at' S (o + x), l⟩ ⟨at' S o, p.n + 16⟩ := fun o x l h => by
    rw [← TreeBase.at_add]; exact Offset.sub_base _ h
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, (famOf p).tab_frame he.tab hf ht⟩
  · rw [← he.seedA k hk, ← Nat.add_zero (Layout.laneA k)]
    exact bytesAt_frame hf (fun r hr => ((hd k hk r hr).1).sub_left (sub _ 0 p.n (by omega))) (by omega)
  · rw [← he.seedB k hk, ← Nat.add_zero (Layout.laneB k)]
    exact bytesAt_frame hf (fun r hr => ((hd k hk r hr).2).sub_left (sub _ 0 p.n (by omega))) (by omega)
  · rw [← he.adrsA k hk]
    exact bytesAt_frame hf (fun r hr => ((hd k hk r hr).1).sub_left (sub _ p.n 16 (by omega))) (by omega)
  · rw [← he.adrsB k hk]
    exact bytesAt_frame hf (fun r hr => ((hd k hk r hr).2).sub_left (sub _ p.n 16 (by omega))) (by omega)

/-- `gw` keeps `Env`. -/
theorem env_gw (hF : FP p) {m m' : Mem} {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩)
    {pk a : List Byte} (he : Env p m S pk a)
    (hf : Frame (gw p S sp) m m') : Env p m' S pk a := by
  have hn := hF.n32
  have hkn := hF.kn
  refine env_keep he hf (fun k hk r hr => ⟨?_, ?_⟩) (fun r hr => ?_) hn
  rotate_left 2
  · exact gw_disj hF S hstk (o := tabOff) (l := tabLen) (by simp only [workUsed, tabOff]; omega)
      (by simp only [tabOff, tabLen]; omega) (fun j hj => Or.inl (by simp only [tabOff, tabLen]; omega))
      (Or.inl (by simp only [tabOff, tabLen]; omega)) r hr
  · rw [laneA_eq]
    exact gw_disj hF S hstk (by simp only [workUsed]; omega) (by omega) (fun j hj => by omega) (by omega) r hr
  · simp only [Layout.laneB, Layout.oB, Layout.strideB]
    exact gw_disj hF S hstk (by simp only [workUsed]; omega) (by omega) (fun j hj => by omega) (by omega) r hr

/-- `FK` past a step that writes only `gw` and keeps `x19`–`x21` and `x26`–`x28`. -/
theorem FK.keep {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t t' : State} (hF : FP p)
    (h : FK p σ S sig pk a I t) {rs : List Reg} (hk : Keep rs t t') (h19 : Reg.x19 ∉ rs) (h20 : Reg.x20 ∉ rs)
    (h21 : Reg.x21 ∉ rs) (h28 : ∀ r ∈ [Reg.x26, .x27, .x28], r ∉ rs) (hf : Frame (gw p S σ.sp) t.mem t'.mem) : FK p σ S sig pk a I t' := by
  have hn := hF.n32
  have hkn := hF.kn
  have hk35 := hF.k
  have hstk := h.stk
  refine ⟨by rw [hk.gpr _ h19, h.x19], by rw [hk.gpr _ h20, h.x20], by rw [hk.gpr _ h21, h.x21],
    fun r hr => by rw [hk.gpr _ (h28 r hr), h.cs r hr], by rw [hk.sp, h.sp], by rw [hk.rd, h.rd], by rw [hk.wr, h.wr],
    fun r hr => by rw [hk.vcs r hr, h.vcs r hr], env_gw hF hstk h.env hf, ?_, fun i hi => ?_, ?_, h.sp_le, h.stk⟩
  · refine h.saved.frame_in (lo := 1280) (n := 80) slotsF_in hf fun r hr => ?_
    exact gw_disj hF S hstk (by simp only [workUsed]; omega) (by omega) (fun j hj => by omega) (by omega) r hr
  · rw [readW_frame hf fun r hr => gw_disj hF S hstk (by rw [oFidx_eq]; simp only [workUsed]; omega)
      (by rw [oFidx_eq]; omega) (fun j hj => by rw [oFidx_eq]; omega) (by rw [oFidx_eq]; omega) r hr, h.fidx i hi]
  · exact h.frame.trans (hf.sub (gw_changes hF S σ.sp))

/-- The signature's bytes are the entry's. -/
theorem FK.sig {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t : State} (hF : FP p)
    (c : Ctx p σ S sig) (h : FK p σ S sig pk a I t) {o l : Nat} (hol : o + l ≤ p.forsSigLen) :
    bytesAt t.mem (sig + BitVec.ofNat 64 o) l = bytesAt σ.mem (sig + BitVec.ofNat 64 o) l :=
  bytesAt_frame h.frame (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact (c.sss.sub_left (Offset.sub_base sig hol)).sub_right (changes_scr hF S r hr)
      · simp only [List.mem_singleton] at hr; subst hr
        exact ((c.R.stk_rd _ (List.mem_singleton_self _)).sub_right (Offset.sub_base sig hol)).symm)
    (by have := c.sfit; omega)

/-! ## The prologue and the indices -/

/-- The indices, from the digest's bytes at the entry. -/
abbrev Ix (p : Params) (m : Mem) (S : Addr) : Nat → Nat := Fors.ixv m S p.a

theorem ix_lt (m : Mem) (S : Addr) (t : Nat) : Ix p m S t < 2 ^ p.a := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem entry_ok (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    (hE : Env p σ.mem S pk a) :
    WP isa (.seq (.block Impl.SlhDsa.AArch64.Verify.fpro) (.seq (Impl.SlhDsa.AArch64.Fors.indices p.a p.k)
      (.block (Impl.SlhDsa.AArch64.movV .x22 (p.k - 4))))) σ fun t =>
      FK p σ S sig pk a (Ix p σ.mem S) t ∧ t.gpr .x22 = BitVec.ofNat 64 (p.k - 4) := by
  have hn32 := hF.n32
  have hwS := c.scr
  have hS := c.x0
  refine WP.seq ?_
  rw [fpro_eq]
  refine Spill.save_ok slotsF_ok (fun q hq => by
    rw [hS]; have := slotsF_in q hq; exact in_scr hwS (by omega)) ?_
  have hsv : Spill.Saved S σ.gpr slotsF (Spill.saveMem σ.mem (σ.gpr .x0) σ.gpr slotsF) := by
    rw [← hS]; exact Spill.saveMem_saved (by decide) _ _ _
  have hf₁ : Frame [⟨at' S 1280, 80⟩] σ.mem (Spill.saveMem σ.mem (σ.gpr .x0) σ.gpr slotsF) := by
    rw [← hS]; exact Spill.saveMem_frame slotsF_in (by decide) _ _ _
  generalize Spill.saveMem σ.mem (σ.gpr .x0) σ.gpr slotsF = m₁ at hsv hf₁
  refine MlKem.AArch64.wp_addImm (by decide) fun t₁ o₁ e₁ => MlKem.AArch64.wp_addImm (by decide) fun t₂ o₂ e₂ =>
    MlKem.AArch64.wp_addImm (by decide) fun t₃ o₃ e₃ => WP.block_nil ?_
  have h19 : t₃.gpr .x19 = S := by rw [o₃.get .x19, o₂.get .x19, e₁, BitVec.add_zero]; exact hS
  have hw₃ : (⟨S, 65536⟩ : Region) ∈ t₃.wr := by rw [o₃.wr, o₂.wr, o₁.wr]; exact hwS
  have hm₃ : t₃.mem = m₁ := by rw [o₃.mem, o₂.mem, o₁.mem]
  refine Fors.indices_ok hF.a1 hF.a (by have := hF.k8; omega) (by have := hF.k; omega) hF.ka h19 hw₃ fun t₄ ix => ?_
  rw [← List.append_nil (Impl.SlhDsa.AArch64.movV _ _)]
  refine movV_ok (by have := hF.k; omega) fun t₅ o₅ e₅ => WP.block_nil ?_
  have hfi : Frame [⟨at' S Layout.oFidx, 8 * p.k⟩] m₁ t₅.mem := by rw [o₅.mem, ← hm₃]; exact ix.frame
  have hd₁ : ∀ {o l : Nat}, (o + l ≤ 1280 ∨ 1360 ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S 1280, 80⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S h₁ h₂ (by omega)
  have hd₂ : ∀ {o l : Nat}, (o + l ≤ Layout.oFidx ∨ Layout.oFidx + 8 * p.k ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S Layout.oFidx, 8 * p.k⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S h₁ h₂ (by rw [oFidx_eq]; have := hF.k; omega)
  have hF₅ : Frame ([(⟨at' S 1280, 80⟩ : Region)] ++ [⟨at' S Layout.oFidx, 8 * p.k⟩]) σ.mem t₅.mem :=
    (hf₁.mono fun r hr => List.mem_append_left _ hr).trans (hfi.mono fun r hr => List.mem_append_right _ hr)
  have hix : ∀ i < p.k, Ix p t₃.mem S i = Ix p σ.mem S i := fun i hi => by
    have hia : i * p.a / 8 + 3 ≤ 64 := by
      have := Nat.mul_le_mul_right p.a (show i + 1 ≤ p.k by omega)
      have := hF.ka; rw [Nat.succ_mul] at *; omega
    have kb : ∀ x, x < 3 → m₁ (at' S (Layout.oDigest + i * p.a / 8 + x)) =
        σ.mem (at' S (Layout.oDigest + i * p.a / 8 + x)) := fun x hx =>
      byte_frame hf₁ (hd₁ (by rw [oDigest_eq]; omega) (by rw [oDigest_eq]; omega))
    simp only [Ix, Fors.ixv, hm₃]
    rw [show Layout.oDigest + i * p.a / 8 = Layout.oDigest + i * p.a / 8 + 0 from rfl, kb 0 (by decide),
      kb 1 (by decide), kb 2 (by decide)]
  have hkeep : ∀ {o l : Nat}, (1360 ≤ o ∧ o + l ≤ Layout.oFidx) ∨ (Layout.oFidx + 8 * p.k ≤ o ∧ o + l ≤ 65536) ∨
      o + l ≤ 1280 →
      ∀ r ∈ [(⟨at' S 1280, 80⟩ : Region)] ++ [⟨at' S Layout.oFidx, 8 * p.k⟩], Region.Disjoint ⟨at' S o, l⟩ r := by
    intro o l ho r hr
    rw [oFidx_eq] at ho
    rcases List.mem_append.mp hr with hr | hr
    · exact hd₁ (by omega) (by omega) r hr
    · exact hd₂ (by rw [oFidx_eq]; omega) (by omega) r hr
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r _ => ?_, ?_, ?_, fun i hi => ?_, ?_, c.R.sp_le, c.R.stk_scr⟩, ?_⟩
  · rw [o₅.get .x19, ix.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide), h19]
  · rw [o₅.get .x20, ix.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide), e₃, o₂.get .x2, o₁.get .x2, BitVec.add_zero]
  · rw [o₅.get .x21, ix.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide), o₃.get .x21, e₂, o₁.get .x1, BitVec.add_zero]; exact c.x1
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      rw [o₅.gpr _ (by decide), ix.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide),
        o₃.gpr _ (by decide), o₂.gpr _ (by decide), o₁.gpr _ (by decide)]
  · rw [o₅.sp, ix.sp, o₃.sp, o₂.sp, o₁.sp]
  · rw [o₅.rd, ix.rd, o₃.rd, o₂.rd, o₁.rd]
  · rw [o₅.wr, ix.wr, o₃.wr, o₂.wr, o₁.wr]
  · rw [o₅.vcs r ‹_›, ix.vr, o₃.vcs r ‹_›, o₂.vcs r ‹_›, o₁.vcs r ‹_›]
  · have hk35 := hF.k
    exact env_frame hn32 hE hF₅ fun ho₁ ho₂ => hkeep (.inr (.inl ⟨by rw [oFidx_eq]; simp only [tabOff] at ho₁; omega,
      by simp only [Layout.oN] at ho₂; omega⟩))
  · exact hsv.frame_in (lo := 1280) (n := 80) slotsF_in hfi fun r hr => hd₂ (by rw [oFidx_eq]; omega) (by omega) r hr
  · rw [o₅.mem, ix.idx i hi]; exact congrArg _ (hix i hi)
  · refine hF₅.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, List.mem_append_left _ (by simp [changes]),
        Offset.sub S (by simp [Layout.oVars]) (by simp [Layout.oVars, Layout.frameLen])⟩
    · exact ⟨⟨at' S Layout.oFidx, 320⟩, List.mem_append_left _ (by simp [changes]),
        Region.sub_prefix (by have := hF.k; omega)⟩
  · rw [e₅]

/-! ## Arithmetic -/

theorem lt_bit {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b) >>> 63 = BitVec.ofNat 64 (if a < b then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  split
  · rename_i h
    rw [BitVec.toNat_ofNat]
    have e : (2 ^ 64 - b + a) % 2 ^ 64 = 2 ^ 64 - (b - a) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [e]
    show _ = 1
    omega
  · rename_i h
    rw [BitVec.toNat_ofNat]
    have e : (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by
      rw [show 2 ^ 64 - b + a = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    show _ = 0
    omega

theorem neg_bit (q : Prop) [Decidable q] :
    (BitVec.ofNat 64 0 - BitVec.ofNat 64 (if q then 1 else 0)) = if q then BitVec.allOnes 64 else 0 := by
  by_cases h : q <;> simp [h] <;> decide

theorem imm16 {v : Nat} (h : v < 65536) : (BitVec.ofNat 16 v).setWidth 64 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## A lane's tree and its signature -/

/-- Lane `k`'s tree in the group from `t₀`. -/
abbrev tOf (t₀ k' : Nat) : Nat := t₀ + k'

/-- Tree `t`'s private key value's offset in the signature. -/
abbrev sigOff (p : Params) (t : Nat) : Nat := p.n * (t * (p.a + 1))

theorem tOf_lt {t₀ k' : Nat} (ht : t₀ + 4 ≤ p.k) (hk' : k' < 4) : tOf t₀ k' < p.k := by simp only [tOf]; omega

theorem treeSig_ok {t : Nat} (hF : FP p) {s : State} {sig : Addr}
    (h25 : s.gpr .x25 = BitVec.ofNat 64 t) (h21 : s.gpr .x21 = sig) {is : List Instr} {Q : State → Prop}
    (K : ∀ s', Only [.x13, .x12] s s' → s'.gpr .x12 = sig + BitVec.ofNat 64 (sigOff p t) →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.treeSig p ++ is)) s Q := by
  have hn := hF.n32
  have ha := hF.a
  have han : (p.a + 1) * p.n ≤ 15 * 32 := Nat.mul_le_mul (by omega) hn
  simp only [Impl.SlhDsa.AArch64.Verify.treeSig, List.append_assoc, List.cons_append, List.nil_append]
  refine movV_ok (by omega) fun s₁ o₁ e₁ => MlKem.AArch64.wp_mul fun s₂ o₂ e₂ =>
    MlKem.AArch64.wp_add fun s₃ o₃ e₃ => K s₃ ((o₁.trans (o₂.trans o₃)).mono (by decide)) ?_
  rw [e₃, o₂.get .x21, o₁.get .x21, h21, e₂, o₁.get .x25, h25, e₁, BitVec.ofNat_mul_ofNat, BitVec.add_comm, sigOff,
    Nat.mul_comm (p.a + 1) p.n, Nat.mul_left_comm]

/-! ## A loop over the lanes -/

/-- The registers of lane `K` in the group from `t₀`. -/
structure LaneRegs (S : Addr) (t₀ K : Nat) (u : State) : Prop where
  x24 : u.gpr .x24 = at' S (128 * K)
  x25 : u.gpr .x25 = BitVec.ofNat 64 (tOf t₀ K)

/-- What keeps an invariant of the lanes: a step that writes only the loop's registers. -/
abbrev Stable (P : Nat → State → Prop) : Prop :=
  ∀ K u u', Only [.x9, .x24, .x25] u u' → P K u → P K u'

/-- The loop's registers at the start. -/
abbrev lanesInit : List Instr := [Impl.SlhDsa.AArch64.Thash4.mov .x24 .x19, Impl.SlhDsa.AArch64.Thash4.mov .x25 .x22]

/-- The step to the next lane. -/
abbrev lanesNext : List Instr :=
  [.addImm .x .x24 .x24 Layout.strideA, .addImm .x .x25 .x25 1, .sub .x .x9 .x25 .x22, .subImm .x .x9 .x9 4]

theorem lanesInit_ok {S : Addr} {t₀ : Nat} {P : Nat → State → Prop} (hP : Stable P) {s : State}
    (h19 : s.gpr .x19 = S) (h22 : s.gpr .x22 = BitVec.ofNat 64 t₀) (h : P 0 s) :
    WP isa (.block lanesInit) s fun u => P 0 u ∧ LaneRegs S t₀ 0 u :=
  MlKem.AArch64.wp_addImm (by decide) fun s₁ o₁ e₁ => MlKem.AArch64.wp_addImm (by decide) fun s₂ o₂ e₂ =>
    WP.block_nil ⟨hP _ _ _ ((o₁.trans o₂).mono (by decide)) h, by rw [o₂.get .x24, e₁, h19],
      by rw [e₂, o₁.get .x22, h22, BitVec.add_zero]; rfl⟩

/-- The lanes' loop at measure `m`: lane `4 - m`. -/
def LI (S : Addr) (t₀ : Nat) (P : Nat → State → Prop) (m : Nat) (u : State) : Prop :=
  1 ≤ m ∧ m ≤ 4 ∧ P (4 - m) u ∧ LaneRegs S t₀ (4 - m) u ∧ u.gpr .x22 = BitVec.ofNat 64 t₀

/-- A pass of the lanes' loop. -/
theorem lanes_step {S : Addr} {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) {c : Prog isa} {P : Nat → State → Prop} (hP : Stable P)
    (hc : ∀ K < 4, ∀ u, P K u → LaneRegs S t₀ K u → WP isa c u fun u' =>
      P (K + 1) u' ∧ LaneRegs S t₀ K u' ∧ u'.gpr .x22 = u.gpr .x22) (m : Nat) (u : State) (hu : LI S t₀ P m u) :
    WP isa (.seq c (.block lanesNext)) u fun u' => isa.eval (.nonzero .x .x9) u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → P 4 u') ∧ (decide (m ≠ 1) = true → m - 1 < m ∧ LI S t₀ P (m - 1) u') := by
  obtain ⟨h1, h4, hp, hl, h22⟩ := hu
  refine WP.seq (WP.mono (hc _ (by omega) u hp hl) fun v ⟨hv, hr, h22'⟩ => ?_)
  refine MlKem.AArch64.wp_addImm (by decide) fun s₁ o₁ e₁ => MlKem.AArch64.wp_addImm (by decide) fun s₂ o₂ e₂ =>
    MlKem.AArch64.wp_sub fun s₃ o₃ e₃ => MlKem.AArch64.wp_subImm (by decide) fun s₄ o₄ e₄ => WP.block_nil ?_
  have O : Only [.x9, .x24, .x25] v s₄ := (((o₁.trans o₂).trans o₃).trans o₄).mono (by decide)
  have hP' := hP _ _ _ O hv
  have hx25 : s₂.gpr .x25 = BitVec.ofNat 64 (t₀ + (4 - m + 1)) := by
    rw [e₂, o₁.get .x25, hr.x25, BitVec.ofNat_add_ofNat]; rfl
  have h9 : s₄.gpr .x9 = BitVec.ofNat 64 (t₀ + (4 - m + 1)) - BitVec.ofNat 64 t₀ - BitVec.ofNat 64 4 := by
    rw [e₄, e₃, hx25, o₂.get .x22, o₁.get .x22, h22', h22]
  have hev : isa.eval (.nonzero .x .x9) s₄ = some (decide (m ≠ 1)) := by
    rw [MlKem.AArch64.eval_nonzero, h9]
    refine congrArg some ?_
    rw [MlKem.AArch64.ne_zero_iff]
    refine decide_eq_decide.mpr ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨hev, fun hd => ?_, fun hd => ?_⟩
  · have : m = 1 := by simpa using hd
    subst this; exact hP'
  · have : m ≠ 1 := by simpa using hd
    have e : 4 - m + 1 = 4 - (m - 1) := by omega
    refine ⟨by omega, by omega, by omega, e ▸ hP', ⟨?_, ?_⟩, by rw [O.get .x22, h22', h22]⟩
    · rw [o₄.get .x24, o₃.get .x24, o₂.get .x24, e₁, hr.x24, TreeBase.at_add]
      congr 1; simp only [Layout.strideA]; omega
    · rw [o₄.get .x25, o₃.get .x25, hx25, e]

/-- Code run for each of the four lanes. -/
theorem overLanes_ok {S : Addr} {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) {c : Prog isa} {P : Nat → State → Prop} (hP : Stable P)
    (hc : ∀ K < 4, ∀ u, P K u → LaneRegs S t₀ K u → WP isa c u fun u' =>
      P (K + 1) u' ∧ LaneRegs S t₀ K u' ∧ u'.gpr .x22 = u.gpr .x22) {s : State}
    (h19 : s.gpr .x19 = S) (h22 : s.gpr .x22 = BitVec.ofNat 64 t₀) (h : P 0 s) :
    WP isa (Impl.SlhDsa.AArch64.Verify.overLanes c) s (P 4) :=
  WP.seq (WP.mono (lanesInit_ok (P := fun K u => P K u ∧ u.gpr .x22 = BitVec.ofNat 64 t₀)
      (fun K u u' o h => ⟨hP K u u' o h.1, by rw [o.get .x22, h.2]⟩) h19 h22 ⟨h, h22⟩) fun _ ⟨hu, hr⟩ =>
    TreeBase.wpLoop _ _ (lanes_step ht₀ hP hc) 4 ⟨by decide, by decide, hu.1, hr, hu.2⟩)

end VG.Proof.SlhDsa.AArch64.ForsPk
