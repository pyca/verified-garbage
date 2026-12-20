module

public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsMain
public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsTaint
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7: `levels`, verified

As on AArch64 (`Proof/SlhDsa/AArch64/LevelsCT.lean`): two runs of `levels`
from states of its precondition that agree on its public data (`scratch`,
`count`, `z₀`, `auth` and `sp`; not frame 3's parameters, `idx` among them)
leak the same trace (`levels_ct`). Each run's state satisfies, at every
point of the code, the invariants its correctness proof uses, at the same
height `r` and group `j`, so two runs agree on the registers that address
memory and count the loops; the code between the calls of `thash4` is
constant time by the taint analysis from those registers (`LevelsTaint`);
the calls of `thash4` by its contract (`RelCT.call`); and the loops'
conditions, the Z flag, agree since each run's counters are the same. Then
`Verified` (`levels_verified`), a call of it (`levelscall_ok`, by
`WP.callCalls`), and what the cleanup of its callers needs: it has no frames
(`levels_noFrames`) and calls nothing indirectly (`levels_codeOk`), given the
same of `thash4`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Levels

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm
open VG.Arm.Scrub (CodeOk)

/-- A block the taint analysis proves constant time from the registers `rs`. -/
theorem taintC {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r) (h : Ck rs c) : RelCT isa P c fun _ _ => True := by
  obtain ⟨_, h⟩ := h
  exact taintR rs hr h

/-- A relation proved for each pair of related states. -/
theorem relct_pt {P Q : State → State → Prop} {c : Prog isa}
    (h : ∀ a b, P a b → RelCT isa (fun x y => x = a ∧ y = b) c Q) : RelCT isa P c Q :=
  fun s₁ s₂ _ _ _ _ hp e₁ e₂ => h s₁ s₂ hp _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂

theorem eval_ne (s : State) : isa.eval .ne s = some (!s.z) := rfl

section
variable {p : Params} {σ₁ σ₂ : State} {S AU : BitVec 32} {c h z₀ : Nat} {pk₁ a₁ pk₂ a₂ : List Byte}

/-! ## The call of `thash4` in two runs -/

/-- A call of `thash4` on the lanes `A`, in two runs each with `Base`. -/
theorem lcall_rel (hE₁ : Entry p σ₁ S AU c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String)
    {P : State → State → Prop} (hP : ∀ a b, P a b → Base hE₁ a ∧ Base hE₂ b) :
    RelCT isa P (thashCall name T.code Layout.oA Layout.strideA (3 * p.n + 32)) fun _ _ => True := by
  refine RelCT.seq (RelCT.mono (RelCT.wp (F₁ := LArgs hE₁) (F₂ := LArgs hE₂)
      (taintC [.r4] (fun a b hab r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [(hP a b hab).1.r4, (hP a b hab).2.r4]) (ck_args hz.nv))
      fun a b hab => ⟨WP.mono (largs_ok hE₁ (hP a b hab).1) fun _ h => h.1,
        WP.mono (largs_ok hE₂ (hP a b hab).2) fun _ h => h.1⟩) (fun _ _ h => h) fun _ _ h => h.2) ?_
  refine RelCT.call T.verified.1 T.verified.2.1 [] (t4wr S) fun a b ⟨u₁, u₂⟩ => ?_
  have c₁ := t4cov hE₁ u₁.base.wr
  have c₂ := t4cov hE₂ u₂.base.wr
  refine ⟨t4pre hE₁ hz u₁, t4pre hE₂ hz u₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, c₁.1, c₁.2, c₂.1, c₂.2⟩
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.r0, u₂.r0]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.r1, u₂.r1]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.r2, u₂.r2]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.r3, u₂.r3]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.base.r4, u₂.base.r4]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [u₁.base.sp, u₂.base.sp, hsp]

/-! ## The groups in two runs -/

/-- `Base`, and the group's and the height's counters. -/
def GB (hE : Entry p σ₁ S AU c h z₀ pk₁ a₁) (j P : Nat) (t : State) : Prop :=
  Base hE t ∧ t.gpr .r9 = BitVec.ofNat 32 j ∧ t.gpr .r8 = BitVec.ofNat 32 P

theorem gb_eq {hE₁ : Entry p σ₁ S AU c h z₀ pk₁ a₁} {hE₂ : Entry p σ₂ S AU c h z₀ pk₂ a₂}
    {j P : Nat} {a b : State} (ha : GB hE₁ j P a) (hb : GB hE₂ j P b) :
    ∀ r ∈ [Reg.r4, .r5, .r8, .r9], a.gpr r = b.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [ha.1.r4, hb.1.r4]
  · rw [ha.1.r5, hb.1.r5]
  · rw [ha.2.2, hb.2.2]
  · rw [ha.2.1, hb.2.1]

/-- The lanes of a group, from `LvI`, to `GB`. -/
theorem lanes_gb (hE : Entry p σ₁ S AU c h z₀ pk₁ a₁) (hz : NFam p) {z P : Nat} {L : List (List Byte)}
    {t₀ : State} (hs : LvStart hE t₀ L z P) {g : Nat} (hjP : 4 * g < P) {u : State}
    (hI : LvI hE t₀ L z P (4 * g) u) :
    WP isa (Tree.levelLanes ⟨p.n, p.len⟩) u (GB hE (4 * g) P) := by
  have hc13 := hE.c_le hz
  have hbase : baseA σ₁ S < 2 ^ 24 := hE.v1
  have hB : baseA σ₁ S / 2 ^ (z + 1) ≤ baseA σ₁ S := Nat.div_le_self _ _
  have hPc := hs.Pc
  have hroom : Layout.oN + 2 * (4 * g) * p.n + 8 * p.n ≤ 65536 := by
    have := node_fit hE (i := 2 * (4 * g) + 7) (by omega_using [hjP, hPc])
    rw [show (2 * (4 * g) + 7) * p.n = 2 * (4 * g) * p.n + 7 * p.n by rw [Nat.add_mul]] at this; omega_using [this]
  refine WP.mono (lanes_ok hE hz (B := baseA σ₁ S / 2 ^ (z + 1)) hI.base (by rw [hI.keep _ (by decide), hs.r7]) hs.z14
    hI.v5 hI.r9 (by omega_using [hB, hbase, hjP, hc13, hPc]) hroom)
    fun t ⟨hb, hg, _, _⟩ => ⟨hb, by rw [hg _ (by decide), hI.r9], by rw [hg _ (by decide), hI.keep _ (by decide), hs.r8]⟩

theorem group_rel (hE₁ : Entry p σ₁ S AU c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String) {z P : Nat}
    {L₁ L₂ : List (List Byte)} {t₁ t₂ : State} (hs₁ : LvStart hE₁ t₁ L₁ z P) (hs₂ : LvStart hE₂ t₂ L₂ z P) {g : Nat}
    (hjP : 4 * g < P) :
    RelCT isa (fun a b => LvI hE₁ t₁ L₁ z P (4 * g) a ∧ LvI hE₂ t₂ L₂ z P (4 * g) b)
      (Tree.levelBody ⟨p.n, p.len⟩ name T.code) fun _ _ => True :=
  relSeq (B₁ := GB hE₁ (4 * g) P) (B₂ := GB hE₂ (4 * g) P)
    (taintC _ (fun a b ⟨ha, hb⟩ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [ha.base.r4, hb.base.r4]
      · rw [ha.base.r5, hb.base.r5]
      · rw [ha.keep _ (by decide), hb.keep _ (by decide), hs₁.r7, hs₂.r7]
      · rw [ha.r9, hb.r9]) (ck_lanes hz.nv p.len))
    (fun _ h => lanes_gb hE₁ hz hs₁ hjP h) (fun _ h => lanes_gb hE₂ hz hs₂ hjP h)
  (relSeq (B₁ := GB hE₁ (4 * g) P) (B₂ := GB hE₂ (4 * g) P) (lcall_rel hE₁ hE₂ hsp hz T name fun a b h => ⟨h.1.1, h.2.1⟩)
    (fun _ h => lcall_ok hE₁ hz T name h.1 fun t' hb hg _ _ => ⟨hb, by rw [hg _ (by decide) (by decide), h.2.1],
      by rw [hg _ (by decide) (by decide), h.2.2]⟩)
    (fun _ h => lcall_ok hE₂ hz T name h.1 fun t' hb hg _ _ => ⟨hb, by rw [hg _ (by decide) (by decide), h.2.1],
      by rw [hg _ (by decide) (by decide), h.2.2]⟩)
    (taintC _ (fun a b ⟨ha, hb⟩ => gb_eq ha hb) (ck_out hz.nv p.len)))

/-- The groups of a height, in two runs. -/
theorem level_rel (hE₁ : Entry p σ₁ S AU c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String) {z P : Nat}
    {L₁ L₂ : List (List Byte)} {t₁ t₂ : State} (hs₁ : LvStart hE₁ t₁ L₁ z P) (hs₂ : LvStart hE₂ t₂ L₂ z P) :
    RelCT isa (fun a b => a = t₁ ∧ b = t₂) (.loop (Tree.levelBody ⟨p.n, p.len⟩ name T.code) .ne)
      fun _ _ => True := by
  let G := (P + 3) / 4
  refine RelCT.mono (RelCT.loop (fun n a b => ∃ g, n = G - g ∧ g < G ∧ LvI hE₁ t₁ L₁ z P (4 * g) a ∧
      LvI hE₂ t₂ L₂ z P (4 * g) b) (fun n => ?_) G)
    (fun a b ⟨e₁, e₂⟩ => ⟨0, by omega_using [], by have := hs₁.P1; omega_using [this], by rw [e₁]; exact hs₁.lvi0,
      by rw [e₂]; exact hs₂.lvi0⟩) fun _ _ h => h
  refine RelCT.exists_ fun g => ?_
  by_cases hg : g < G
  swap
  · exact RelCT.of_false fun _ _ h => hg h.2.1
  by_cases hn : n = G - g
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  subst hn
  have hjP : 4 * g < P := by omega_using [hg]
  let X := fun (u : State) => u.z = decide (P ≤ 4 * g + 4)
  refine RelCT.mono (RelCT.wp (F₁ := fun u => LvI hE₁ t₁ L₁ z P (4 * (g + 1)) u ∧ X u)
      (F₂ := fun u => LvI hE₂ t₂ L₂ z P (4 * (g + 1)) u ∧ X u)
      (group_rel hE₁ hE₂ hsp hz T name hs₁ hs₂ hjP)
      fun a b ⟨ha, hb⟩ => ⟨levelStep_ok hE₁ hz T name hs₁ hjP ha, levelStep_ok hE₂ hz T name hs₂ hjP hb⟩)
    (fun a b ⟨_, _, ha, hb⟩ => ⟨ha, hb⟩) fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ?_
  refine ⟨by rw [eval_ne, eval_ne, za, zb], fun _ => trivial, fun ht => ?_⟩
  by_cases hc' : 4 * g + 4 < P
  · exact ⟨G - (g + 1), by omega_using [hg, hc'], g + 1, rfl, by omega_using [hc'], ha, hb⟩
  · rw [eval_ne, za, decide_eq_true (by omega_using [hc'])] at ht; cases ht

/-! ## The heights in two runs -/

theorem height_rel (hE₁ : Entry p σ₁ S AU c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String) {r : Nat} (hr : r < h) :
    RelCT isa (fun a b => HI hE₁ r a ∧ HI hE₂ r b) (Tree.heightBody ⟨p.n, p.len⟩ name T.code) fun _ _ => True := by
  unfold Tree.heightBody
  refine RelCT.assoc (relSeq (B₁ := fun t => ∃ u, HI hE₁ r u ∧ ScanQ0 hE₁ r u t)
    (B₂ := fun t => ∃ u, HI hE₂ r u ∧ ScanQ0 hE₂ r u t)
    (taintC _ (fun a b ⟨ha, hb⟩ g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · rw [ha.base.r5, hb.base.r5]
      · rw [ha.r6, hb.r6]
      · rw [ha.r8, hb.r8]) (ck_scan hz.nv p.len))
    (fun a ha => WP.mono (scan_part hE₁ hz hr ha) fun t ht => ⟨a, ha, ht⟩)
    (fun b hb => WP.mono (scan_part hE₂ hz hr hb) fun t ht => ⟨b, hb, ht⟩) ?_)
  refine relSeq (B₁ := fun t => LvStart hE₁ t (up p σ₁ S c z₀ pk₁ a₁ r) (z₀ + r) (2 ^ (h - (r + 1))))
    (B₂ := fun t => LvStart hE₂ t (up p σ₂ S c z₀ pk₂ a₂ r) (z₀ + r) (2 ^ (h - (r + 1))))
    (taintC [] (fun _ _ _ _ h => absurd h List.not_mem_nil) ck_halve)
    (fun _ ⟨u, hu, hq⟩ => WP.mono (halve_ok hE₁ hz hr hu hq) fun _ h => h.1)
    (fun _ ⟨u, hu, hq⟩ => WP.mono (halve_ok hE₂ hz hr hu hq) fun _ h => h.1) ?_
  refine relSeq (B₁ := Base hE₁) (B₂ := Base hE₂)
    (relct_pt fun a b ⟨ha, hb⟩ => level_rel hE₁ hE₂ hsp hz T name ha hb)
    (fun _ h => WP.mono (level_ok hE₁ hz T name h) fun _ ⟨_, _, hl⟩ => hl.base)
    (fun _ h => WP.mono (level_ok hE₂ hz T name h) fun _ ⟨_, _, hl⟩ => hl.base)
    (taintC _ (fun a b ⟨ha, hb⟩ g hg => by
      simp only [List.mem_singleton] at hg; subst hg; rw [ha.r4, hb.r4]) (ck_next hz.nv p.len))

theorem heights_rel (hE₁ : Entry p σ₁ S AU c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String) :
    RelCT isa (fun a b => HI hE₁ 0 a ∧ HI hE₂ 0 b) (.loop (Tree.heightBody ⟨p.n, p.len⟩ name T.code) .ne)
      (fun a b => HI hE₁ h a ∧ HI hE₂ h b) := by
  have h1 := hE₁.h_pos
  refine RelCT.mono (RelCT.loop (fun n a b => ∃ r, n = h - r ∧ r < h ∧ HI hE₁ r a ∧ HI hE₂ r b) (fun n => ?_) h)
    (fun a b ⟨ha, hb⟩ => ⟨0, by omega_using [], by omega_using [h1], ha, hb⟩) fun _ _ h => h
  refine RelCT.exists_ fun r => ?_
  by_cases hr : r < h
  swap
  · exact RelCT.of_false fun _ _ h => hr h.2.1
  by_cases hn : n = h - r
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  subst hn
  let X := fun (u : State) => u.z = decide (2 ^ (h - (r + 1)) = 1)
  refine RelCT.mono (RelCT.wp (F₁ := fun u => HI hE₁ (r + 1) u ∧ X u) (F₂ := fun u => HI hE₂ (r + 1) u ∧ X u)
      (height_rel hE₁ hE₂ hsp hz T name hr)
      fun a b ⟨ha, hb⟩ => ⟨height_ok hE₁ hz T name hr ha, height_ok hE₂ hz T name hr hb⟩)
    (fun a b ⟨_, _, ha, hb⟩ => ⟨ha, hb⟩) fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ?_
  refine ⟨by rw [eval_ne, eval_ne, za, zb], fun hf => ?_, fun ht => ?_⟩
  · by_cases e : r + 1 = h
    · rw [e] at ha hb; exact ⟨ha, hb⟩
    · rw [eval_ne, za, decide_eq_false (fun h' => e (by have := pow_eq_one.mp h'; omega_using [this, hr]))] at hf
      cases hf
  · by_cases e : r + 1 = h
    · rw [eval_ne, za, decide_eq_true (pow_eq_one.mpr (by omega_using [e]))] at ht; cases ht
    · exact ⟨h - (r + 1), by omega_using [hr, e], r + 1, rfl, by omega_using [hr, e], ha, hb⟩

theorem levels_rel (hE₁ : Entry p σ₁ S AU c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (Tree.levels ⟨p.n, p.len⟩ name T.code) fun _ _ => True := by
  unfold Tree.levels
  refine RelCT.assoc (relSeq (B₁ := SH hE₁ z₀) (B₂ := SH hE₂ z₀)
    (taintC _ (fun a b ⟨e₁, e₂⟩ r hr => by
      rw [e₁, e₂]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hE₁.r0, hE₂.r0]
      · rw [hE₁.r1, hE₂.r1]
      · rw [hE₁.r2, hE₂.r2]
      · rw [hE₁.r3, hE₂.r3]) ck_pa)
    (fun _ e => by rw [e]; exact WP.seq (WP.mono (pro_ok hE₁) fun _ h => align_ok hE₁ h))
    (fun _ e => by rw [e]; exact WP.seq (WP.mono (pro_ok hE₂) fun _ h => align_ok hE₂ h)) ?_)
  exact RelCT.seq (RelCT.mono (heights_rel hE₁ hE₂ hsp hz T name) (fun a b ⟨ha, hb⟩ => ⟨hi0 hE₁ hz ha, hi0 hE₂ hz hb⟩)
    fun _ _ h => h)
    (taintC _ (fun a b ⟨ha, hb⟩ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha.base.r4, hb.base.r4]) ck_restore)

end

/-- `levels` is constant time. -/
theorem levels_ct {p : Params} (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String) :
    ConstantTime isa (levelsContract p).pre (levelsContract p).pub (Tree.levels ⟨p.n, p.len⟩ name T.code) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  obtain ⟨_, _, hE₁⟩ := entry_of h₁
  obtain ⟨_, _, hE₂⟩ := entry_of h₂
  obtain ⟨p0, p1, p2, p3, psp⟩ := hp
  simp only [heightsOf] at hE₁ hE₂
  rw [← p0, ← p1, ← p2, ← p3] at hE₂
  exact (levels_rel hE₁ hE₂ psp hz T name _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## A state satisfying the precondition -/

/-- The witness: zeros everywhere; `scratch` at `0x100000`, the path at
`0x10000`, two nodes, one height from 0, every parameter 0. -/
def lsat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x100000 | .r1 => 2 | .r3 => 0x10000 | _ => 0
  sp := 0x200000
  n := false
  z := false
  c := false
  v := false
  mem := satMem 0x100000 p.n
  rd := []
  wr := [⟨State.addr 0x100000, scratchLen⟩, ⟨State.addr 0x10000, 1 * p.n⟩]

theorem bytesAt_zero (a : Addr) (l : Nat) : bytesAt (fun _ => 0) a l = List.replicate l 0 := by
  refine List.eq_replicate_iff.mpr ⟨by simp [bytesAt], fun b hb => ?_⟩
  simp only [bytesAt, List.mem_map, List.mem_range] at hb
  obtain ⟨i, _, rfl⟩ := hb
  rfl

theorem lsat_pre {p : Params} (hz : NFam p) : (levelsContract p).pre (lsat p) := by
  have hn := hz.n32
  have hS : (State.addr (0x100000 : BitVec 32)).toNat = 0x100000 := rfl
  have hG : (State.addr (0x10000 : BitVec 32)).toNat = 0x10000 := rfl
  have hh : heightsOf (lsat p) = 1 := by
    show ((2 : BitVec 32).toNat).log2 = 1
    rw [show (2 : BitVec 32).toNat = 2 ^ 1 from rfl, Nat.log2_two_pow]
  have hv : ∀ i < 5, varAt (lsat p).mem 0x100000 3 i = 0 := fun i hi =>
    satMem_readW (.inr (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars, Layout.frameLen, Layout.oMid]; omega))
      (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars, Layout.frameLen]; omega)
  refine ⟨?_, ⟨List.replicate p.n 0, List.replicate 16 0,
      fun k hk => satLane ⟨by simp only [Layout.laneA, Layout.oA, Layout.strideA, Layout.oMid]; omega,
        by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega⟩,
      fun k hk => satLane ⟨by simp only [Layout.laneB, Layout.oB, Layout.strideB, Layout.oMid]; omega,
        by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega⟩,
      fun k hk => satLane ⟨by simp only [Layout.laneA, Layout.oA, Layout.strideA, Layout.oMid]; omega,
        by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega⟩,
      fun k hk => satLane ⟨by simp only [Layout.laneB, Layout.oB, Layout.strideB, Layout.oMid]; omega,
        by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega⟩, satMem_mid p 0x100000⟩,
    by rw [hh], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh]
    exact ⟨rfl, rfl, by show (0x100000 : BitVec 32).toNat + scratchLen ≤ _; decide,
      by show (State.addr (0x10000 : BitVec 32)).toNat + 1 * p.n ≤ _; rw [hG]; omega_using [hn],
      Offset.disjoint_of_le (by show (State.addr (0x10000 : BitVec 32)).toNat + 1 * p.n ≤
          (State.addr (0x100000 : BitVec 32)).toNat; rw [hG, hS]; omega_using [hn])
        (by show (State.addr (0x100000 : BitVec 32)).toNat + Layout.oSigTmp ≤ _; rw [hS]; decide),
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  · rw [hh]; show (0 : BitVec 32).toNat + 1 ≤ 14; decide
  · rw [hh]; rfl
  · show ((2 : BitVec 32).toNat + 8) * p.n ≤ 32 * Layout.nodeSlots; rw [nodeSlots_eq]
    show (2 + 8) * p.n ≤ 32 * 520; omega_using [hn]
  · show (varAt (lsat p).mem 0x100000 3 0).toNat < 2 ^ 24; rw [hv _ (by decide)]; decide
  · show (varAt (lsat p).mem 0x100000 3 1).toNat < 2 ^ 24; rw [hv _ (by decide)]; decide
  · show (varAt (lsat p).mem 0x100000 3 4).toNat < 2 ^ 31; rw [hv _ (by decide)]; decide

/-! ## `Verified` -/

/-- `levels` meets `levelsContract`, for `n` 16, 24 or 32 and every
implementation of `thash4` of the parameter set's family. -/
theorem levels_verified {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (T : Thash4Impl p.family p.n)
    (hF : FamOk p) (name : String) :
    Verified Arm.target (Tree.levels ⟨p.n, p.len⟩ name T.code) (levelsContract p) :=
  ⟨levels_correct ⟨hn, hF⟩ T name, levels_ct ⟨hn, hF⟩ T name, ⟨lsat p, lsat_pre ⟨hn, hF⟩⟩⟩

/-! ## Frames, indirect calls, and calls of `levels` -/

/-- `levels` has no frames, as `thash4`. -/
theorem levels_noFrames (L : Layout) (name : String) {t4 : Prog isa} (h : t4.noFrames = true) :
    (Tree.levels L name t4).noFrames = true := by
  simp [Tree.levels, Tree.align, Tree.heightBody, Tree.levelBody, Tree.levelLanes, Tree.levelOut, thashCall,
    Code.noFrames, h]

/-- What the cleanup of its callers needs of `levels`: no frame and no
indirect call, given the same of `thash4`. -/
theorem levels_codeOk (L : Layout) (name : String) {t4 : Prog isa} (h : CodeOk t4 0) :
    CodeOk (Tree.levels L name t4) 0 := by
  have body : CodeOk (Tree.levelBody L name t4) 0 :=
    CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _)))
      (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.call h))
        (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop (CodeOk.block _)) (CodeOk.block _))))
  have height : CodeOk (Tree.heightBody L name t4) 0 :=
    CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop (CodeOk.block _))
      (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop body) (CodeOk.block _))))
  have align : CodeOk Tree.align 0 :=
    CodeOk.seq (CodeOk.block _) (CodeOk.ite (CodeOk.block _) (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))))
  exact CodeOk.seq (CodeOk.block _) (CodeOk.seq align (CodeOk.seq (CodeOk.loop height) (CodeOk.block _)))

/-- A call of `levels`, given its precondition at the call's entry (narrowed
to the regions `rd` and `wr`): it calls `thash4`, and has no frames
(`WP.callCalls`). -/
theorem levelscall_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (T : Thash4Impl p.family p.n)
    (hF : FamOk p) (name wn : String) {s : State} {rd wr : List Region}
    (hpre : (levelsContract p).pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame wr s.mem s'.mem →
      (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r) →
      (levelsContract p).post (s.callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s') :
    WP isa (.call wn (Tree.levels ⟨p.n, p.len⟩ name T.code)) s Q :=
  WP.callCalls (levels_correct ⟨hn, hF⟩ T name) hpre hc hw (fun s' h₁ h₂ h₃ h₄ h₅ _ h₇ => hQ s' h₁ h₂ h₃ h₄ h₅ h₇)
    (levels_noFrames _ name T.noFrames)

end VG.Proof.SlhDsa.Arm.Levels
