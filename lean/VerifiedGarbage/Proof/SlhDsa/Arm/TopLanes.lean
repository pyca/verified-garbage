module

-- separate module: the blocks key generation, signing and verification share

public import VerifiedGarbage.Proof.SlhDsa.Arm.Contracts
public import VerifiedGarbage.Proof.SlhDsa.Arm.Blocks
public import VerifiedGarbage.Impl.SlhDsa.Arm.Shake
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop

/-!
# SLH-DSA on ARMv7: the blocks the functions the Rust code calls share

Key generation, signing and verification (`Impl/SlhDsa/Arm/Shake.lean`,
`Verify.lean`) keep `scratch` (`S`) in `r4` (`Scr`), save their caller's
registers at `oTop` and restore them from there (`saveTop_ok`,
`restoreTop_ok`, `TopSaved`), copy key pieces to `oKeys` (`keysIn_ok`), and
set up the lanes for the functions they call: `PK.seed` to every lane
(`seedLanes_ok`) and every lane's layer and tree address (`treeLanes_ok`),
which together are `Env` (`env_of`). What they keep across those calls
(`oTop`, the keys, the digest, the sponge's state) is outside what the
internal functions change (`top_disj`, `stream_disj`). As AArch64's
(`Proof/SlhDsa/AArch64/TopLanes.lean`), for any parameter set with
`n ∈ {16, 24, 32}` (`NOk`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Top

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa (Params)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm
open VG.Proof.SlhDsa.Arm (at' scratchLen changes laneTails Env)
open VG.Proof.SlhDsa.Arm.Blocks

/-! ## Generalities -/

/-- The security parameters the code is built for. -/
abbrev NOk (n : Nat) : Prop := n = 16 ∨ n = 24 ∨ n = 32

theorem NOk.le {n : Nat} (h : NOk n) : n ≤ 32 := by omega_using [h]
theorem NOk.mod {n : Nat} (h : NOk n) : n % 8 = 0 := by omega_using [h]
theorem NOk.four {n : Nat} (h : NOk n) : 4 * (n / 4) = n := by omega_using [h]

/-- Blocks in sequence. -/
theorem wp_app {a b : List Instr} {s : State} {P Q : State → Prop} (h : WP isa (.block a) s P)
    (k : ∀ s', P s' → WP isa (.block b) s' Q) : WP isa (.block (a ++ b)) s Q :=
  WP.block_append_iff.mpr (WP.mono h k)

/-- `scratch` at `S`: in `r4`, writable, without wrapping. -/
structure Scr (s : State) (S : BitVec 32) : Prop where
  r4 : s.gpr .r4 = S
  wr : (⟨State.addr S, scratchLen⟩ : Region) ∈ s.wr
  fit : S.toNat + scratchLen ≤ 2 ^ 32

theorem Scr.of {s s' : State} {S : BitVec 32} (h : Scr s S) (h4 : s'.gpr .r4 = s.gpr .r4) (hw : s'.wr = s.wr) :
    Scr s' S := ⟨h4.trans h.r4, hw ▸ h.wr, h.fit⟩

theorem Scr.keep {s s' : State} {S : BitVec 32} (h : Scr s S) (h4 : s'.gpr .r4 = s.gpr .r4) (hk : Keep s s') :
    Scr s' S := h.of h4 hk.wr

theorem scratchLen_eq : scratchLen = 65536 := rfl

/-- A range of `scratch`. -/
theorem Scr.wrIn {s : State} {S : BitVec 32} (h : Scr s S) {o n : Nat} (ho : o + n ≤ 65536) :
    InRegions s.wr (at' S o) n :=
  ⟨_, h.wr, Offset.contains_base _ (by rw [scratchLen_eq]; exact ho) (by omega_using [ho])⟩

theorem Scr.rdIn {s : State} {S : BitVec 32} (h : Scr s S) {o n : Nat} (ho : o + n ≤ 65536) :
    InRegions (s.rd ++ s.wr) (at' S o) n := inRegions_wr (h.wrIn ho)

theorem Scr.sub (S : BitVec 32) {o n : Nat} (ho : o + n ≤ 65536) :
    Region.Sub ⟨at' S o, n⟩ ⟨State.addr S, scratchLen⟩ := Offset.sub_base _ (by rw [scratchLen_eq]; exact ho)

/-- `S + o`, for an `o` within `scratch`. -/
theorem toNat_lea {S : BitVec 32} {o : Nat} (h : S.toNat + o < 2 ^ 32) :
    (S + BitVec.ofNat 32 o).toNat = S.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 32 by omega_using [h]),
    Nat.mod_eq_of_lt h]

/-- An offset `d` from `S + o`. -/
theorem at'_lea {S : BitVec 32} {o : Nat} (h : S.toNat + o < 2 ^ 32) (d : Nat) :
    at' (S + BitVec.ofNat 32 o) d = at' S (o + d) := by
  rw [at', addr_at' h, at'_add]

/-- The bytes a copy wrote. -/
theorem copy_bytesAt {s s' : State} {dst src : Addr} {len : Nat} (c : CopyPost s s' dst src len) :
    bytesAt s'.mem dst len = bytesAt s.mem src len :=
  bytesAt_ext fun i hi => c.bytes i hi

theorem bytesAt_add (m : Mem) (a : Addr) (k l : Nat) :
    bytesAt m a (k + l) = bytesAt m a k ++ bytesAt m (a + BitVec.ofNat 64 k) l := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, ofNat_add']

theorem bytesAt_at'_add (m : Mem) (B : BitVec 32) (o k l : Nat) :
    bytesAt m (at' B o) (k + l) = bytesAt m (at' B o) k ++ bytesAt m (at' B (o + k)) l := by
  rw [bytesAt_add, at'_add]

theorem frame_one {rs : List Region} {m m' : Mem} {r : Region} (hf : Frame [r] m m') (hr : r ∈ rs) :
    Frame rs m m' :=
  hf.mono fun r' h => by simp only [List.mem_singleton] at h; subst h; exact hr

theorem frame_in {rs : List Region} {m m' : Mem} {r R : Region} (hf : Frame [r] m m') (hR : R ∈ rs)
    (hs : Region.Sub r R) : Frame rs m m' :=
  hf.sub fun r' h => by simp only [List.mem_singleton] at h; subst h; exact ⟨R, hR, hs⟩

/-- Regions apart from the one a frame names. -/
theorem disj_one {R r : Region} (h : Region.Disjoint R r) : ∀ r' ∈ [r], Region.Disjoint R r' := fun r' hr => by
  simp only [List.mem_singleton] at hr; subst hr; exact h

/-! ## The layout -/

theorem laneA_eq (k : Nat) : Layout.laneA k = 2752 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3264 + 2208 * k := rfl
theorem oTop_eq : Layout.oTop = 1280 := rfl
theorem oKeys_eq : Layout.oKeys = 1344 := rfl
theorem oPkSeed_eq : Layout.oPkSeed = 1408 := rfl
theorem oPkRoot_eq : Layout.oPkRoot = 1440 := rfl
theorem oDigest_eq : Layout.oDigest = 1472 := rfl
theorem oDigits_eq : Layout.oDigits = 1536 := rfl
theorem oMsg_eq : Layout.oMsg = 1664 := rfl
theorem oStream_eq : Layout.oStream = 1888 := rfl
theorem oA_eq : Layout.oA = 2752 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 29760 := rfl

/-- What the functions the Rust code calls keep across their calls (from
`oTop` to the digits: `oTop`, `M′`'s header, the keys and the digest; and
the sponge's state and working space, from `oStream` to the lanes) is
outside what the internal functions change. -/
theorem top_disj {p : Params} (hn : p.n ≤ 32) (S : BitVec 32) {o l : Nat}
    (h : (Layout.oTop ≤ o ∧ o + l ≤ Layout.oDigits) ∨ (Layout.oStream ≤ o ∧ o + l ≤ Layout.oA)) :
    ∀ r ∈ changes p S, Region.Disjoint ⟨at' S o, l⟩ r := by
  rw [oTop_eq, oDigits_eq, oStream_eq, oA_eq] at h
  have h₂ : o + l ≤ 2752 := by omega_using [h]
  intro r hr
  simp only [changes, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((e | e) | ⟨k, hk, e | e⟩) | (e | e | e | e | e) <;> subst e
  · exact Offset.disjoint_base _ (by simp only [Proof.SlhDsa.Arm.workUsed]; omega_using [h]) (by omega_using [h₂])
  · exact Offset.disjoint _ (by simp only [Layout.oVars, Layout.frameLen]; omega_using [h]) (by omega_using [h₂])
      (by simp only [Layout.oVars, Layout.frameLen]; omega_using [])
  · exact Offset.disjoint _ (by rw [laneA_eq]; omega_using [h₂]) (by omega_using [h₂])
      (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_using [hk, hn])
  · exact Offset.disjoint _ (by rw [laneB_eq]; omega_using [h₂]) (by omega_using [h₂])
      (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_using [hk, hn])
  · exact Offset.disjoint _ (by rw [oDigits_eq]; omega_using [h]) (by omega_using [h₂]) (by rw [oDigits_eq]; omega_using [])
  · exact Offset.disjoint _ (by simp only [Layout.oN]; omega_using [h₂]) (by omega_using [h₂])
      (by simp only [Layout.oN, Layout.nodeSlots]; omega_using [])
  · exact Offset.disjoint _ (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega_using [h₂])
      (by omega_using [h₂]) (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega_using [])
  · exact Offset.disjoint _ (by rw [oMsg_eq]; omega_using [h]) (by omega_using [h₂]) (by rw [oMsg_eq]; omega_using [])
  · exact Offset.disjoint _ (by simp only [Layout.oFidx]; omega_using [h]) (by omega_using [h₂])
      (by simp only [Layout.oFidx]; omega_using [])

/-! ## `PK.seed` in every lane -/

/-- The lanes' `PK.seed`. -/
def seedRegions (n : Nat) (S : BitVec 32) : List Region :=
  (List.range 4).flatMap fun j => [⟨at' S (Layout.laneA j), n⟩, ⟨at' S (Layout.laneB j), n⟩]

/-- What the lanes' loops keep of the state: all but the registers and the
flags. -/
structure Kp (s s' : State) : Prop where
  sp : s'.sp = s.sp
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem Kp.of {s s' : State} (h : Keep s s') : Kp s s' := ⟨h.sp, h.rd, h.wr, h.syms⟩

theorem Kp.trans {s₁ s₂ s₃ : State} (h₁ : Kp s₁ s₂) (h₂ : Kp s₂ s₃) : Kp s₁ s₃ :=
  ⟨h₂.sp.trans h₁.sp, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.syms.trans h₁.syms⟩

theorem Scr.kp {s s' : State} {S : BitVec 32} (h : Scr s S) (h4 : s'.gpr .r4 = s.gpr .r4) (hk : Kp s s') :
    Scr s' S := h.of h4 hk.wr

/-- After the copies of `PK.seed` to the lanes below `c`. -/
structure SeedPost (n : Nat) (S : BitVec 32) (c : Nat) (s s' : State) : Prop where
  gpr : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r12 → s'.gpr r = s.gpr r
  keep : Kp s s'
  frame : Frame (seedRegions n S) s.mem s'.mem
  lanes : ∀ k < c, bytesAt s'.mem (at' S (Layout.laneA k)) n = bytesAt s.mem (at' S Layout.oPkSeed) n ∧
    bytesAt s'.mem (at' S (Layout.laneB k)) n = bytesAt s.mem (at' S Layout.oPkSeed) n

theorem lanes_lt {k : Nat} (hk : k < 4) : Layout.laneB k + 2208 ≤ 12096 ∧ Layout.laneA k + 128 ≤ 3264 := by
  rw [laneA_eq, laneB_eq]; omega_using [hk]

/-- Before step `c` of `seedLanes`' loop. -/
structure SL (n : Nat) (S : BitVec 32) (c : Nat) (s t : State) : Prop where
  post : SeedPost n S c s t
  r0 : t.gpr .r0 = S + BitVec.ofNat 32 (Layout.laneA c)
  r1 : t.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB c)
  r2 : t.gpr .r2 = BitVec.ofNat 32 (4 - c)

/-- Step `c` of `seedLanes`: `PK.seed` to lanes `c` of `A` and `B`. -/
theorem seedStep_ok {p : Params} (hn : NOk p.n) {s : State} {S : BitVec 32} (hs : Scr s S) {j : Nat} (hj : j < 4)
    {t : State} (ht : SL p.n S j s t) :
    WP isa (.block (Shake.seedStep p)) t (fun t' => SL p.n S (j + 1) s t' ∧ t'.z = decide (j + 1 = 4)) := by
  have hn32 := hn.le
  have h4 := hn.four
  have hf := hs.fit
  rw [scratchLen_eq] at hf
  obtain ⟨lB, lA⟩ := lanes_lt hj
  have ht4 : t.gpr .r4 = S := by rw [ht.post.gpr _ (by decide) (by decide) (by decide) (by decide), hs.r4]
  have hst : Scr t S := hs.kp (ht.post.gpr _ (by decide) (by decide) (by decide) (by decide)) ht.post.keep
  have pkd : ∀ r ∈ seedRegions p.n S, Region.Disjoint ⟨at' S Layout.oPkSeed, p.n⟩ r := by
    intro r hr
    simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨i, hi, rfl | rfl⟩ := hr
    · exact Offset.disjoint _ (by rw [oPkSeed_eq, laneA_eq]; omega_using [hn32])
        (by rw [oPkSeed_eq]; omega_using [hn32]) (by rw [laneA_eq]; omega_using [hn32, hi])
    · exact Offset.disjoint _ (by rw [oPkSeed_eq, laneB_eq]; omega_using [hn32])
        (by rw [oPkSeed_eq]; omega_using [hn32]) (by rw [laneB_eq]; omega_using [hn32, hi])
  have pkt : ∀ {m : Mem}, Frame (seedRegions p.n S) s.mem m →
      bytesAt m (at' S Layout.oPkSeed) p.n = bytesAt s.mem (at' S Layout.oPkSeed) p.n :=
    fun hf => bytesAt_frame hf pkd (by omega_using [hn32])
  have memA : (⟨at' S (Layout.laneA j), p.n⟩ : Region) ∈ seedRegions p.n S := by
    simp only [seedRegions, List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
  have memB : (⟨at' S (Layout.laneB j), p.n⟩ : Region) ∈ seedRegions p.n S := by
    simp only [seedRegions, List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
  have dA0 : Region.Disjoint ⟨at' S (Layout.laneA j + 0), p.n⟩ ⟨at' S Layout.oPkSeed, p.n⟩ :=
    Offset.disjoint _ (by rw [laneA_eq, oPkSeed_eq]; omega_using [hn32])
      (by rw [laneA_eq]; omega_using [hn32, hj]) (by rw [oPkSeed_eq]; omega_using [hn32])
  have dB0 : Region.Disjoint ⟨at' S (Layout.laneB j + 0), p.n⟩ ⟨at' S Layout.oPkSeed, p.n⟩ :=
    Offset.disjoint _ (by rw [laneB_eq, oPkSeed_eq]; omega_using [hn32])
      (by rw [laneB_eq]; omega_using [hn32, hj]) (by rw [oPkSeed_eq]; omega_using [hn32])
  have hlA : S.toNat + Layout.laneA j < 2 ^ 32 := by omega_using [hf, lA]
  have hlB : S.toNat + Layout.laneB j < 2 ^ 32 := by omega_using [hf, lB]
  unfold Shake.seedStep
  rw [List.append_assoc]
  refine wp_app (copyWords_ok (s := t) (t := .r0) (sr := .r4) (d₂ := 0) (d₁ := Layout.oPkSeed)
    (w := p.n / 4) (by decide) (by decide) (by rw [oPkSeed_eq]; omega_using [h4, hn32])
    (by omega_using [h4, hn32]) (by rw [ht4, oPkSeed_eq]; omega_using [h4, hn32, hf])
    (by rw [ht.r0, toNat_lea hlA]; omega_using [h4, hn32, hf, lA])
    (by rw [ht4, h4]; exact hst.rdIn (by rw [oPkSeed_eq]; omega_using [hn32]))
    (by rw [ht.r0, h4, at'_lea hlA]; exact hst.wrIn (by omega_using [hn32, lA]))
    (by rw [ht.r0, ht4, h4, at'_lea hlA]; exact dA0)) fun t₁ c₁ => ?_
  rw [ht.r0, ht4, h4, at'_lea hlA, Nat.add_zero] at c₁
  have g₁ : ∀ r, r ≠ .r12 → t₁.gpr r = t.gpr r := fun r h => c₁.gpr r h h
  have hst₁ : Scr t₁ S := hst.keep (g₁ _ (by decide)) c₁.keep
  refine wp_app (copyWords_ok (s := t₁) (t := .r1) (sr := .r4) (d₂ := 0) (d₁ := Layout.oPkSeed)
    (w := p.n / 4) (by decide) (by decide) (by rw [oPkSeed_eq]; omega_using [h4, hn32])
    (by omega_using [h4, hn32]) (by rw [g₁ _ (by decide), ht4, oPkSeed_eq]; omega_using [h4, hn32, hf])
    (by rw [g₁ _ (by decide), ht.r1, toNat_lea hlB]; omega_using [h4, hn32, hf, lB])
    (by rw [g₁ _ (by decide), ht4, h4]; exact hst₁.rdIn (by rw [oPkSeed_eq]; omega_using [hn32]))
    (by rw [g₁ _ (by decide), ht.r1, h4, at'_lea hlB]; exact hst₁.wrIn (by omega_using [hn32, lB]))
    (by rw [g₁ _ (by decide), g₁ _ (by decide), ht.r1, ht4, h4, at'_lea hlB]; exact dB0)) fun t₃ c₃ => ?_
  rw [g₁ _ (by decide), g₁ _ (by decide), ht.r1, ht4, h4, at'_lea hlB, Nat.add_zero] at c₃
  have g₃ : ∀ r, r ≠ .r12 → t₃.gpr r = t.gpr r := fun r h => by rw [c₃.gpr r h h, g₁ r h]
  refine wp_dp (op := .add) (eval_imm (by decide)) fun t₄ u₄ => wp_dp (op := .add) (eval_imm (by decide))
    fun t₅ u₅ => wp_subs (eval_imm (by decide)) fun t₆ u₆ => WP.block_nil ?_
  have m₆ : t₆.mem = t₃.mem := by rw [u₆.fl.mem, u₅.mem, u₄.mem]
  have F₁ : Frame (seedRegions p.n S) s.mem t₁.mem := ht.post.frame.trans (frame_one c₁.frame memA)
  have F₃ : Frame (seedRegions p.n S) s.mem t₃.mem := F₁.trans (frame_one c₃.frame memB)
  have dAB : Region.Disjoint ⟨at' S (Layout.laneA j), p.n⟩ ⟨at' S (Layout.laneB j), p.n⟩ :=
    Offset.disjoint _ (by rw [laneA_eq, laneB_eq]; omega_using [hn32, hj]) (by rw [laneA_eq]; omega_using [hn32, hj])
      (by rw [laneB_eq]; omega_using [hn32, hj])
  refine ⟨⟨⟨fun r h0 h1 h2 h12 => ?_, ht.post.keep.trans (Kp.of ((c₁.keep.trans c₃.keep).trans
      ((upd_keep u₄).trans (upd_keep u₅)))) |>.trans ⟨u₆.fl.sp, u₆.fl.rd, u₆.fl.wr, u₆.fl.syms⟩,
      by rw [m₆]; exact F₃, fun i hi => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [u₆.other _ h2, u₅.other _ h1, u₄.other _ h0, g₃ r h12, ht.post.gpr r h0 h1 h2 h12]
  · rw [m₆]
    by_cases e : i = j
    · subst e
      refine ⟨?_, ?_⟩
      · rw [bytesAt_frame c₃.frame (disj_one dAB) (by omega_using [hn32]), copy_bytesAt c₁, pkt ht.post.frame]
      · rw [copy_bytesAt c₃, pkt F₁]
    · have hi' : i < j := by omega_using [hi, e]
      have dA : Region.Disjoint ⟨at' S (Layout.laneA i), p.n⟩ ⟨at' S (Layout.laneA j), p.n⟩ :=
        Offset.disjoint _ (by rw [laneA_eq, laneA_eq]; omega_using [hn32, hj, hi'])
          (by rw [laneA_eq]; omega_using [hn32, hj, hi']) (by rw [laneA_eq]; omega_using [hn32, hj])
      have dB : Region.Disjoint ⟨at' S (Layout.laneB i), p.n⟩ ⟨at' S (Layout.laneB j), p.n⟩ :=
        Offset.disjoint _ (by rw [laneB_eq, laneB_eq]; omega_using [hn32, hj, hi'])
          (by rw [laneB_eq]; omega_using [hn32, hj, hi']) (by rw [laneB_eq]; omega_using [hn32, hj])
      have dAB' : Region.Disjoint ⟨at' S (Layout.laneA i), p.n⟩ ⟨at' S (Layout.laneB j), p.n⟩ :=
        Offset.disjoint _ (by rw [laneA_eq, laneB_eq]; omega_using [hn32, hj, hi'])
          (by rw [laneA_eq]; omega_using [hn32, hj, hi']) (by rw [laneB_eq]; omega_using [hn32, hj])
      have dBA : Region.Disjoint ⟨at' S (Layout.laneB i), p.n⟩ ⟨at' S (Layout.laneA j), p.n⟩ :=
        Offset.disjoint _ (by rw [laneB_eq, laneA_eq]; omega_using [hn32, hj, hi'])
          (by rw [laneB_eq]; omega_using [hn32, hj, hi']) (by rw [laneA_eq]; omega_using [hn32, hj])
      obtain ⟨hA, hB⟩ := ht.post.lanes i hi'
      refine ⟨?_, ?_⟩
      · rw [bytesAt_frame c₃.frame (disj_one dAB') (by omega_using [hn32]),
          bytesAt_frame c₁.frame (disj_one dA) (by omega_using [hn32]), hA]
      · rw [bytesAt_frame c₃.frame (disj_one dB) (by omega_using [hn32]),
          bytesAt_frame c₁.frame (disj_one dBA) (by omega_using [hn32]), hB]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, g₃ _ (by decide), ht.r0]
    simp only [dpAp]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show Layout.laneA j + Layout.strideA = Layout.laneA (j + 1) by
      simp only [laneA_eq, show Layout.strideA = 128 from rfl]; omega_using []]
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), g₃ _ (by decide), ht.r1]
    simp only [dpAp]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show Layout.laneB j + Layout.strideB = Layout.laneB (j + 1) by
      simp only [laneB_eq, show Layout.strideB = 2208 from rfl]; omega_using []]
  · rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), g₃ _ (by decide), ht.r2]
    exact VG.Arm.ZeroLoop.count_pred hj
  · rw [u₆.fl.z, u₅.other _ (by decide), u₄.other _ (by decide), g₃ _ (by decide), ht.r2,
      VG.Arm.ZeroLoop.count_pred hj]
    exact VG.Arm.ZeroLoop.count_z (by decide) hj

/-- `seedLanes`: `PK.seed` (at `oPkSeed`) to every lane of `A` and `B`, a lane
of each a step. -/
theorem seedLanes_ok {p : Params} (hn : NOk p.n) {s : State} {S : BitVec 32} (hs : Scr s S) :
    WP isa (Shake.seedLanes p) s (SeedPost p.n S 4 s) := by
  unfold Shake.seedLanes
  refine WP.seq ?_
  rw [List.append_assoc]
  refine lea_ok (d := .r0) (b := .r4) (.inl (by decide)) fun y₁ u₁ =>
    lea_ok (d := .r1) (b := .r4) (.inl (by decide)) fun y₂ u₂ => wp_mov (eval_imm (by decide)) fun y₃ u₃ =>
      WP.block_nil ?_
  refine WP.loop (M := isa) (fun m t => ∃ c, c < 4 ∧ m = 4 - c ∧ SL p.n S c s t) ?_ 4 y₃
    ⟨0, by decide, rfl, ⟨⟨fun r h0 h1 h2 _ => by rw [u₃.other _ h2, u₂.other _ h1, u₁.other _ h0],
      Kp.of ((upd_keep u₁).trans ((upd_keep u₂).trans (upd_keep u₃))), by rw [u₃.mem, u₂.mem, u₁.mem]; exact Frame.refl _ _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hs.r4],
      by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hs.r4], by rw [u₃.gpr]; rfl⟩⟩
  rintro m t ⟨c, hc, rfl, ht⟩
  refine WP.mono (seedStep_ok hn hs hc ht) fun t' ⟨ht', hz⟩ => ?_
  by_cases e : c + 1 = 4
  · refine .inl ⟨by show some (!t'.z) = some false; rw [hz, decide_eq_true e]; rfl, ?_⟩
    rw [e] at ht'; exact ht'.post
  · exact .inr ⟨by show some (!t'.z) = some true; rw [hz, decide_eq_false e]; rfl, 4 - (c + 1), by omega_using [hc],
      c + 1, by omega_using [hc, e], rfl, ht'⟩

/-! ## The lanes' addresses -/

/-- The four bytes of a word, little-endian. -/
def w4 (v : BitVec 32) : List Byte := (List.range 4).map fun d => v.extractLsb' (8 * d) 8

/-- What the four stores of a lane's layer and tree addresses do: `r1`, `lr`,
`r2`, `r3` to the 16 bytes at `a`. -/
structure St16 (s s' : State) (a : Addr) : Prop where
  gpr : s'.gpr = s.gpr
  keep : Keep s s'
  bytes : bytesAt s'.mem a 16 = w4 (s.gpr .r1) ++ (w4 (s.gpr .lr) ++ (w4 (s.gpr .r2) ++ w4 (s.gpr .r3)))
  frame : Frame [⟨a, 16⟩] s.mem s'.mem

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem stores16_ok {b : Reg} {o : Nat} (ho : o + 16 ≤ 4096) (hf : (s.gpr b).toNat + o + 16 ≤ 2 ^ 32)
    (hin : InRegions s.wr (at' (s.gpr b) o) 16) (k : ∀ s', St16 s s' (at' (s.gpr b) o) → WP isa (.block is) s' Q) :
    WP isa (.block (([.str .r1 b o, .str .lr b (o + 4), .str .r2 b (o + 8), .str .r3 b (o + 12)] : List Instr) ++
      is)) s Q := by
  simp only [List.cons_append, List.nil_append]
  obtain ⟨B, hB⟩ : ∃ B, s.gpr b = B := ⟨_, rfl⟩
  rw [hB] at hf hin k
  have i0 : InRegions s.wr (at' B o) 4 := by
    have := inRegions_at' (k := 0) (l := 4) hin (by omega_using []); rwa [Nat.add_zero] at this
  have i1 : InRegions s.wr (at' B (o + 4)) 4 := inRegions_at' (k := 4) (l := 4) hin (by omega_using [])
  have i2 : InRegions s.wr (at' B (o + 8)) 4 := inRegions_at' (k := 8) (l := 4) hin (by omega_using [])
  have i3 : InRegions s.wr (at' B (o + 12)) 4 := inRegions_at' (k := 12) (l := 4) hin (by omega_using [])
  refine wp_str' (off := o) (by omega_using [ho]) (by rw [hB]; omega_using [hf]) (by rw [hB]; exact i0)
    fun s₁ u₁ => ?_
  have g₁ : s₁.gpr b = B := by rw [u₁.gpr, hB]
  refine wp_str' (off := o + 4) (by omega_using [ho]) (by rw [g₁]; omega_using [hf]) (by rw [g₁, u₁.wr]; exact i1)
    fun s₂ u₂ => ?_
  have g₂ : s₂.gpr b = B := by rw [u₂.gpr, g₁]
  refine wp_str' (off := o + 8) (by omega_using [ho]) (by rw [g₂]; omega_using [hf])
    (by rw [g₂, u₂.wr, u₁.wr]; exact i2) fun s₃ u₃ => ?_
  have g₃ : s₃.gpr b = B := by rw [u₃.gpr, g₂]
  refine wp_str' (off := o + 12) (by omega_using [ho]) (by rw [g₃]; omega_using [hf])
    (by rw [g₃, u₃.wr, u₂.wr, u₁.wr]; exact i3) fun s₄ u₄ => k s₄ ?_
  rw [hB] at u₁
  rw [g₁] at u₂
  rw [g₂] at u₃
  rw [g₃] at u₄
  have e1 : s₁.gpr = s.gpr := u₁.gpr
  have e2 : s₂.gpr = s.gpr := by rw [u₂.gpr, e1]
  have e3 : s₃.gpr = s.gpr := by rw [u₃.gpr, e2]
  have G : s₄.gpr = s.gpr := by rw [u₄.gpr, e3]
  have d : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j →
      Region.Disjoint ⟨at' B (o + 4 * i), 4⟩ ⟨at' B (o + 4 * j), 4⟩ := fun i j hi hj e =>
    Offset.disjoint _ (by omega_using [e]) (by omega_using [ho, hi]) (by omega_using [ho, hj])
  have f₂ : Frame [⟨at' B (o + 4 * 1), 4⟩] s₁.mem s₂.mem := by rw [u₂.mem]; exact frame_writeW32 _ _ _
  have f₃ : Frame [⟨at' B (o + 4 * 2), 4⟩] s₂.mem s₃.mem := by rw [u₃.mem]; exact frame_writeW32 _ _ _
  have f₄ : Frame [⟨at' B (o + 4 * 3), 4⟩] s₃.mem s₄.mem := by rw [u₄.mem]; exact frame_writeW32 _ _ _
  have w0 : bytesAt s₄.mem (at' B (o + 4 * 0)) 4 = w4 (s.gpr .r1) := by
    rw [bytesAt_frame f₄ (disj_one (d 0 3 (by decide) (by decide) (by decide))) (by decide),
      bytesAt_frame f₃ (disj_one (d 0 2 (by decide) (by decide) (by decide))) (by decide),
      bytesAt_frame f₂ (disj_one (d 0 1 (by decide) (by decide) (by decide))) (by decide), u₁.mem, Nat.mul_zero,
      Nat.add_zero, bytesAt_writeW32]; rfl
  have w1 : bytesAt s₄.mem (at' B (o + 4 * 1)) 4 = w4 (s.gpr .lr) := by
    rw [bytesAt_frame f₄ (disj_one (d 1 3 (by decide) (by decide) (by decide))) (by decide),
      bytesAt_frame f₃ (disj_one (d 1 2 (by decide) (by decide) (by decide))) (by decide), u₂.mem,
      bytesAt_writeW32, e1]; rfl
  have w2 : bytesAt s₄.mem (at' B (o + 4 * 2)) 4 = w4 (s.gpr .r2) := by
    rw [bytesAt_frame f₄ (disj_one (d 2 3 (by decide) (by decide) (by decide))) (by decide), u₃.mem,
      bytesAt_writeW32, e2]; rfl
  have w3 : bytesAt s₄.mem (at' B (o + 4 * 3)) 4 = w4 (s.gpr .r3) := by
    rw [u₄.mem, bytesAt_writeW32, e3]; rfl
  refine ⟨G, (mupd_keep u₁).trans ((mupd_keep u₂).trans ((mupd_keep u₃).trans (mupd_keep u₄))), ?_, ?_⟩
  · rw [Nat.mul_zero, Nat.add_zero] at w0
    rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, bytesAt_at'_add, bytesAt_at'_add, bytesAt_at'_add,
      show o + 4 + 4 + 4 = o + 4 * 3 by omega_using [], show o + 4 + 4 = o + 4 * 2 by omega_using [],
      show o + 4 = o + 4 * 1 by omega_using [], w0, w1, w2, w3]
  · have s4 : ∀ j, j < 4 → Region.Sub ⟨at' B (o + 4 * j), 4⟩ ⟨at' B o, 16⟩ := fun j hj =>
      Offset.sub _ (by omega_using []) (by omega_using [hj])
    have f₁ : Frame [⟨at' B (o + 4 * 0), 4⟩] s.mem s₁.mem := by rw [u₁.mem]; exact frame_writeW32 _ _ _
    refine (frame_in f₁ (List.mem_singleton_self _) (s4 0 (by decide))).trans
      ((frame_in f₂ (List.mem_singleton_self _) (s4 1 (by decide))).trans
      ((frame_in f₃ (List.mem_singleton_self _) (s4 2 (by decide))).trans
      (frame_in f₄ (List.mem_singleton_self _) (s4 3 (by decide)))))

end

theorem toByte_hilo {hi lo : Nat} (hh : hi < 2 ^ 32) (hl : lo < 2 ^ 32) :
    Spec.SlhDsa.toByte (hi * 2 ^ 32 + lo) 12 =
      Spec.SlhDsa.toByte 0 4 ++ (Spec.SlhDsa.toByte hi 4 ++ Spec.SlhDsa.toByte lo 4) := by
  simp only [Spec.SlhDsa.toByte, show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl,
    show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ofNat] <;> omega_using [hh, hl]

/-- The 16 bytes of a lane's address as `treeLanes` stores them: the layer
`L`, zeros, then the high and low words `H` and `Lo` of the tree. -/
theorem lane16 (L H Lo : BitVec 32) :
    w4 (rev L) ++ (w4 0 ++ (w4 (rev H) ++ w4 (rev Lo))) =
      Proof.SlhDsa.layerTree L.toNat (H.toNat * 2 ^ 32 + Lo.toNat) := by
  rw [Proof.SlhDsa.layerTree, toByte_hilo H.isLt Lo.isLt]
  simp only [w4, rev_bytes]
  rfl

/-- Lane `k`'s (`b = 0`: `A`, else `B`) address. -/
def laneAdrs (n k b : Nat) : Nat := (if b = 0 then Layout.laneA k else Layout.laneB k) + n

/-- The lanes' layer and tree addresses. -/
def adrsRegions (n : Nat) (S : BitVec 32) : List Region :=
  (List.range 4).flatMap fun k => (List.range 2).map fun b => ⟨at' S (laneAdrs n k b), 16⟩

theorem laneAdrs_lt {n k b : Nat} (hn : n ≤ 32) (hk : k < 4) (_hb : b < 2) :
    2752 + n ≤ laneAdrs n k b ∧ laneAdrs n k b + 16 ≤ 9936 := by
  simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega

theorem laneAdrs_disj {n k b k' b' : Nat} (hn : n ≤ 32) (hk : k < 4) (hk' : k' < 4) (hb : b < 2) (hb' : b' < 2)
    (h : 2 * k + b ≠ 2 * k' + b') : laneAdrs n k b + 16 ≤ laneAdrs n k' b' ∨ laneAdrs n k' b' + 16 ≤ laneAdrs n k b := by
  simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> split <;> omega

theorem mem_adrsRegions {n k b : Nat} {S : BitVec 32} (hk : k < 4) (hb : b < 2) :
    (⟨at' S (laneAdrs n k b), 16⟩ : Region) ∈ adrsRegions n S := by
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨k, hk, b, hb, rfl⟩

/-- The 16 bytes `adrsLoop` stores: `r1`, `lr`, `r2`, `r3` of `s`. -/
abbrev a16Of (s : State) : List Byte := w4 (s.gpr .r1) ++ (w4 (s.gpr .lr) ++ (w4 (s.gpr .r2) ++ w4 (s.gpr .r3)))

/-- The four lanes' 16 bytes from `S + o`, `st` apart. -/
abbrev alRegions (S : BitVec 32) (o st : Nat) : List Region := (List.range 4).map fun k => ⟨at' S (o + st * k), 16⟩

/-- Before step `c` of `adrsLoop o st`, entered in `s`. -/
structure AL (S : BitVec 32) (o st c : Nat) (s t : State) : Prop where
  r0 : t.gpr .r0 = S + BitVec.ofNat 32 (o + st * c)
  r12 : t.gpr .r12 = BitVec.ofNat 32 (4 - c)
  gpr : ∀ r, r ≠ .r0 → r ≠ .r12 → t.gpr r = s.gpr r
  keep : Kp s t
  frame : Frame (alRegions S o st) s.mem t.mem
  done : ∀ k < c, bytesAt t.mem (at' S (o + st * k)) 16 = a16Of s

/-- `adrsLoop o st`: the 16 bytes of `r1`, `lr`, `r2`, `r3` to the four lanes from
`scratch + o`, `st` apart. -/
theorem adrsLoop_ok {s : State} {S : BitVec 32} (hs : Scr s S) {o st : Nat} (hst : 16 ≤ st)
    (henc : encodable (BitVec.ofNat 32 st) = true) (ho : o + st * 3 + 16 ≤ 65536) :
    WP isa (Shake.adrsLoop o st) s (AL S o st 4 s) := by
  have hf := hs.fit
  rw [scratchLen_eq] at hf
  unfold Shake.adrsLoop
  refine WP.seq ?_
  refine lea_ok (d := .r0) (b := .r4) (.inl (by decide)) fun y₁ u₁ => wp_mov (eval_imm (by decide)) fun y₂ u₂ =>
    WP.block_nil ?_
  refine WP.loop (M := isa) (fun m t => ∃ c, c < 4 ∧ m = 4 - c ∧ AL S o st c s t) ?_ 4 y₂
    ⟨0, by decide, rfl, by rw [u₂.other _ (by decide), u₁.gpr, hs.r4, Nat.mul_zero, Nat.add_zero],
      by rw [u₂.gpr]; rfl, fun r h0 h12 => by rw [u₂.other _ h12, u₁.other _ h0],
      Kp.of ((upd_keep u₁).trans (upd_keep u₂)), by rw [u₂.mem, u₁.mem]; exact Frame.refl _ _,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro m t ⟨c, hc, rfl, ht⟩
  have hc3 : st * c ≤ st * 3 := Nat.mul_le_mul_left st (by omega_using [hc])
  have hl : S.toNat + (o + st * c) < 2 ^ 32 := by omega_using [hf, ho, hc3]
  have mem_c : (⟨at' S (o + st * c), 16⟩ : Region) ∈ alRegions S o st :=
    List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩
  have hwr : InRegions t.wr (at' (t.gpr .r0) 0) 16 := by
    rw [ht.r0, at'_lea hl, Nat.add_zero, ht.keep.wr]
    exact hs.wrIn (by omega_using [ho, hc3])
  show WP isa (.block (([.str .r1 .r0 0, .str .lr .r0 (0 + 4), .str .r2 .r0 (0 + 8), .str .r3 .r0 (0 + 12)] :
    List Instr) ++ [.dp .add .r0 .r0 (.imm (BitVec.ofNat 32 st)), .subs .r12 .r12 (.imm 1)])) t _
  refine stores16_ok (b := .r0) (o := 0) (by decide) (by rw [ht.r0, toNat_lea hl]; omega_using [hf, ho, hc3])
    hwr fun t₁ h₁ => ?_
  rw [ht.r0, at'_lea hl, Nat.add_zero] at h₁
  refine wp_dp (op := .add) (eval_imm henc) fun t₂ u₂ => wp_subs (eval_imm (by decide)) fun t₃ u₃ =>
    WP.block_nil ?_
  have g₃ : ∀ r, r ≠ .r0 → r ≠ .r12 → t₃.gpr r = t.gpr r := fun r h0 h12 => by
    rw [u₃.other _ h12, u₂.other _ h0, h₁.gpr]
  have m₃ : t₃.mem = t₁.mem := by rw [u₃.fl.mem, u₂.mem]
  have hA : a16Of t = a16Of s := by
    simp only [a16Of]
    rw [ht.gpr _ (by decide) (by decide), ht.gpr _ (by decide) (by decide), ht.gpr _ (by decide) (by decide),
      ht.gpr _ (by decide) (by decide)]
  have ev : isa.eval .ne t₃ = some (!t₃.z) := rfl
  have hz : t₃.z = decide (c + 1 = 4) := by
    rw [u₃.fl.z, u₂.other _ (by decide), h₁.gpr, ht.r12, VG.Arm.ZeroLoop.count_pred hc]
    exact VG.Arm.ZeroLoop.count_z (by decide) hc
  have I : AL S o st (c + 1) s t₃ := by
    refine ⟨?_, ?_, fun r h0 h12 => by rw [g₃ r h0 h12, ht.gpr r h0 h12],
      ht.keep.trans (Kp.of (h₁.keep.trans (upd_keep u₂)) |>.trans ⟨u₃.fl.sp, u₃.fl.rd, u₃.fl.wr, u₃.fl.syms⟩),
      by rw [m₃]; exact ht.frame.trans (frame_one h₁.frame mem_c), fun k hk => ?_⟩
    · rw [u₃.other _ (by decide), u₂.gpr, h₁.gpr, ht.r0]
      simp only [dpAp]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_assoc]
    · rw [u₃.gpr, u₂.other _ (by decide), h₁.gpr, ht.r12]; exact VG.Arm.ZeroLoop.count_pred hc
    · rw [m₃]
      by_cases e : k = c
      · subst e; rw [h₁.bytes]; exact hA
      · have hk' : k < c := by omega_using [hk, e]
        have hkc : st * k + 16 ≤ st * c := by
          have := Nat.mul_le_mul_left st (show k + 1 ≤ c by omega_using [hk']); rw [Nat.mul_succ] at this
          omega_using [this, hst]
        rw [bytesAt_frame h₁.frame (disj_one (Offset.disjoint _ (.inl (by omega_using [hkc]))
          (by omega_using [ho, hc3, hkc]) (by omega_using [ho, hc3]))) (by decide)]
        exact ht.done k hk'
  by_cases e : c + 1 = 4
  · refine .inl ⟨by rw [ev, hz, decide_eq_true e]; rfl, ?_⟩
    rw [e] at I; exact I
  · exact .inr ⟨by rw [ev, hz, decide_eq_false e]; rfl, 4 - (c + 1), by omega_using [hc],
      c + 1, by omega_using [hc, e], rfl, I⟩

/-- What `treeLanes` does: every lane's 16 bytes of layer and tree addresses
`a16`, through `r0`–`r3`, `r12` and `lr`. -/
structure TreePost (n : Nat) (S : BitVec 32) (a16 : List Byte) (s s' : State) : Prop where
  gpr : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → r ≠ .lr → s'.gpr r = s.gpr r
  keep : Kp s s'
  frame : Frame (adrsRegions n S) s.mem s'.mem
  lanes : ∀ k < 4, ∀ b < 2, bytesAt s'.mem (at' S (laneAdrs n k b)) 16 = a16

theorem laneAdrs_A (n k : Nat) : laneAdrs n k 0 = (Layout.laneA 0 + n) + Layout.strideA * k := by
  simp only [laneAdrs, laneA_eq, show Layout.strideA = 128 from rfl, ↓reduceIte]; omega_using []

theorem laneAdrs_B (n k : Nat) : laneAdrs n k 1 = (Layout.laneB 0 + n) + Layout.strideB * k := by
  simp only [laneAdrs, laneB_eq, show Layout.strideB = 2208 from rfl]; simp; omega_using []

/-- `treeLanes p layer hi lo`: every lane's layer and tree addresses, the
16 bytes `layerTree L T` of the layer `L` in `layer` and the tree
`T = hi·2³² + lo`, the lanes `A` then the lanes `B`. -/
theorem treeLanes_ok {p : Params} (hn : NOk p.n) {layer hi lo : Reg} (hhi : hi ≠ .r1) (hlo₁ : lo ≠ .r1)
    (hlo₂ : lo ≠ .r2) {s : State} {S : BitVec 32} (hs : Scr s S) :
    WP isa (Shake.treeLanes p layer hi lo) s
      (TreePost p.n S (Proof.SlhDsa.layerTree (s.gpr layer).toNat ((s.gpr hi).toNat * 2 ^ 32 + (s.gpr lo).toNat)) s) := by
  have hn32 := hn.le
  unfold Shake.treeLanes
  refine WP.seq (wp_rev fun s₁ u₁ => wp_rev fun s₂ u₂ => wp_rev fun s₃ u₃ => wp_mov (eval_imm (by decide))
    fun s₄ u₄ => WP.block_nil ?_)
  have k₄ : Keep s s₄ := (upd_keep u₁).trans ((upd_keep u₂).trans ((upd_keep u₃).trans (upd_keep u₄)))
  have g₄ : s₄.gpr .r4 = s.gpr .r4 := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  have hs₄ : Scr s₄ S := hs.keep g₄ k₄
  have ha : a16Of s₄ = Proof.SlhDsa.layerTree (s.gpr layer).toNat ((s.gpr hi).toNat * 2 ^ 32 + (s.gpr lo).toNat) := by
    simp only [a16Of]
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, u₄.gpr,
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ hhi, u₄.other _ (by decide), u₃.gpr,
      u₂.other _ hlo₂, u₁.other _ hlo₁]
    exact lane16 _ _ _
  refine WP.seq (WP.mono (adrsLoop_ok hs₄ (o := Layout.laneA 0 + p.n) (st := Layout.strideA) (by decide)
    (by decide) (by simp only [laneA_eq, show Layout.strideA = 128 from rfl]; omega_using [hn32])) fun t₁ hA => ?_)
  have hs₁ : Scr t₁ S := hs₄.kp (hA.gpr _ (by decide) (by decide)) hA.keep
  refine WP.mono (adrsLoop_ok hs₁ (o := Layout.laneB 0 + p.n) (st := Layout.strideB) (by decide)
    (by decide) (by simp only [laneB_eq, show Layout.strideB = 2208 from rfl]; omega_using [hn32])) fun t₂ hB => ?_
  have hBa : a16Of t₁ = a16Of s₄ := by
    simp only [a16Of]
    rw [hA.gpr _ (by decide) (by decide), hA.gpr _ (by decide) (by decide), hA.gpr _ (by decide) (by decide),
      hA.gpr _ (by decide) (by decide)]
  have subA : ∀ r ∈ alRegions S (Layout.laneA 0 + p.n) Layout.strideA, ∃ R ∈ adrsRegions p.n S, Region.Sub r R := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, mem_adrsRegions (List.mem_range.mp hk) (b := 0) (by decide), by rw [laneAdrs_A]; exact fun _ h => h⟩
  have subB : ∀ r ∈ alRegions S (Layout.laneB 0 + p.n) Layout.strideB, ∃ R ∈ adrsRegions p.n S, Region.Sub r R := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, mem_adrsRegions (List.mem_range.mp hk) (b := 1) (by decide), by rw [laneAdrs_B]; exact fun _ h => h⟩
  have m4 : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine ⟨fun r h0 h1 h2 h3 h12 hl => ?_, (Kp.of k₄).trans (hA.keep.trans hB.keep),
    by rw [← m4]; exact (hA.frame.sub subA).trans (hB.frame.sub subB),
    fun k hk b hb => ?_⟩
  · rw [hB.gpr r h0 h12, hA.gpr r h0 h12, u₄.other _ hl, u₃.other _ h3, u₂.other _ h2, u₁.other _ h1]
  · rcases (show b = 0 ∨ b = 1 by omega_using [hb]) with rfl | rfl
    · rw [laneAdrs_A, bytesAt_frame hB.frame (fun r hr => by
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
          have := List.mem_range.mp hk'
          exact Offset.disjoint _ (by
            simp only [laneA_eq, laneB_eq, show Layout.strideA = 128 from rfl, show Layout.strideB = 2208 from rfl]
            omega_using [hk, this, hn32])
            (by simp only [laneA_eq, show Layout.strideA = 128 from rfl]; omega_using [hk, hn32])
            (by simp only [laneB_eq, show Layout.strideB = 2208 from rfl]; omega_using [this, hn32])) (by decide),
        hA.done k hk, ha]
    · rw [laneAdrs_B, hB.done k hk, hBa, ha]

/-! ## The lanes' `Env` -/

theorem seed_adrs_disj {n k k' b : Nat} (hn : n ≤ 32) (hk : k < 4) (hk' : k' < 4) (hb : b < 2) (S : BitVec 32) :
    Region.Disjoint ⟨at' S (Layout.laneA k), n⟩ ⟨at' S (laneAdrs n k' b), 16⟩ ∧
      Region.Disjoint ⟨at' S (Layout.laneB k), n⟩ ⟨at' S (laneAdrs n k' b), 16⟩ := by
  have := laneAdrs_lt (b := b) hn hk' hb
  refine ⟨Offset.disjoint _ ?_ (by rw [laneA_eq]; omega_using [hn, hk]) (by omega_using [this]),
    Offset.disjoint _ ?_ (by rw [laneB_eq]; omega_using [hn, hk]) (by omega_using [this])⟩ <;>
    simp only [laneAdrs, laneA_eq, laneB_eq] <;> split <;> omega

/-- What lies below the lanes is apart from their `PK.seed` and addresses. -/
theorem seedRegions_disj {n : Nat} (hn : n ≤ 32) (S : BitVec 32) {o l : Nat} (h : o + l ≤ Layout.oA) :
    ∀ r ∈ seedRegions n S, Region.Disjoint ⟨at' S o, l⟩ r := by
  rw [oA_eq] at h
  intro r hr
  simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨k, hk, rfl | rfl⟩ := hr
  · exact Offset.disjoint _ (by rw [laneA_eq]; omega_using [h]) (by omega_using [h])
      (by rw [laneA_eq]; omega_using [hn, hk])
  · exact Offset.disjoint _ (by rw [laneB_eq]; omega_using [h]) (by omega_using [h])
      (by rw [laneB_eq]; omega_using [hn, hk])

theorem adrsRegions_disj {n : Nat} (hn : n ≤ 32) (S : BitVec 32) {o l : Nat} (h : o + l ≤ Layout.oA) :
    ∀ r ∈ adrsRegions n S, Region.Disjoint ⟨at' S o, l⟩ r := by
  rw [oA_eq] at h
  intro r hr
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
  obtain ⟨k, hk, b, hb, rfl⟩ := hr
  have := laneAdrs_lt (b := b) hn hk hb
  exact Offset.disjoint _ (by omega_using [h, this]) (by omega_using [h]) (by omega_using [this])

/-- `PK.seed` `pk` in every lane, with what `thash4` needs at `oMid`, then
the stores of the addresses `a16`: the lanes' `Env`. -/
theorem env_of {p : Params} (hn : NOk p.n) {S : BitVec 32} {m₁ m₂ : Mem} {pk a16 : List Byte}
    (hseed : ∀ k < 4, bytesAt m₁ (at' S (Layout.laneA k)) p.n = pk ∧ bytesAt m₁ (at' S (Layout.laneB k)) p.n = pk)
    (hmid : (famOf p).Mid (bytesAt m₁ (at' S Layout.oMid) 32) pk)
    (hf : Frame (adrsRegions p.n S) m₁ m₂)
    (ha : ∀ k < 4, ∀ b < 2, bytesAt m₂ (at' S (laneAdrs p.n k b)) 16 = a16) : Env p m₂ S pk a16 := by
  have hn32 := hn.le
  have hd : ∀ k < 4, ∀ r ∈ adrsRegions p.n S, Region.Disjoint ⟨at' S (Layout.laneA k), p.n⟩ r ∧
      Region.Disjoint ⟨at' S (Layout.laneB k), p.n⟩ r := fun k hk r hr => by
    simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
    obtain ⟨k', hk', b, hb, rfl⟩ := hr
    exact seed_adrs_disj hn32 hk hk' hb S
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    mid_frame hmid hf (adrsRegions_disj hn32 S (by simp only [Layout.oMid, oA_eq]; omega_using []))⟩
  · rw [bytesAt_frame hf (fun r hr => (hd k hk r hr).1) (by omega_using [hn32])]; exact (hseed k hk).1
  · rw [bytesAt_frame hf (fun r hr => (hd k hk r hr).2) (by omega_using [hn32])]; exact (hseed k hk).2
  · simpa [laneAdrs] using ha k hk 0 (by decide)
  · simpa [laneAdrs] using ha k hk 1 (by decide)

/-! ## Key pieces to `oKeys` -/

/-- After the copies of the first `c` of `C` pieces of `n` bytes from `X` to
`oKeys`. -/
structure InPost (n C c : Nat) (S X : BitVec 32) (s s' : State) : Prop where
  gpr : ∀ r, r ≠ .r12 → s'.gpr r = s.gpr r
  keep : Keep s s'
  keys : ∀ i < c, bytesAt s'.mem (at' S (Layout.oKeys + 32 * i)) n = bytesAt s.mem (at' X (n * i)) n
  frame : Frame [⟨at' S Layout.oKeys, 32 * C⟩] s.mem s'.mem

theorem mul_le_of_lt {n i c : Nat} (h : i < c) : n * i + n ≤ n * c := by
  have := Nat.mul_le_mul_left n (show i + 1 ≤ c by omega_using [h]); rwa [Nat.mul_succ] at this

/-- `keysIn p c src`: the `c ≤ 4` pieces of `n` bytes at `src` (`X`) to
`oKeys + 32 i`, through `r12`. -/
theorem keysIn_ok {p : Params} (hn : NOk p.n) {c : Nat} (hc : c ≤ 4) {src : Reg} (hsrc : src ≠ .r12)
    {s : State} {S X : BitVec 32} (hs : Scr s S) (hX : s.gpr src = X)
    (hr : InRegions (s.rd ++ s.wr) (State.addr X) (p.n * c)) (hfx : X.toNat + p.n * c ≤ 2 ^ 32)
    (hdis : Region.Disjoint ⟨State.addr X, p.n * c⟩ ⟨at' S Layout.oKeys, 32 * c⟩) :
    WP isa (.block (Shake.keysIn p c src)) s (InPost p.n c c S X s) := by
  have hn32 := hn.le
  have h4 := hn.four
  have hf := hs.fit
  rw [scratchLen_eq] at hf
  have hnc : p.n * c ≤ 128 := Nat.mul_le_mul hn32 hc
  unfold Shake.keysIn
  refine wp_range_flatMap (P := fun j t => InPost p.n c j S X s t) c
    ⟨fun _ _ => rfl, Keep.refl _, fun j hj => absurd hj (Nat.not_lt_zero _), Frame.refl _ _⟩ fun j hj t ht => ?_
  have hnj := mul_le_of_lt (n := p.n) hj
  have ht4 : t.gpr .r4 = S := by rw [ht.gpr _ (by decide), hs.r4]
  have htX : t.gpr src = X := by rw [ht.gpr _ hsrc, hX]
  have hst : Scr t S := hs.keep (ht.gpr _ (by decide)) ht.keep
  have sX : Region.Sub ⟨at' X (p.n * j), p.n⟩ ⟨State.addr X, p.n * c⟩ := Offset.sub_base _ hnj
  have sK : Region.Sub ⟨at' S (Layout.oKeys + 32 * j), p.n⟩ ⟨at' S Layout.oKeys, 32 * c⟩ :=
    Offset.sub _ (by omega_using []) (by omega_using [hn32, hj])
  have hXt : bytesAt t.mem (at' X (p.n * j)) p.n = bytesAt s.mem (at' X (p.n * j)) p.n :=
    bytesAt_frame ht.frame (disj_one (hdis.sub_left sX)) (by omega_using [hn32])
  refine WP.mono (copyWords_ok (s := t) (t := .r4) (sr := src) (d₂ := Layout.oKeys + 32 * j) (d₁ := p.n * j)
    (w := p.n / 4) (by decide) hsrc (by omega_using [h4, hnj, hnc]) (by rw [oKeys_eq]; omega_using [h4, hn32, hj, hc])
    (by rw [htX]; omega_using [h4, hnj, hfx]) (by rw [ht4, oKeys_eq]; omega_using [h4, hn32, hj, hc, hf])
    (by rw [htX, h4, ht.keep.rd, ht.keep.wr]; exact inRegions_off hr hnj)
    (by rw [ht4, h4]; exact hst.wrIn (by rw [oKeys_eq]; omega_using [hn32, hj, hc]))
    (by rw [ht4, htX, h4]; exact (hdis.sub_left sX).sub_right sK |>.symm)) fun t₁ c₁ => ?_
  rw [ht4, htX, h4] at c₁
  refine ⟨fun r hr => by rw [c₁.gpr r hr hr, ht.gpr r hr], ht.keep.trans c₁.keep, fun i hi => ?_,
    ht.frame.trans (frame_in c₁.frame (List.mem_singleton_self _) sK)⟩
  by_cases e : i = j
  · subst e; rw [copy_bytesAt c₁, hXt]
  · rw [bytesAt_frame c₁.frame (disj_one (Offset.disjoint _ (by omega_using [e, hn32]) (by rw [oKeys_eq]; omega_using [hn32, hi, hj, hc])
      (by rw [oKeys_eq]; omega_using [hn32, hj, hc]))) (by omega_using [hn32])]
    exact ht.keys i (by omega_using [hi, e])

/-! ## The caller's registers at `oTop` -/

theorem topSaved_length : Shake.topSaved.length = 8 := rfl

/-- The caller's registers (`σ`'s), saved at `oTop` of `scratch` `S`. -/
def TopSaved (m : Mem) (S : BitVec 32) (σ : State) : Prop :=
  ∀ i (h : i < Shake.topSaved.length),
    m.readW (at' S Layout.oTop + BitVec.ofNat 64 (4 * i)) 32 = σ.gpr Shake.topSaved[i]

/-- The saved registers, outside what a frame changes. -/
theorem TopSaved.frame {m m' : Mem} {S : BitVec 32} {σ : State} (h : TopSaved m S σ) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S Layout.oTop, 32⟩ r) : TopSaved m' S σ := by
  intro i hi
  rw [hf.readW (r := ⟨at' S Layout.oTop, 32⟩) (Offset.contains_base _ (by rw [topSaved_length] at hi; omega_using [hi])
    (by rw [topSaved_length] at hi; omega_using [hi])) hd (by decide)]
  exact h i hi

/-- `saveRegsAt oTop b topSaved`, with `scratch` in `b`. -/
theorem saveTop_ok {b : Reg} {s : State} {S : BitVec 32} (hb : s.gpr b = S)
    (hw : (⟨State.addr S, scratchLen⟩ : Region) ∈ s.wr) (hf : S.toNat + scratchLen ≤ 2 ^ 32) :
    WP isa (.block (saveRegsAt Layout.oTop b Shake.topSaved)) s (fun s' =>
      s'.gpr = s.gpr ∧ Keep s s' ∧ TopSaved s'.mem S s ∧ Frame [⟨at' S Layout.oTop, 32⟩] s.mem s'.mem) := by
  rw [scratchLen_eq] at hf
  have hs : Scr { s with gpr := fun r => if r = .r4 then S else s.gpr r } S := ⟨by simp, hw, by rw [scratchLen_eq]; exact hf⟩
  refine WP.mono (saveRegsAt_ok (b := b) (o := Layout.oTop) (rs := Shake.topSaved) (by decide)
    (by rw [hb, topSaved_length, oTop_eq]; omega_using [hf])
    (by rw [hb, topSaved_length]; exact hs.wrIn (by rw [oTop_eq]; omega_using []))) fun s' h => ?_
  rw [hb] at h
  exact ⟨h.gpr, h.keep, h.words, h.frame⟩

/-- `restoreRegsAt oTop topSaved`: the caller's registers back, but `r11`. -/
theorem restoreTop_ok {s σ : State} {S : BitVec 32} (hs : Scr s S) (hsv : TopSaved s.mem S σ) :
    WP isa (.block (restoreRegsAt Layout.oTop Shake.topSaved)) s (fun s' =>
      (∀ r ∈ preserved, r ≠ .r11 → s'.gpr r = σ.gpr r) ∧ (∀ r, r ∉ Shake.topSaved → s'.gpr r = s.gpr r) ∧
        s'.mem = s.mem ∧ Keep s s') := by
  have hf := hs.fit
  rw [scratchLen_eq] at hf
  refine WP.mono (restoreRegsAt_ok (o := Layout.oTop) (rs := Shake.topSaved) (by decide) (by decide)
    (by rw [hs.r4, topSaved_length, oTop_eq]; omega_using [hf])
    (by rw [hs.r4, topSaved_length]; exact hs.rdIn (by rw [oTop_eq]; omega_using []))) fun s' h => ?_
  rw [hs.r4] at h
  refine ⟨fun r hr h11 => ?_, h.other, h.mem, h.keep⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show r ∈ Shake.topSaved by revert r; decide)
  rw [h.regs i hi, hsv i hi]

end VG.Proof.SlhDsa.Arm.Top
