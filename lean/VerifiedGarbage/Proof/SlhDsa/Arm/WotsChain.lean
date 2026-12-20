module

public import VerifiedGarbage.Proof.SlhDsa.Arm.WotsBase
public import VerifiedGarbage.Proof.SlhDsa.Fld
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

-- separate module: `WotsMain` builds on it; keeping the chains' blocks here keeps each module's proofs small.

/-!
# SLH-DSA on ARMv7: `wotsLeaves4`, the steps of the chains

As on AArch64 (`Proof/SlhDsa/AArch64/WotsChain.lean`): what the lanes of
`A` hold (`LaneA`): an address of the type `ty`, key pair `κ`, chain `c`,
hash `h`, and the message `M`, so that `thash4` computes `F`, or `PRF`
(`laneA_msg`); the blocks of a chain: the private key values (`prfLanes`),
the type `WOTS_HASH` (`hashType`), the hash addresses (`hashAdrs`) and the
masked capture of the signature (`capture`); and the 16 steps of a chain,
each a capture (`capCmp_ok`) and, but for the last (`stepLast_ok`, which
leaves `EndInv`), the hash addresses and an `F` (`hashAdrs_ok`, `step_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Wots4

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm
open VG.Proof.SlhDsa (fld)

variable {p : Params} {σ : State} {S sig : BitVec 32} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-- The temporaries of the blocks. -/
abbrev TMP : List Reg := [.r0, .r1, .r2, .r3, .r12, .lr]

theorem nt {g : Reg} (hg : g ∉ TMP) (r : Reg) (hr : r ∈ TMP := by decide) : g ≠ r := fun e => hg (e ▸ hr)

theorem br_tmp {g : Reg} (hg : g ∈ BR) : g ∉ TMP := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Bytes, split -/

theorem bytesAt_split (m : Mem) (S : BitVec 32) (a x y : Nat) :
    bytesAt m (at' S a) (x + y) = bytesAt m (at' S a) x ++ bytesAt m (at' S (a + x)) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, ofNat_add', Nat.add_assoc]

/-- A lane's `PK.seed`, address and message. -/
theorem lane_msg (m : Mem) (S : BitVec 32) (b n L : Nat) :
    bytesAt m (at' S b) (n + 32 + L) = bytesAt m (at' S b) n ++ (bytesAt m (at' S (b + n)) 16 ++
      (bytesAt m (at' S (b + n + 16)) 4 ++ (bytesAt m (at' S (b + n + 20)) 4 ++ (bytesAt m (at' S (b + n + 24)) 4 ++
        (bytesAt m (at' S (b + n + 28)) 4 ++ bytesAt m (at' S (b + n + 32)) L))))) := by
  rw [show n + 32 + L = n + (16 + (4 + (4 + (4 + (4 + L))))) by omega_using [], bytesAt_split, bytesAt_split,
    bytesAt_split, bytesAt_split, bytesAt_split, bytesAt_split]

/-! ## The lanes of `A` -/

/-- `l` bytes at `off` (from 16) after lane `k`'s `PK.seed` in `A`. -/
abbrev la (p : Params) (m : Mem) (S : BitVec 32) (k off l : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneA k + p.n + off)) l

/-- Lane `k` of `A`: the type `ty`, key pair `κ`, chain `c`, hash `h`, message `M`. -/
structure LaneA (p : Params) (m : Mem) (S : BitVec 32) (k ty κ c h : Nat) (M : List Byte) : Prop where
  f16 : la p m S k 16 4 = toByte ty 4
  f20 : la p m S k 20 4 = toByte κ 4
  f24 : la p m S k 24 4 = toByte c 4
  f28 : la p m S k 28 4 = toByte h 4
  msg : la p m S k 32 p.n = M

/-- A range of lane `k₂` that a change of a range of lane `k₁` leaves. -/
theorem la_keep (hz : Sz p) {m m' : Mem} {S : BitVec 32} {k₁ o₁ l₁ k₂ o₂ l₂ : Nat}
    (hf : Frame [⟨at' S (Layout.laneA k₁ + p.n + o₁), l₁⟩] m m') (hk₁ : k₁ < 4) (hk₂ : k₂ < 4)
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ p.n + 32)
    (h : k₁ ≠ k₂ ∨ o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) : la p m' S k₂ o₂ l₂ = la p m S k₂ o₂ l₂ := by
  have hn := hz.n32
  exact keepScr hf (by rw [laneA_eq, laneA_eq]; omega_using [h, hk₁, hk₂, h₁, h₁', h₂, h₂', hn])
    (by rw [laneA_eq]; omega_using [hk₁, h₁', hn]) (by rw [laneA_eq]; omega_using [hk₂, h₂', hn])

/-- The fields and message of lane `k`, after its `PK.seed` and `a16`. -/
abbrev laneR (p : Params) (S : BitVec 32) (k : Nat) : Region := ⟨at' S (Layout.laneA k + p.n + 16), p.n + 16⟩

theorem LaneA.keep (hz : Sz p) {m m' : Mem} {S : BitVec 32} {k k' ty κ c h : Nat} {M : List Byte}
    (hl : LaneA p m S k' ty κ c h M) (hf : Frame [laneR p S k] m m') (hk : k < 4) (hk' : k' < 4) (hne : k ≠ k') :
    LaneA p m' S k' ty κ c h M := by
  have hn := hz.n32
  have e : ∀ o l, 16 ≤ o → o + l ≤ p.n + 32 → la p m' S k' o l = la p m S k' o l := fun o l h₁ h₂ =>
    la_keep hz (o₁ := 16) hf hk hk' (by omega_using []) (by omega_using []) h₁ h₂ (Or.inl hne)
  exact ⟨by rw [e 16 4 (by omega_using []) (by omega_using [hn]), hl.f16],
    by rw [e 20 4 (by omega_using []) (by omega_using [hn]), hl.f20],
    by rw [e 24 4 (by omega_using []) (by omega_using [hn]), hl.f24],
    by rw [e 28 4 (by omega_using []) (by omega_using [hn]), hl.f28],
    by rw [e 32 p.n (by omega_using []) (by omega_using []), hl.msg]⟩

theorem laneR_tail (hz : Sz p) {k : Nat} (hk : k < 4) (S sig : BitVec 32) (kp : Nat) :
    ∃ R ∈ wch p S sig kp, Region.Sub (laneR p S k) R := by
  have hn := hz.n32
  exact ⟨_, tailA_mem k hk S sig kp, Offset.sub _ (by omega_using []) (by rw [strideA_eq]; omega_using [hn])⟩

/-- A range of lane `k` is in `laneR`. -/
theorem la_sub {S : BitVec 32} {k o l : Nat} (h₁ : 16 ≤ o) (h₂ : o + l ≤ p.n + 32) :
    Region.Sub ⟨at' S (Layout.laneA k + p.n + o), l⟩ (laneR p S k) :=
  Offset.sub _ (by omega_using [h₁]) (by omega_using [h₁, h₂])

theorem laneR_save (hz : Sz p) {k : Nat} (hk : k < 4) (S : BitVec 32) : Region.Disjoint (saveR S) (laneR p S k) := by
  have hn := hz.n32
  exact Entry.dscr (Or.inl (by rw [laneA_eq]; omega_using [])) (by decide) (by rw [laneA_eq]; omega_using [hk, hn])

/-- The message of lane `k` of `A` to `thash4`. -/
theorem laneA_msg {m : Mem} (henv : Env p m S pkSeed a16) {k ty κ c h : Nat} {M : List Byte} (hk : k < 4)
    (hl : LaneA p m S k ty κ c h M) :
    bytesAt m (at' S (Layout.laneA k)) (2 * p.n + 32) = pkSeed ++ fld a16 ty κ c h ++ M := by
  rw [show 2 * p.n + 32 = p.n + 32 + p.n by omega_using [], lane_msg, henv.seedA k hk, henv.adrsA k hk]
  obtain ⟨f16, f20, f24, f28, fm⟩ := hl
  simp only [la] at f16 f20 f24 f28 fm
  rw [f16, f20, f24, f28, fm]
  simp only [fld, List.append_assoc]

/-! ## The chains, in the specification -/

/-- The private key value. -/
theorem chainAt_zero (hz : Sz p) (h16 : a16.length = 16) (hpk : pkSeed.length = p.n) {κ : Nat} (hκ : κ < 2 ^ 32)
    (i : Nat) :
    wotsChainAt p skSeed pkSeed a16 κ i 0 = (famOf p).th pkSeed (pkSeed ++ fld a16 WOTS_PRF κ i 0 ++ skSeed) p.n := by
  simp only [wotsChainAt, chain, List.range_zero, List.foldl_nil]
  rw [VG.Proof.SlhDsa.wotsAdrs_fld h16, VG.Proof.SlhDsa.wotsSkAdrs_fld h16 _ _ _ _ hκ,
    VG.Proof.SlhDsa.setChainAddress_fld h16]
  exact (hz.fok.tw.prf _ _ _ hpk (VG.Proof.SlhDsa.fld_length h16 _ _ _ _)).symm

/-- A step of the chain: `F` with the hash address `j`. -/
theorem chainAt_succ (hz : Sz p) (h16 : a16.length = 16) (hpk : pkSeed.length = p.n) (κ i j : Nat) :
    wotsChainAt p skSeed pkSeed a16 κ i (j + 1) =
      (famOf p).th pkSeed (pkSeed ++ fld a16 WOTS_HASH κ i j ++ wotsChainAt p skSeed pkSeed a16 κ i j) p.n := by
  simp only [wotsChainAt, chain, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rw [VG.Proof.SlhDsa.wotsAdrs_fld h16, VG.Proof.SlhDsa.setChainAddress_fld h16,
    VG.Proof.SlhDsa.setHashAddress_fld h16]
  exact (hz.fok.tw.F _ _ _ hpk (VG.Proof.SlhDsa.fld_length h16 _ _ _ _)).symm

/-! ## Writes in a lane of `A`, with `Base` -/

/-- A field of lane `k` of `A`, written through `r4`. -/
theorem setA_args (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t : State} (hb : Base hE t)
    {k o : Nat} (hk : k < 4) (h₁ : 16 ≤ o) (h₂ : o ≤ 28) :
    Layout.laneA k + p.n + o < 4096 ∧ (t.gpr .r4).toNat + (Layout.laneA k + p.n + o) + 4 ≤ 2 ^ 32 ∧
      at' (t.gpr .r4) (Layout.laneA k + p.n + o) = at' S (Layout.laneA k + p.n + o) ∧
      InTail p (Layout.laneA k + p.n + o) := by
  have hn := hz.n32
  have hf := hE.scr_fit
  exact ⟨by rw [laneA_eq]; omega_using [hk, hn, h₂], by rw [hb.r4, laneA_eq]; omega_using [hk, hn, h₂, hf],
    by rw [hb.r4], tA_of hz hk h₁ h₂⟩

/-- A copy into lane `k`'s message, with `Base`. -/
theorem copyA_base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t : State} (hb : Base hE t)
    {k src : Nat} (hk : k < 4) (hsrc : src + p.n ≤ 4096)
    (hd : Region.Disjoint ⟨at' S (Layout.laneA k + p.n + 32), p.n⟩ ⟨at' S src, p.n⟩) {Q : State → Prop}
    (kk : ∀ t', Base hE t' → (∀ g, g ≠ .r12 → t'.gpr g = t.gpr g) →
      la p t'.mem S k 32 p.n = bytesAt t.mem (at' S src) p.n →
      Frame [⟨at' S (Layout.laneA k + p.n + 32), p.n⟩] t.mem t'.mem → Q t') :
    WP isa (.block (copyWords .r4 (Layout.laneA k + (L p).msgOff) .r4 src (p.n / 4))) t Q := by
  have hn := hz.n32
  have hf := hE.scr_fit
  have h4 := hz.n4
  have hdst : at' S (Layout.laneA k + (L p).msgOff) = at' S (Layout.laneA k + p.n + 32) := by
    simp only [Layout.msgOff, Nat.add_assoc]
  refine WP.mono (copyWords_ok (s := t) (by decide) (by decide) (by omega_using [hsrc, h4])
    (by simp only [Layout.msgOff]; rw [laneA_eq]; omega_using [h4, hn, hk]) ?_ ?_ ?_ ?_ ?_) fun t' c => ?_
  · rw [hb.r4]; omega_using [h4, hsrc, hf]
  · rw [hb.r4]; simp only [Layout.msgOff]; rw [laneA_eq]; omega_using [h4, hn, hk, hf]
  · rw [hb.r4, h4]; exact hE.inScr' hb.wr (by omega_using [hsrc])
  · rw [hb.r4, h4]; exact hE.inScr hb.wr (by rw [laneA_eq]; simp only [Layout.msgOff]; omega_using [hn, hk])
  · rw [hb.r4, h4]; show Region.Disjoint ⟨at' S _, _⟩ ⟨at' S _, _⟩; rw [hdst]; exact hd
  rw [hb.r4, h4] at c
  change CopyPost t t' (at' S _) (at' S _) _ at c
  rw [hdst] at c
  obtain ⟨R, hR, hs⟩ := laneR_tail hz hk S sig kp
  refine kk t' (hb.ofFrame c.keep.rd c.keep.wr c.keep.sp (fun g hg => c.gpr g (ne_of_mem hg (by decide))
      (ne_of_mem hg (by decide))) c.frame
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨R, hR, fun x hx => hs x (la_sub (by omega_using []) (by omega_using []) x hx)⟩)
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (laneR_save hz hk S).sub_right (la_sub (by omega_using []) (by omega_using []))))
    (fun g hg => c.gpr g hg hg) (bytesAt_ext fun q hq => c.bytes q hq) c.frame

/-- `S + o`, for `o` within `scratch`. -/
private theorem toNat_leaP {S : BitVec 32} {o : Nat} (h : S.toNat + o < 2 ^ 32) :
    (S + BitVec.ofNat 32 o).toNat = S.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 32 by omega_using [h]),
    Nat.mod_eq_of_lt h]

/-- An offset `d` from `S + o`. -/
private theorem at'_leaP {S : BitVec 32} {o : Nat} (h : S.toNat + o < 2 ^ 32) (d : Nat) :
    at' (S + BitVec.ofNat 32 o) d = at' S (o + d) := by
  rw [at', addr_at' h, at'_add]

/-- A field of the lane at `r0` (lane `k` of `A`). -/
theorem setP_args (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t : State}
    {k o : Nat} (hk : k < 4) (h₁ : 16 ≤ o) (h₂ : o ≤ 28) (hr0 : t.gpr .r0 = S + BitVec.ofNat 32 (Layout.laneA k)) :
    p.n + o < 4096 ∧ (t.gpr .r0).toNat + (p.n + o) + 4 ≤ 2 ^ 32 ∧
      at' (t.gpr .r0) (p.n + o) = at' S (Layout.laneA k + p.n + o) ∧ InTail p (Layout.laneA k + p.n + o) := by
  have hn := hz.n32
  have hf := hE.scr_fit
  have hS : S.toNat + Layout.laneA k < 2 ^ 32 := by rw [laneA_eq]; omega_using [hk, hf]
  refine ⟨by omega_using [hn, h₂], by rw [hr0, toNat_leaP hS, laneA_eq]; omega_using [hk, hn, h₂, hf], ?_,
    tA_of hz hk h₁ h₂⟩
  rw [hr0, at'_leaP hS, Nat.add_assoc]

/-- Lane `k` of `A` for `PRF`, at `r0`; then `r0` to lane `k + 1` and the
count `r1` less one. -/
theorem prfStep_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i : Nat} (hk : k < 4)
    (hi : i < 2 ^ 32) {t : State} (hb : Base hE t) (hr : t.gpr .r6 = BitVec.ofNat 32 i)
    (hr0 : t.gpr .r0 = S + BitVec.ofNat 32 (Layout.laneA k)) (hr1 : t.gpr .r1 = BitVec.ofNat 32 (4 - k)) :
    WP isa (.block (Wots.prfStep (L p))) t (fun t' => Base hE t' ∧ (∀ g ∉ TMP, t'.gpr g = t.gpr g) ∧
      la p t'.mem S k 16 4 = toByte WOTS_PRF 4 ∧ la p t'.mem S k 24 4 = toByte i 4 ∧
      la p t'.mem S k 28 4 = toByte 0 4 ∧ la p t'.mem S k 32 p.n = skSeed ∧
      la p t'.mem S k 20 4 = la p t.mem S k 20 4 ∧ Frame [laneR p S k] t.mem t'.mem ∧
      t'.gpr .r0 = S + BitVec.ofNat 32 (Layout.laneA (k + 1)) ∧ t'.gpr .r1 = BitVec.ofNat 32 (4 - (k + 1)) ∧
      t'.z = decide (k + 1 = 4)) := by
  have hn := hz.n32
  have hf := hE.scr_fit
  have h4 := hz.n4
  have hS : S.toNat + Layout.laneA k < 2 ^ 32 := by rw [laneA_eq]; omega_using [hk, hf]
  simp only [Wots.prfStep, List.append_assoc, Layout.adrsOff]
  obtain ⟨a₁, b₁, c₁, d₁⟩ := setP_args hE hz (t := t) hk (o := 16) (by decide) (by decide) hr0
  refine setField_base hE hb (by decide) a₁ b₁ c₁ d₁ (by decide) fun t₁ hb₁ g₁ y₁ f₁ => ?_
  have hv : (t₁.gpr .r6).toNat = i := by rw [g₁ _ (by decide), hr, toNat_small hi]
  have r0₁ : t₁.gpr .r0 = S + BitVec.ofNat 32 (Layout.laneA k) := by rw [g₁ _ (by decide), hr0]
  obtain ⟨a₂, b₂, c₂, d₂⟩ := setP_args hE hz (t := t₁) hk (o := 24) (by decide) (by decide) r0₁
  refine setFieldR_base hE hb₁ (by decide) a₂ b₂ c₂ d₂ fun t₂ hb₂ g₂ y₂ f₂ => ?_
  have r0₂ : t₂.gpr .r0 = S + BitVec.ofNat 32 (Layout.laneA k) := by rw [g₂ _ (by decide), r0₁]
  obtain ⟨a₃, b₃, c₃, d₃⟩ := setP_args hE hz (t := t₂) hk (o := 28) (by decide) (by decide) r0₂
  refine setField_base hE hb₂ (by decide) a₃ b₃ c₃ d₃ (by decide) fun t₃ hb₃ g₃ y₃ f₃ => ?_
  have r0₃ : t₃.gpr .r0 = S + BitVec.ofNat 32 (Layout.laneA k) := by rw [g₃ _ (by decide), r0₂]
  have r4₃ : t₃.gpr .r4 = S := by rw [g₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), hb.r4]
  have hdst : at' (t₃.gpr .r0) ((L p).msgOff) = at' S (Layout.laneA k + p.n + 32) := by
    rw [r0₃, at'_leaP hS]; simp only [Layout.msgOff, Nat.add_assoc]
  have hsrc : at' (t₃.gpr .r4) Layout.oSkSeed = at' S Layout.oSkSeed := by rw [r4₃]
  refine WP.block_append (WP.mono (copyWords_ok (s := t₃) (t := .r0) (sr := .r4) (d₁ := Layout.oSkSeed)
    (d₂ := (L p).msgOff) (w := p.n / 4) (by decide) (by decide) (by rw [oSkSeed_eq]; omega_using [h4, hn])
    (by simp only [Layout.msgOff]; omega_using [h4, hn]) (by rw [r4₃, oSkSeed_eq]; omega_using [h4, hn, hf])
    (by rw [r0₃, toNat_leaP hS, laneA_eq]; simp only [Layout.msgOff]; omega_using [h4, hn, hk, hf])
    (by rw [hsrc, h4]; exact hE.inScr' hb₃.wr (by rw [oSkSeed_eq]; omega_using [hn]))
    (by rw [hdst, h4]; exact hE.inScr hb₃.wr (by rw [laneA_eq]; omega_using [hn, hk]))
    (by rw [hdst, hsrc, h4]
        exact Entry.dscr (Or.inr (by rw [laneA_eq, oSkSeed_eq]; omega_using [hn])) (by rw [laneA_eq]; omega_using [hk, hn])
          (by rw [oSkSeed_eq]; omega_using [hn]))) fun t₄ c => ?_)
  rw [hdst, hsrc, h4] at c
  obtain ⟨R, hR, hs⟩ := laneR_tail hz hk S sig kp
  have hb₄ : Base hE t₄ := hb₃.ofFrame c.keep.rd c.keep.wr c.keep.sp (fun g hg => c.gpr g (ne_of_mem hg (by decide))
      (ne_of_mem hg (by decide))) c.frame
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨R, hR, fun x hx => hs x (la_sub (by omega_using []) (by omega_using []) x hx)⟩)
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (laneR_save hz hk S).sub_right (la_sub (by omega_using []) (by omega_using [])))
  have g₄ : ∀ g, g ≠ .r12 → t₄.gpr g = t₃.gpr g := fun g hg => c.gpr g hg hg
  have y₄ : la p t₄.mem S k 32 p.n = bytesAt t₃.mem (at' S Layout.oSkSeed) p.n := bytesAt_ext fun q hq => c.bytes q hq
  have f₄ := c.frame
  refine wp_addi (by decide) fun t₅ u₅ => wp_subs (eval_imm (by decide)) fun t₆ u₆ => WP.block_nil ?_
  have m₆ : t₆.mem = t₄.mem := by rw [u₆.fl.mem, u₅.mem]
  rw [hv] at y₂
  have K := fun {m m' : Mem} {o₁ l₁ o₂ l₂ : Nat} (hf : Frame [⟨at' S (Layout.laneA k + p.n + o₁), l₁⟩] m m')
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ p.n + 32)
    (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) => la_keep hz hf hk hk h₁ h₁' h₂ h₂' (Or.inr h)
  have g₆ : ∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r12 → t₆.gpr g = t.gpr g := fun g h0 h1 h12 => by
    rw [u₆.other _ h1, u₅.other _ h0, g₄ g h12, g₃ g h12, g₂ g h12, g₁ g h12]
  refine ⟨hb₄.regs m₆ (by rw [u₆.fl.rd, u₅.rd]) (by rw [u₆.fl.wr, u₅.wr]) (by rw [u₆.fl.sp, u₅.sp])
      (fun g hg => by rw [u₆.other _ (ne_of_mem hg (by decide)), u₅.other _ (ne_of_mem hg (by decide))]),
    fun g hg => g₆ g (nt hg .r0) (nt hg .r1) (nt hg .r12), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m₆, K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₂ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
    exact y₁
  · rw [m₆, K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
    exact y₂
  · rw [m₆, K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
    exact y₃
  · rw [m₆, y₄]; exact (hb₃.sk hz)
  · rw [m₆, K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₂ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₁ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
  · have s : ∀ {o l : Nat}, 16 ≤ o → o + l ≤ p.n + 32 → ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + o), l⟩ : Region)],
        ∃ R ∈ [laneR p S k], Region.Sub r R := fun h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, la_sub h₁ h₂⟩
    rw [m₆]
    exact (((f₁.sub (s (by omega_using []) (by omega_using [hn]))).trans (f₂.sub (s (by omega_using [])
      (by omega_using [hn])))).trans (f₃.sub (s (by omega_using []) (by omega_using [hn])))).trans
      (f₄.sub (s (by omega_using []) (by omega_using [])))
  · rw [u₆.other _ (by decide), u₅.gpr, g₄ _ (by decide), r0₃, BitVec.add_assoc, ← BitVec.ofNat_add,
      show Layout.laneA k + Layout.strideA = Layout.laneA (k + 1) by
        simp only [laneA_eq, show Layout.strideA = 128 from rfl]; omega_using []]
  · rw [u₆.gpr, u₅.other _ (by decide), g₄ _ (by decide), g₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), hr1]
    exact VG.Arm.ZeroLoop.count_pred hk
  · rw [u₆.fl.z, u₅.other _ (by decide), g₄ _ (by decide), g₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), hr1,
      VG.Arm.ZeroLoop.count_pred hk]
    exact VG.Arm.ZeroLoop.count_z (by decide) hk

/-! ## The capture -/

/-- Chain `i` of the signature. -/
abbrev sigC (p : Params) (m : Mem) (sig : BitVec 32) (i : Nat) : List Byte := bytesAt m (at' sig (i * p.n)) p.n

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    rwa [toNat_small ha, toNat_small hb] at this,
   fun h => by rw [h]⟩

/-- The value `captureLane` masks: zero exactly if `A = B` and `C = E`, and
below `2³¹`. -/
theorem mask_arg {A B C E : BitVec 32} (hA : A.toNat < 2 ^ 31) (hB : B.toNat < 2 ^ 31) (hC : C.toNat < 2 ^ 31)
    (hE : E.toNat < 2 ^ 31) :
    ((A ^^^ B) ||| (C ^^^ E)).toNat < 2 ^ 31 ∧ (((A ^^^ B) ||| (C ^^^ E)) = 0 ↔ (A = B ∧ C = E)) := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_or, BitVec.toNat_xor, BitVec.toNat_xor]
    exact Nat.or_lt_two_pow (Nat.xor_lt_two_pow hA hB) (Nat.xor_lt_two_pow hC hE)
  · show A ^^^ B ||| C ^^^ E = 0#32 ↔ _
    rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]

theorem lenN {i : Nat} (hi : i < p.len) : i * p.n + p.n ≤ p.len * p.n := by
  have := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.len by omega_using [hi]); rwa [Nat.add_mul, Nat.one_mul] at this

/-- The address of chain `i` of the signature, as the capture computes it. -/
theorem sig_at (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i : Nat} (hi : i < p.len) :
    at' (BitVec.ofNat 32 (i * p.n) + sig) 0 = at' sig (i * p.n) ∧
      (BitVec.ofNat 32 (i * p.n) + sig).toNat = sig.toNat + i * p.n := by
  have hf := hE.sig_fit
  have hl := lenN hi
  have h16 := hz.n16
  have h : sig.toNat + i * p.n < 2 ^ 32 := by omega_using [hf, hl, h16]
  rw [BitVec.add_comm, at'_reg 0 h, Nat.add_zero, toNat_reg h]
  exact ⟨rfl, rfl⟩

/-- The Z flag of `cmp` of small numbers. -/
theorem z_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
  rw [sub_beq_zero]
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne.mpr fun e => h ((ofNat_eq_iff ha hb).mp e)]

theorem capC_le (hz : Sz p) : Wots.capC (L p) + 4 ≤ 26 := by
  have hn := hz.n32; simp only [Wots.capC, Layout.msgOff, laneA_eq]; omega_using [hn]

/-- Lane `k`'s value is at `capC·128 + (laneA 0 + msgOff) % 128 + 128 k`. -/
theorem capC_lane (hz : Sz p) (k : Nat) :
    (Layout.laneA k + (L p).msgOff) / 128 = Wots.capC (L p) + k := by
  have hn := hz.n32; have h16 := hz.n16
  simp only [Wots.capC, Layout.msgOff, laneA_eq]; omega_using [hn, h16]

theorem capStep_eq (L : Layout) : Wots.capStep L =
    ([.dp .add .r2 .r2 (.reg .r5), .dp .sub .r2 .r2 (.imm (BitVec.ofNat 32 (Wots.capC L))),
      .dp .eor .r2 .r2 (.reg .r8), .dp .orr .r2 .r2 (.reg .r0)] : List Instr) ++ maskZero .r2 ++
      ((List.range (L.n / 4)).flatMap (fun w => selWord .r1 .lr .r3 .r2 (4 * w) (4 * w)) ++
      ([.dp .add .lr .lr (.imm (BitVec.ofNat 32 Layout.strideA)), .dp .sub .r2 .lr (.reg .r4),
        .mov .r2 (.shifted .r2 .lsr 7), .cmp .r2 (.imm (BitVec.ofNat 32 (Wots.capC L + 4)))] : List Instr)) :=
  rfl

/-- A step of the capture: lane `k`'s value (at `lr`) XORed into chain `i`
of the signature (at `r1`) under the mask; then `lr` and `r2` to lane `k + 1`. -/
theorem capStep_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i j : Nat} {D : BitVec 32}
    (hk : k < 4) (hi : i < p.len) (hj : j < 2 ^ 31) (hD : D.toNat < 2 ^ 31) {t : State} (hb : Base hE t)
    (hdx : t.gpr .r0 = BitVec.ofNat 32 j ^^^ D) (hsi : t.gpr .r1 = BitVec.ofNat 32 (i * p.n) + sig)
    (hlr : t.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA k + (L p).msgOff))
    (hr2 : t.gpr .r2 = BitVec.ofNat 32 (Wots.capC (L p) + k)) :
    WP isa (.block (Wots.capStep (L p))) t (fun t' => Base hE t' ∧
      (∀ g, g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → g ≠ .lr → t'.gpr g = t.gpr g) ∧
      t'.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA (k + 1) + (L p).msgOff) ∧
      t'.gpr .r2 = BitVec.ofNat 32 (Wots.capC (L p) + (k + 1)) ∧ t'.z = decide (k + 1 = 4) ∧
      sigC p t'.mem sig i = (if kp + k = idx ∧ j = D.toNat then la p t.mem S k 32 p.n else sigC p t.mem sig i) ∧
      Frame [⟨at' sig (i * p.n), p.n⟩] t.mem t'.mem) := by
  have hn := hz.n32
  have hkp := hE.kp_lt hz
  have h4 := hz.n4
  have hf := hE.scr_fit
  have hlen := lenN hi
  have hc := capC_le hz
  obtain ⟨hsa, hsn⟩ := sig_at hE hz hi
  have hlo : Layout.laneA k + (L p).msgOff + p.n ≤ 4096 := by
    simp only [Layout.msgOff]; rw [laneA_eq]; omega_using [hn, hk]
  have hS : S.toNat + (Layout.laneA k + (L p).msgOff) < 2 ^ 32 := by omega_using [hf, hlo]
  rw [capStep_eq]
  simp only [List.cons_append, List.append_assoc]
  refine wp_dp (eval_reg _ _) fun t₁ u₁ =>
    wp_dp (op := .sub) (eval_imm (enc_small (by omega_using [hc]))) fun t₂ u₂ =>
    wp_dp (eval_reg _ _) fun t₃ u₃ => wp_dp (eval_reg _ _) fun t₄ u₄ => ?_
  have hx : t₄.gpr .r2 = (BitVec.ofNat 32 (kp + k) ^^^ BitVec.ofNat 32 idx) ||| (BitVec.ofNat 32 j ^^^ D) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, u₁.gpr, u₃.other .r0 (by decide), u₂.other .r0 (by decide), u₁.other .r0 (by decide),
      u₂.other .r8 (by decide), u₁.other .r8 (by decide), hb.r5, hb.r8, hdx, hr2]
    simp only [dpAp]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega_using [hkp, hk, hc]
  have hlt31 : ∀ {a : Nat}, a < 2 ^ 31 → (BitVec.ofNat 32 a).toNat < 2 ^ 31 := fun h => by
    rw [toNat_small (by omega_using [h])]; exact h
  obtain ⟨hx31, hx0⟩ := mask_arg (hlt31 (show kp + k < 2 ^ 31 by omega_using [hkp, hk])) (hlt31 hE.idx31)
    (hlt31 hj) hD
  refine maskZero_ok (by rw [hx]; exact hx31) fun t₅ u₅ => ?_
  have hg : ∀ g, g ≠ .r2 → t₅.gpr g = t.gpr g := fun g h₁ => by
    rw [u₅.other _ h₁, u₄.other _ h₁, u₃.other _ h₁, u₂.other _ h₁, u₁.other _ h₁]
  have hm₅ : t₅.mem = t.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hb₅ : Base hE t₅ := hb.regs hm₅ (by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd])
    (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) (by rw [u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp])
    fun g h' => hg g (ne_of_mem h' (by decide))
  let P := kp + k = idx ∧ j = D.toNat
  have hmask : t₅.gpr .r2 = if decide P then BitVec.allOnes 32 else 0 := by
    rw [u₅.gpr, hx]
    have e : (BitVec.ofNat 32 (kp + k) = BitVec.ofNat 32 idx ∧ BitVec.ofNat 32 j = D) ↔ P := by
      rw [ofNat_eq_iff (by omega_using [hkp, hk]) (by have := hE.idx31; omega_using [this])]
      refine and_congr Iff.rfl ⟨fun h => by rw [← h, toNat_small (by omega_using [hj])],
        fun h => by rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    by_cases c : P
    · rw [ite_eq_left (hx0.mpr (e.mpr c)), decide_eq_true c]; rfl
    · rw [ite_eq_right (fun h => c (e.mp (hx0.mp h))), decide_eq_false c]; rfl
  have hsi₅ : t₅.gpr .r1 = BitVec.ofNat 32 (i * p.n) + sig := by rw [hg _ (by decide), hsi]
  have hlr₅ : t₅.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA k + (L p).msgOff) := by rw [hg _ (by decide), hlr]
  have hsrc : at' (t₅.gpr .lr) 0 = at' S (Layout.laneA k + p.n + 32) := by
    rw [hlr₅, at'_leaP hS]; exact congrArg (at' S) (by simp only [Layout.msgOff]; omega_using [])
  refine WP.block_append (WP.mono (selWords_ok (s := t₅) (dst := .r1) (src := .lr) (tx := .r3) (m := .r2)
    (d₁ := 0) (d₂ := 0) (W := p.n / 4) (o₁ := fun w => 4 * w) (o₂ := fun w => 4 * w) (by decide) hmask
    (fun w => (Nat.zero_add _).symm)
    (fun w => (Nat.zero_add _).symm) (by omega_using [h4, hn]) (by omega_using [h4, hn])
    (by rw [hlr₅, toNat_leaP hS]; omega_using [h4, hf, hlo])
    (by rw [hsi₅, hsn]; have := hE.sig_fit; omega_using [h4, this, hlen]) ?_ ?_ ?_) fun t₆ c => ?_)
  · rw [hsrc, h4]
    exact hE.inScr' hb₅.wr (by rw [laneA_eq]; omega_using [hn, hk])
  · rw [hsi₅, h4, hsa]
    exact hE.inSig hb₅.wr hlen (by have := hz.n16; omega_using [this])
  · rw [hsi₅, hsrc, h4, hsa]
    exact hE.dsig (o := i * p.n) (l := p.n) (a := Layout.laneA k + p.n + 32) (m := p.n) hlen
      (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])
  rw [hsi₅, hsrc, h4, hsa] at c
  have hb₆ : Base hE t₆ := hb₅.ofFrame c.keep.rd c.keep.wr c.keep.sp (fun g hg' => by
      rw [c.gpr g (ne_of_mem hg' (by decide)) (ne_of_mem hg' (by decide))])
      c.frame (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨⟨State.addr sig, p.len * p.n⟩, sig_mem S sig kp, Offset.sub_base _ hlen⟩)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hE.dsig (o := i * p.n) (l := p.n) (a := 1024) (m := 28) hlen
          (by rw [oSigTmp_eq]; decide)).symm)
  have hg₆ : ∀ g, g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → t₆.gpr g = t.gpr g := fun g h₁ h₂ h₃ => by
    rw [c.gpr g h₃ h₂, hg g h₁]
  have hsig₆ : sigC p t₆.mem sig i = (if P then la p t.mem S k 32 p.n else sigC p t.mem sig i) := by
    by_cases hcP : P
    · rw [ite_eq_left hcP]
      exact bytesAt_ext fun q hq => by rw [c.bytes q hq, decide_eq_true hcP, ite_eq_left rfl, hm₅]
    · rw [ite_eq_right hcP]
      exact bytesAt_ext fun q hq => by rw [c.bytes q hq, decide_eq_false hcP, hm₅]; rfl
  have hl₆ : t₆.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA k + (L p).msgOff) := by
    rw [hg₆ _ (by decide) (by decide) (by decide), hlr]
  have h4₆ : t₆.gpr .r4 = S := by rw [hg₆ _ (by decide) (by decide) (by decide), hb.r4]
  refine wp_addi (by decide) fun t₇ u₇ => wp_dp (eval_reg _ _) fun t₈ u₈ =>
    wp_mov (eval_lsr (by decide)) fun t₉ u₉ => wp_cmpi (enc_small (by omega_using [hc])) fun t₁₀ g₁₀ f₁₀ =>
    WP.block_nil ?_
  have hlr₇ : t₇.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA (k + 1) + (L p).msgOff) := by
    rw [u₇.gpr, hl₆, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    simp only [laneA_eq, show Layout.strideA = 128 from rfl]; omega_using []
  have hr2₉ : t₉.gpr .r2 = BitVec.ofNat 32 (Wots.capC (L p) + (k + 1)) := by
    rw [u₉.gpr, u₈.gpr, u₇.other .r4 (by decide), h4₆]
    simp only [dpAp]
    rw [hlr₇, BitVec.add_comm, BitVec.add_sub_cancel]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by rw [laneA_eq]; simp only [Layout.msgOff]; omega_using [hn, hk]), ← capC_lane hz,
      Nat.mod_eq_of_lt (by rw [laneA_eq]; simp only [Layout.msgOff]; omega_using [hn, hk])]
  have hm₁₀ : t₁₀.mem = t₆.mem := by rw [f₁₀.mem, u₉.mem, u₈.mem, u₇.mem]
  have hg₁₀ : ∀ g, g ≠ .r2 → g ≠ .lr → t₁₀.gpr g = t₆.gpr g := fun g h₁ h₂ => by
    rw [g₁₀, u₉.other _ h₁, u₈.other _ h₁, u₇.other _ h₂]
  refine ⟨hb₆.regs hm₁₀ (by rw [f₁₀.rd, u₉.rd, u₈.rd, u₇.rd]) (by rw [f₁₀.wr, u₉.wr, u₈.wr, u₇.wr])
      (by rw [f₁₀.sp, u₉.sp, u₈.sp, u₇.sp]) fun g h' => hg₁₀ g (ne_of_mem h' (by decide)) (ne_of_mem h' (by decide)),
    fun g h₂ h₃ h₁₂ hl => by rw [hg₁₀ g h₂ hl, hg₆ g h₂ h₃ h₁₂],
    by rw [g₁₀, u₉.other _ (by decide), u₈.other _ (by decide), hlr₇], by rw [g₁₀, hr2₉], ?_,
    by rw [hm₁₀]; exact hsig₆, by rw [hm₁₀, ← hm₅]; exact c.frame⟩
  rw [f₁₀.z, hr2₉, z_eq (by omega_using [hc, hk]) (by omega_using [hc])]
  exact decide_eq_decide.mpr ⟨fun h => by omega_using [h], fun h => by omega_using [h]⟩

/-- The value chain `i` of lane `k` holds after `j` steps. -/
abbrev cv (p : Params) (skSeed pkSeed a16 : List Byte) (kp k i j : Nat) : List Byte :=
  wotsChainAt p skSeed pkSeed a16 (kp + k) i j

/-- Whether the signature's key pair is one of the four. -/
abbrev InR (kp idx : Nat) : Prop := kp ≤ idx ∧ idx < kp + 4

/-- Before step `K` of the capture: lanes below `K` captured. -/
structure CapL (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t₆ : State) (m : Mem) (i j : Nat) (D : BitVec 32)
    (K : Nat) (u : State) : Prop where
  base : Base hE u
  gpr : ∀ g, g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → g ≠ .lr → u.gpr g = t₆.gpr g
  lanes : ∀ k < 4, la p u.mem S k 32 p.n = la p m S k 32 p.n
  sg : sigC p u.mem sig i = (if ∃ k < K, kp + k = idx ∧ j = D.toNat then wotsChainAt p skSeed pkSeed a16 idx i j
    else sigC p m sig i)
  frame : Frame [⟨at' sig (i * p.n), p.n⟩] m u.mem
  lr : u.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA K + (L p).msgOff)
  r2 : u.gpr .r2 = BitVec.ofNat 32 (Wots.capC (L p) + K)

/-- The capture at step `j` of chain `i`: the signature's chain `i` gets
lane `k`'s value if `kp + k = idx` and `j` is digit `i`. -/
theorem capture_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i j : Nat} (hi : i < p.len)
    (hj : j < 16) {t : State} (hb : Base hE t) (hr6 : t.gpr .r6 = BitVec.ofNat 32 i)
    (hr7 : t.gpr .r7 = BitVec.ofNat 32 j) (hl : ∀ k < 4, la p t.mem S k 32 p.n = cv p skSeed pkSeed a16 kp k i j) :
    WP isa (.seq (.block (Wots.capPre (L p))) (.loop (.block (Wots.capStep (L p))) .ne)) t (fun t' => Base hE t' ∧
      (∀ g ∉ TMP, t'.gpr g = t.gpr g) ∧
      sigC p t'.mem sig i = (if InR kp idx ∧ j = digitAt σ.mem S i then
        wotsChainAt p skSeed pkSeed a16 idx i j else sigC p t.mem sig i) ∧
      Frame [⟨at' sig (i * p.n), p.n⟩] t.mem t'.mem) := by
  have hn := hz.n32
  have hlen := lenN hi
  have hdig := hE.dig i hi
  have hf := hE.scr_fit
  have hl35 := hz.len
  have hc := capC_le hz
  have hlt : Layout.oDigits + i + 1 ≤ 4096 := by rw [oDigits_eq]; omega_using [hi, hl35, hn]
  unfold Wots.capPre
  simp only [mov, List.cons_append, List.nil_append, List.append_assoc]
  refine WP.seq ?_
  refine wp_dp (eval_reg _ _) fun t₁ u₁ => ?_
  have h12 : t₁.gpr .r12 = S + BitVec.ofNat 32 i := by rw [u₁.gpr, hb.r4, hr6]; rfl
  have e12 : State.addr (t₁.gpr .r12 + BitVec.ofNat 32 Layout.oDigits) = at' S (Layout.oDigits + i) := by
    rw [h12, BitVec.add_assoc, ← BitVec.ofNat_add, addr_add (by omega_using [hf, hlt]), Nat.add_comm]
  refine wp_ldrb (by rw [oDigits_eq]; decide) e12 (by rw [u₁.rd, u₁.wr]; exact hE.inScr' hb.wr (by omega_using [hlt]))
    fun t₂ u₂ => wp_dp (eval_reg _ _) fun t₃ u₃ => wp_movr fun t₄ u₄ => ?_
  let D : BitVec 32 := (σ.mem (at' S (Layout.oDigits + i))).setWidth 32
  have hD : D.toNat = digitAt σ.mem S i := by
    simp only [D, digitAt, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))
  have hg₄ : ∀ g, g ≠ .r12 → g ≠ .r0 → g ≠ .r1 → t₄.gpr g = t.gpr g := fun g h₁ h₂ h₃ => by
    rw [u₄.other _ h₃, u₃.other _ h₂, u₂.other _ h₁, u₁.other _ h₁]
  have hdx : t₄.gpr .r0 = BitVec.ofNat 32 j ^^^ D := by
    rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hr7, u₁.mem,
      hb.digit hz hi]
    rfl
  have hi1 : (t₄.gpr .r1).toNat = i := by
    rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hr6,
      toNat_small (by omega_using [hi, hl35, hn])]
  refine mulN_ok hz.nv (r := .r1) fun t₅ u₅ => wp_dp (eval_reg _ _) fun t₆ u₆ => ?_
  refine lea_ok (d := .lr) (b := .r4) (.inl (by decide)) fun t₇ u₇ => wp_mov (eval_imm (enc_small (by omega_using [hc])))
    fun t₈ u₈ => WP.block_nil ?_
  have hm₈ : t₈.mem = t.mem := by rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hg₈ : ∀ g ∉ TMP, g ≠ .lr → t₈.gpr g = t.gpr g := fun g hg hl => by
    rw [u₈.other _ (nt hg .r2), u₇.other _ hl, u₆.other _ (nt hg .r1), u₅.other _ (nt hg .r1),
      hg₄ _ (nt hg .r12) (nt hg .r0) (nt hg .r1)]
  have hb₈ : Base hE t₈ := hb.regs hm₈ (by rw [u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd])
    (by rw [u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp])
    fun g h' => hg₈ g (br_tmp h') (ne_of_mem h' (by decide))
  have hsi : t₈.gpr .r1 = BitVec.ofNat 32 (i * p.n) + sig := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other .r9 (by decide), u₅.gpr, hi1,
      hg₄ _ (by decide) (by decide) (by decide), hb.r9]
    simp only [dpAp]
  have hdx₈ : t₈.gpr .r0 = BitVec.ofNat 32 j ^^^ D := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), hdx]
  have hlr₈ : t₈.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA 0 + (L p).msgOff) := by
    rw [u₈.other _ (by decide), u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide),
      hg₄ _ (by decide) (by decide) (by decide), hb.r4]
  have hD31 : D.toNat < 2 ^ 31 := by rw [hD]; omega_using [hdig]
  have fin : ∀ u, CapL hE t₈ t.mem i j D 4 u → Base hE u ∧ (∀ g ∉ TMP, u.gpr g = t.gpr g) ∧
      sigC p u.mem sig i = (if InR kp idx ∧ j = digitAt σ.mem S i then
        wotsChainAt p skSeed pkSeed a16 idx i j else sigC p t.mem sig i) ∧
      Frame [⟨at' sig (i * p.n), p.n⟩] t.mem u.mem := fun u hu => by
    refine ⟨hu.base, fun g hg => by
      rw [hu.gpr g (nt hg .r2) (nt hg .r3) (nt hg .r12) (nt hg .lr), hg₈ g hg (nt hg .lr)], ?_, hu.frame⟩
    rw [hu.sg]
    have e : (∃ k < 4, kp + k = idx ∧ j = D.toNat) ↔ (InR kp idx ∧ j = digitAt σ.mem S i) := by
      rw [hD]
      exact ⟨fun ⟨k, hk, h₁, h₂⟩ => ⟨⟨by omega_using [h₁], by omega_using [h₁, hk]⟩, h₂⟩,
        fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨idx - kp, by omega_using [h₁, h₂], by omega_using [h₁], h₃⟩⟩
    simp only [e]
  refine WP.loop (M := isa) (fun m u => ∃ K, K < 4 ∧ m = 4 - K ∧ CapL hE t₈ t.mem i j D K u) ?_ 4 t₈
    ⟨0, by decide, rfl, ⟨hb₈, fun _ _ _ _ _ => rfl, fun k _ => by rw [hm₈], by
      rw [ite_eq_right (fun ⟨k, hk, _⟩ => absurd hk (by omega_using [])), hm₈],
      by rw [hm₈]; exact Frame.refl _ _, hlr₈, by rw [u₈.gpr]; rfl⟩⟩
  rintro m u ⟨K, hK, rfl, hu⟩
  refine WP.mono (capStep_ok hE hz (D := D) (i := i) (j := j) hK hi (by omega_using [hj]) hD31 hu.base
    (by rw [hu.gpr _ (by decide) (by decide) (by decide) (by decide), hdx₈])
    (by rw [hu.gpr _ (by decide) (by decide) (by decide) (by decide), hsi]) hu.lr hu.r2) fun u' hu' => ?_
  obtain ⟨hb', hg', hlr', hr2', hz', hs', hf'⟩ := hu'
  have hkeep : ∀ k < 4, la p u'.mem S k 32 p.n = la p u.mem S k 32 p.n := fun k hk =>
    bytesAt_frame hf' (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hE.dsig (o := i * p.n) (l := p.n) (a := Layout.laneA k + p.n + 32) (m := p.n) hlen
        (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])).symm) (by omega_using [hn])
  have L' : CapL hE t₈ t.mem i j D (K + 1) u' := by
    refine ⟨hb', fun g h₁ h₂ h₃ h₄ => by rw [hg' g h₁ h₂ h₃ h₄, hu.gpr g h₁ h₂ h₃ h₄],
      fun k hk => by rw [hkeep k hk, hu.lanes k hk], ?_, hu.frame.trans hf', hlr', hr2'⟩
    rw [hs']
    by_cases c : kp + K = idx ∧ j = D.toNat
    · rw [ite_eq_left c, ite_eq_left ⟨K, by omega_using [], c⟩, hu.lanes K hK, hl K hK, cv, c.1]
    · rw [ite_eq_right c, hu.sg]
      have e : (∃ k < K + 1, kp + k = idx ∧ j = D.toNat) ↔ (∃ k < K, kp + k = idx ∧ j = D.toNat) :=
        ⟨fun ⟨k, hk, h⟩ => ⟨k, by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
          · exact h'
          · subst h'; exact absurd h c, h⟩, fun ⟨k, hk, h⟩ => ⟨k, by omega_using [hk], h⟩⟩
      simp only [e]
  by_cases e : K + 1 = 4
  · exact .inl ⟨by show some (!u'.z) = some false; rw [hz', decide_eq_true e]; rfl, fin u' (by rw [e] at L'; exact L')⟩
  · exact .inr ⟨by show some (!u'.z) = some true; rw [hz', decide_eq_false e]; rfl, 4 - (K + 1),
      by omega_using [hK], K + 1, by omega_using [hK, e], rfl, L'⟩

/-! ## What a chain changes -/

/-- What a chain changes, but the lanes of `B`. -/
def AZ (p : Params) (S sig : BitVec 32) (i : Nat) : List Region :=
  (List.range 4).map (laneR p S) ++ [⟨State.addr S, workUsed⟩, ⟨at' sig (i * p.n), p.n⟩]

theorem laneR_AZ {k : Nat} (hk : k < 4) (S sig : BitVec 32) (i : Nat) : laneR p S k ∈ AZ p S sig i := by
  simp only [AZ, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl ⟨k, hk, rfl⟩

theorem frame_AZ {rs : List Region} {m m' : Mem} {S sig : BitVec 32} {i : Nat} (hf : Frame rs m m')
    (hs : ∀ r ∈ rs, ∃ R ∈ AZ p S sig i, Region.Sub r R) : Frame (AZ p S sig i) m m' := hf.sub hs

theorem sub_AZ_lanes {S sig : BitVec 32} {i : Nat} :
    ∀ r ∈ (List.range 4).map (laneR p S), ∃ R ∈ AZ p S sig i, Region.Sub r R := by
  intro r hr
  exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩

theorem sub_AZ_sig {S sig : BitVec 32} {i : Nat} :
    ∀ r ∈ [(⟨at' sig (i * p.n), p.n⟩ : Region)], ∃ R ∈ AZ p S sig i, Region.Sub r R := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, by simp [AZ], fun _ h => h⟩

/-- `thash4` on `A` changes only `AZ`. -/
theorem sub_AZ_t4 (hz : Sz p) {S sig : BitVec 32} {i : Nat} :
    ∀ r ∈ t4ch p.n S 2752 128, ∃ R ∈ AZ p S sig i, Region.Sub r R := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl
  · exact ⟨_, laneR_AZ hj S sig i, Offset.sub _ (by rw [laneA_eq]; omega_using []) (by rw [laneA_eq]; omega_using [])⟩
  · exact ⟨_, by simp [AZ], fun _ h => h⟩

/-- A range of the lanes of `B` is apart from `AZ`. -/
theorem B_AZ (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {a l i : Nat} (h₁ : 3264 ≤ a)
    (h₂ : a + l ≤ 12096) (hi : i < p.len) : ∀ r ∈ AZ p S sig i, Region.Disjoint ⟨at' S a, l⟩ r := by
  have hn := hz.n32
  have hlen := lenN hi
  intro r hr
  simp only [AZ, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl
  · exact Entry.dscr (Or.inr (by rw [laneA_eq]; omega_using [hk, hn, h₁])) (by omega_using [h₂])
      (by rw [laneA_eq]; omega_using [hk, hn])
  · exact Offset.disjoint_base _ (by simp only [workUsed]; omega_using [h₁]) (by omega_using [h₂])
  · exact (hE.dsig (o := i * p.n) (l := p.n) hlen (by rw [oSigTmp_eq]; omega_using [h₂])).symm

/-- Another chain of the signature is apart from `AZ`. -/
theorem sig_AZ (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i i' : Nat} (hi : i < p.len)
    (hi' : i' < p.len) (hne : i' ≠ i) :
    ∀ r ∈ AZ p S sig i, Region.Disjoint ⟨at' sig (i' * p.n), p.n⟩ r := by
  have hn := hz.n32
  intro r hr
  simp only [AZ, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl
  · exact hE.dsig (lenN hi') (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])
  · exact (hE.reg.out_scr.sub_left (Offset.sub_base _ (lenN hi'))).sub_right
      (Region.sub_prefix (by rw [oSigTmp_eq]; decide))
  · have hc : i' * p.n + p.n ≤ i * p.n ∨ i * p.n + p.n ≤ i' * p.n := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · left; have := Nat.mul_le_mul_right p.n (show i' + 1 ≤ i by omega_using [h])
        rwa [Nat.add_mul, Nat.one_mul] at this
      · right; have := Nat.mul_le_mul_right p.n (show i + 1 ≤ i' by omega_using [h])
        rwa [Nat.add_mul, Nat.one_mul] at this
    have hf := hE.sig_fit
    exact Offset.disjoint _ hc (by have := lenN hi'; omega_using [this, hf]) (by have := lenN hi; omega_using [this, hf])

/-! ## Updates of a lane's address -/

theorem LaneA.set16 (hz : Sz p) {m m' : Mem} {S : BitVec 32} {k ty κ c h ty' : Nat} {M : List Byte} (hk : k < 4)
    (hl : LaneA p m S k ty κ c h M) (hf : Frame [⟨at' S (Layout.laneA k + p.n + 16), 4⟩] m m')
    (hv : la p m' S k 16 4 = toByte ty' 4) : LaneA p m' S k ty' κ c h M := by
  have hn := hz.n32
  have K := fun {o₂ l₂ : Nat} (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ p.n + 32) (h : 16 + 4 ≤ o₂) =>
    la_keep hz (o₁ := 16) (l₁ := 4) (o₂ := o₂) (l₂ := l₂) hf hk hk (by omega_using []) (by omega_using [])
      h₂ h₂' (Or.inr (Or.inl h))
  exact ⟨hv, by rw [K (by omega_using []) (by omega_using [hn]) (by omega_using []), hl.f20],
    by rw [K (by omega_using []) (by omega_using [hn]) (by omega_using []), hl.f24],
    by rw [K (by omega_using []) (by omega_using [hn]) (by omega_using []), hl.f28],
    by rw [K (by omega_using []) (by omega_using []) (by omega_using []), hl.msg]⟩

theorem LaneA.set28 (hz : Sz p) {m m' : Mem} {S : BitVec 32} {k ty κ c h h' : Nat} {M : List Byte} (hk : k < 4)
    (hl : LaneA p m S k ty κ c h M) (hf : Frame [⟨at' S (Layout.laneA k + p.n + 28), 4⟩] m m')
    (hv : la p m' S k 28 4 = toByte h' 4) : LaneA p m' S k ty κ c h' M := by
  have hn := hz.n32
  have K := fun {o₂ l₂ : Nat} (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ p.n + 32) (h : 28 + 4 ≤ o₂ ∨ o₂ + l₂ ≤ 28) =>
    la_keep hz (o₁ := 28) (l₁ := 4) (o₂ := o₂) (l₂ := l₂) hf hk hk (by omega_using []) (by omega_using [hn])
      h₂ h₂' (Or.inr h)
  exact ⟨by rw [K (by omega_using []) (by omega_using [hn]) (Or.inr (by omega_using [])), hl.f16],
    by rw [K (by omega_using []) (by omega_using [hn]) (Or.inr (by omega_using [])), hl.f20],
    by rw [K (by omega_using []) (by omega_using [hn]) (Or.inr (by omega_using [])), hl.f24], hv,
    by rw [K (by omega_using []) (by omega_using []) (Or.inl (by omega_using [])), hl.msg]⟩

/-- A frame within lane `k` keeps the other lanes. -/
theorem LaneA.keep' (hz : Sz p) {m m' : Mem} {S : BitVec 32} {k k' ty κ c h o l : Nat} {M : List Byte}
    (hl : LaneA p m S k' ty κ c h M) (hf : Frame [⟨at' S (Layout.laneA k + p.n + o), l⟩] m m') (hk : k < 4)
    (hk' : k' < 4) (hne : k ≠ k') (h₁ : 16 ≤ o) (h₂ : o + l ≤ p.n + 32) : LaneA p m' S k' ty κ c h M :=
  hl.keep hz (hf.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, la_sub h₁ h₂⟩) hk hk' hne

/-- `thash4` on `A` leaves the addresses of the lanes. -/
theorem t4_fields (hz : Sz p) {m m' : Mem} (hf : Frame (t4ch p.n S 2752 128) m m') {k o : Nat} (hk : k < 4)
    (h₁ : 16 ≤ o) (h₂ : o ≤ 28) : la p m' S k o 4 = la p m S k o 4 := by
  have hn := hz.n32
  refine bytesAt_frame hf (fun r hr => ?_) (by decide)
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl
  · refine Entry.dscr ?_ (by rw [laneA_eq]; omega_using [hk, hn, h₂]) (by omega_using [hj, hn])
    rw [laneA_eq]
    rcases Nat.lt_or_ge j k with h | h
    · right; omega_using [h, h₁, hn]
    · rcases Nat.lt_or_ge k j with h' | h'
      · left; omega_using [h', h₂, hn]
      · left; have : j = k := by omega_using [h, h']
        subst this; omega_using [h₂]
  · exact Offset.disjoint_base _ (by rw [laneA_eq]; simp only [workUsed]; omega_using [])
      (by rw [laneA_eq]; omega_using [hk, hn, h₂])

/-- The signature's chains are apart from the lanes of `A` and from what `thash4` changes. -/
theorem sig_lanes (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {m m' : Mem} {i : Nat}
    (hi : i < p.len) (hf : Frame ((List.range 4).map (laneR p S)) m m') : sigC p m' sig i = sigC p m sig i := by
  have hn := hz.n32
  refine bytesAt_frame hf (fun r hr => ?_) (by omega_using [hn])
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  exact hE.dsig (lenN hi) (by rw [laneA_eq, oSigTmp_eq]; have := List.mem_range.mp hk; omega_using [this, hn])

theorem sig_t4 (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p)
    {o st : Nat} (hlo : Lanes o st) {m m' : Mem} {i : Nat} (hi : i < p.len)
    (hf : Frame (t4ch p.n S o st) m m') : sigC p m' sig i = sigC p m sig i := by
  have hn := hz.n32
  refine bytesAt_frame hf (fun r hr => ?_) (by omega_using [hn])
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl
  · exact hE.dsig (lenN hi) (by rw [oSigTmp_eq]; rcases hlo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega_using [hj, hn])
  · exact (hE.reg.out_scr.sub_left (Offset.sub_base _ (lenN hi))).sub_right
      (Region.sub_prefix (by rw [oSigTmp_eq]; decide))

/-! ## The head of a chain -/

/-- Before step `j` of chain `i`, from the memory `m₀` at the chain's start. -/
structure StepInv (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (m₀ : Mem) (i j : Nat) (t : State) : Prop where
  base : Base hE t
  r6 : t.gpr .r6 = BitVec.ofNat 32 i
  r7 : t.gpr .r7 = BitVec.ofNat 32 j
  lanes : ∀ k < 4, ∃ h, LaneA p t.mem S k WOTS_HASH (kp + k) i h (cv p skSeed pkSeed a16 kp k i j)
  fr : Frame (AZ p S sig i) m₀ t.mem
  sigc : sigC p t.mem sig i = if InR kp idx ∧ digitAt σ.mem S i < j then
    wotsChainAt p skSeed pkSeed a16 idx i (digitAt σ.mem S i) else sigC p m₀ sig i

/-- The lanes of `A` before step `j` of `prfLanes`' loop. -/
def PrfI (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t₀ : State) (i j : Nat) (t : State) : Prop :=
  Base hE t ∧ (∀ g ∉ TMP, t.gpr g = t₀.gpr g) ∧
    (∀ k < 4, la p t.mem S k 20 4 = toByte (kp + k) 4) ∧ (∀ k < j, LaneA p t.mem S k WOTS_PRF (kp + k) i 0 skSeed) ∧
    Frame ((List.range 4).map (laneR p S)) t₀.mem t.mem

/-- The lanes of `A` for `PRF`, a lane a step. -/
theorem prfs_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i : Nat} (hi : i < p.len)
    {t₀ : State} (hb : Base hE t₀) (hr6 : t₀.gpr .r6 = BitVec.ofNat 32 i)
    (h20 : ∀ k < 4, la p t₀.mem S k 20 4 = toByte (kp + k) 4) :
    WP isa (Wots.prfLanes (L p)) t₀ (fun t => Base hE t ∧ (∀ g ∉ TMP, t.gpr g = t₀.gpr g) ∧
      (∀ k < 4, la p t.mem S k 20 4 = toByte (kp + k) 4) ∧ (∀ k < 4, LaneA p t.mem S k WOTS_PRF (kp + k) i 0 skSeed) ∧
      Frame ((List.range 4).map (laneR p S)) t₀.mem t.mem) := by
  have hn := hz.n32
  have hi32 : i < 2 ^ 32 := by have := hz.len; omega_using [hi, this, hn]
  have hlR : ∀ {k : Nat}, k < 4 → laneR p S k ∈ (List.range 4).map (laneR p S) := fun hk =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩
  unfold Wots.prfLanes
  refine WP.seq ?_
  refine lea_ok (d := .r0) (b := .r4) (.inl (by decide)) fun y₁ u₁ => wp_mov (eval_imm (by decide)) fun y₂ u₂ =>
    WP.block_nil ?_
  have hm₂ : y₂.mem = t₀.mem := by rw [u₂.mem, u₁.mem]
  have hg₂ : ∀ g ∉ TMP, y₂.gpr g = t₀.gpr g := fun g hg => by rw [u₂.other _ (nt hg .r1), u₁.other _ (nt hg .r0)]
  refine WP.loop (M := isa) (fun m t => ∃ c, c < 4 ∧ m = 4 - c ∧ PrfI hE t₀ i c t ∧
      t.gpr .r0 = S + BitVec.ofNat 32 (Layout.laneA c) ∧ t.gpr .r1 = BitVec.ofNat 32 (4 - c)) ?_ 4 y₂
    ⟨0, by decide, rfl, ⟨hb.regs hm₂ (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [u₂.sp, u₁.sp])
        fun g hg => hg₂ g (br_tmp hg), hg₂, fun k hk => by rw [hm₂]; exact h20 k hk,
        fun _ h => absurd h (by omega_using []), by rw [hm₂]; exact Frame.refl _ _⟩,
      by rw [u₂.other _ (by decide), u₁.gpr, hb.r4], by rw [u₂.gpr]; rfl⟩
  rintro m t ⟨j, hj, rfl, ht, h0, h1⟩
  refine WP.mono (prfStep_ok hE hz hj hi32 ht.1 (by rw [ht.2.1 _ (by decide), hr6]) h0 h1) fun t' h => ?_
  obtain ⟨b', g', y16, y24, y28, ym, y20, f', r0', r1', z'⟩ := h
  have P' : PrfI hE t₀ i (j + 1) t' := by
    refine ⟨b', fun g hg => by rw [g' g hg, ht.2.1 g hg], fun k hk => ?_, fun k hk => ?_,
      ht.2.2.2.2.trans (f'.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hlR hj)⟩
    · by_cases e : k = j
      · subst e; rw [y20, ht.2.2.1 k hk]
      · rw [la_keep hz (o₁ := 16) (f'.sub fun r hr => ⟨_, hr, fun _ h => h⟩) hj hk (by omega_using [])
          (by omega_using []) (by omega_using []) (by omega_using [hn]) (Or.inl (Ne.symm e)), ht.2.2.1 k hk]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · exact (ht.2.2.2.1 k hk').keep hz f' hj (by omega_using [hk', hj]) (by omega_using [hk'])
      · exact ⟨y16, by rw [y20, ht.2.2.1 _ hj], y24, y28, ym⟩
  by_cases e : j + 1 = 4
  · exact .inl ⟨by show some (!t'.z) = some false; rw [z', decide_eq_true e]; rfl, by rw [e] at P'; exact P'⟩
  · exact .inr ⟨by show some (!t'.z) = some true; rw [z', decide_eq_false e]; rfl, 4 - (j + 1), by omega_using [hj],
      j + 1, by omega_using [hj, e], rfl, P', r0', r1'⟩

theorem preserved_r6 : Reg.r6 ∈ preserved := by decide
theorem preserved_r7 : Reg.r7 ∈ preserved := by decide

/-- The private key values, `PRF` of them, and the type `WOTS_HASH`. -/
theorem chainHead_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) {i : Nat} (hi : i < p.len) {t₀ : State} (hb : Base hE t₀)
    (hr6 : t₀.gpr .r6 = BitVec.ofNat 32 i)
    (h20 : ∀ k < 4, la p t₀.mem S k 20 4 = toByte (kp + k) 4) {X : Prog isa} {Q : State → Prop}
    (kk : ∀ t, StepInv hE t₀.mem i 0 t → WP isa X t Q) :
    WP isa (.seq (Wots.prfLanes (L p)) (.seq (thashCall name T.code Layout.oA Layout.strideA
      (2 * (L p).n + 32)) (.seq (.block (Wots.hashType (L p))) X))) t₀ Q := by
  have hn := hz.n32
  have hkp := hE.kp_lt hz
  have h16 := Env.a16_len hE.env
  have hlR : ∀ {k : Nat}, k < 4 → laneR p S k ∈ (List.range 4).map (laneR p S) := fun hk =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩
  refine WP.seq (WP.mono (prfs_ok hE hz hi hb hr6 h20) fun t₁ ht₁ => ?_)
  obtain ⟨hb₁, hg₁, _, hl₁, hf₁⟩ := ht₁
  refine WP.seq (tcall_ok hE hz T name (o := 2752) (st := 128) (len := 2 * p.n + 32) (Or.inl ⟨rfl, rfl⟩)
    (by omega_using []) (by have := hz.n8; omega_using [this]) (by omega_using [hn]) hz.fok.lenF hb₁
    fun t₂ hb₂ hg₂ hout hf₂ => ?_)
  have hl₂ : ∀ k < 4, LaneA p t₂.mem S k WOTS_PRF (kp + k) i 0 (cv p skSeed pkSeed a16 kp k i 0) := fun k hk => by
    have l := hl₁ k hk
    refine ⟨by rw [t4_fields hz hf₂ hk (by decide) (by decide)]; exact l.f16,
      by rw [t4_fields hz hf₂ hk (by decide) (by decide)]; exact l.f20,
      by rw [t4_fields hz hf₂ hk (by decide) (by decide)]; exact l.f24,
      by rw [t4_fields hz hf₂ hk (by decide) (by decide)]; exact l.f28, ?_⟩
    have e := hout k hk
    rw [show 2752 + k * 128 = Layout.laneA k by rw [laneA_eq]; omega_using [], laneA_msg (hb₁.env hz) hk l,
      Env.keyA (hb₁.env hz)] at e
    rw [cv, chainAt_zero hz h16 (Env.pk_len (hb₁.env hz)) (by omega_using [hkp, hk])]
    exact e
  simp only [Wots.hashType]
  refine WP.seq (WP.block_append (WP.mono (wp_range_flatMap 4 (P := fun j t => Base hE t ∧
      (∀ g ∉ TMP, t.gpr g = t₂.gpr g) ∧
      (∀ k < 4, (k < j → LaneA p t.mem S k WOTS_HASH (kp + k) i 0 (cv p skSeed pkSeed a16 kp k i 0)) ∧
        (j ≤ k → LaneA p t.mem S k WOTS_PRF (kp + k) i 0 (cv p skSeed pkSeed a16 kp k i 0))) ∧
      Frame ((List.range 4).map (laneR p S)) t₂.mem t.mem)
    ⟨hb₂, fun _ _ => rfl, fun k hk => ⟨fun h => absurd h (by omega_using []), fun _ => hl₂ k hk⟩, Frame.refl _ _⟩
    fun j hj t ht => ?_) fun t₃ ht₃ => ?_))
  · simp only [Layout.adrsOff]
    rw [← List.append_nil (setField .r4 (Layout.laneA j + p.n + 16) 0)]
    obtain ⟨a₁, b₁, c₁, d₁⟩ := setA_args hE hz ht.1 hj (o := 16) (by decide) (by decide)
    refine setField_base hE ht.1 (by decide) a₁ b₁ c₁ d₁ (by decide) fun t' b' g' y' f' => ?_
    refine WP.block_nil ⟨b', fun g hg => by rw [g' g (nt hg .r12), ht.2.1 g hg], fun k hk => ⟨fun hk' => ?_, fun hk' => ?_⟩,
      ht.2.2.2.trans (frame_cat f' (Frame.refl [] _) |>.sub fun r hr => by
        simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hr; subst hr
        exact ⟨_, hlR hj, la_sub (by omega_using []) (by omega_using [hn])⟩)⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h' | rfl
      · exact ((ht.2.2.1 k hk).1 h').keep' hz f' hj hk (by omega_using [h']) (by omega_using []) (by omega_using [hn])
      · exact ((ht.2.2.1 k hk).2 (Nat.le_refl _)).set16 hz hk f' y'
    · exact ((ht.2.2.1 k hk).2 (by omega_using [hk'])).keep' hz f' hj hk (by omega_using [hk']) (by omega_using [])
        (by omega_using [hn])
  refine wp_movi (by decide) fun t₄ u₄ => WP.block_nil (kk t₄ ?_)
  obtain ⟨hb₃, hg₃, hl₃, hf₃⟩ := ht₃
  have hf : Frame ((List.range 4).map (laneR p S)) t₃.mem t₄.mem := by rw [u₄.mem]; exact Frame.refl _ _
  refine ⟨hb₃.regs u₄.mem u₄.rd u₄.wr u₄.sp fun g hg => u₄.other g (ne_of_mem hg (by decide)),
    by rw [u₄.other _ (by decide), hg₃ _ (by decide), hg₂ _ preserved_r6 (by decide), hg₁ _ (by decide), hr6],
    by rw [u₄.gpr]; rfl, fun k hk => ⟨0, by rw [u₄.mem]; exact (hl₃ k hk).1 hk⟩,
    (((frame_AZ hf₁ sub_AZ_lanes).trans (frame_AZ hf₂ (sub_AZ_t4 hz))).trans (frame_AZ hf₃ sub_AZ_lanes)).trans
      (frame_AZ hf sub_AZ_lanes), ?_⟩
  rw [ite_eq_right (fun h => absurd h.2 (by omega_using [])),
    sig_lanes hE hz hi hf, sig_lanes hE hz hi hf₃, sig_t4 hE hz (Or.inl ⟨rfl, rfl⟩) hi hf₂, sig_lanes hE hz hi hf₁]

/-! ## A step of the chains -/

theorem ofNat_succ (j : Nat) : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := by
  rw [BitVec.ofNat_add]; rfl

theorem sig_step (P : Prop) [Decidable P] {d j : Nat} (f : Nat → List Byte) (Y : List Byte) :
    (if P ∧ j = d then f j else if P ∧ d < j then f d else Y) = if P ∧ d < j + 1 then f d else Y := by
  by_cases hP : P
  · by_cases h₁ : j = d
    · subst h₁; simp [hP]
    · by_cases h₂ : d < j
      · simp [hP, h₁, h₂, show d < j + 1 by omega_using [h₂]]
      · simp [hP, h₁, h₂, show ¬ d < j + 1 by omega_using [h₁, h₂]]
  · simp [hP]

/-- After a step's capture at `j` and its test of `j = 15`. -/
structure CapInv (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (i j : Nat) (t : State) : Prop where
  base : Base hE t
  r6 : t.gpr .r6 = BitVec.ofNat 32 i
  r7 : t.gpr .r7 = BitVec.ofNat 32 j
  lanes : ∀ k < 4, ∃ h, LaneA p t.mem S k WOTS_HASH (kp + k) i h (cv p skSeed pkSeed a16 kp k i j)
  z : t.z = decide (j = 15)

/-- A step's capture at `j`, and its test of `j = 15`. -/
theorem capCmp_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {m₀ : Mem} {i j : Nat}
    (hi : i < p.len) (hj : j < 16) {t : State} (h : StepInv hE m₀ i j t) :
    WP isa (Wots.capture (L p)) t (fun t₁ => CapInv hE i j t₁ ∧
      (∀ g ∉ TMP, t₁.gpr g = t.gpr g) ∧
      sigC p t₁.mem sig i = (if InR kp idx ∧ j = digitAt σ.mem S i then
        wotsChainAt p skSeed pkSeed a16 idx i j else sigC p t.mem sig i) ∧
      Frame [⟨at' sig (i * p.n), p.n⟩] t.mem t₁.mem) := by
  have hn := hz.n32
  refine WP.seq (WP.mono (capture_ok hE hz hi hj h.base h.r6 h.r7 fun k hk => by
      obtain ⟨_, l⟩ := h.lanes k hk; exact l.msg) fun t₁ ⟨hb₁, hg₁, hs₁, hf₁⟩ => ?_)
  have hl₁ : ∀ k < 4, ∃ h', LaneA p t₁.mem S k WOTS_HASH (kp + k) i h' (cv p skSeed pkSeed a16 kp k i j) := by
    intro k hk
    obtain ⟨h', l⟩ := h.lanes k hk
    have e : ∀ o l, 16 ≤ o → o + l ≤ p.n + 32 → la p t₁.mem S k o l = la p t.mem S k o l := fun o l h₁ h₂ =>
      bytesAt_frame hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hE.dsig (o := i * p.n) (l := p.n) (lenN hi)
          (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn, h₂])).symm) (by omega_using [h₂, hn])
    exact ⟨h', by rw [e 16 4 (by decide) (by omega_using [hn])]; exact l.f16,
      by rw [e 20 4 (by decide) (by omega_using [hn])]; exact l.f20, by rw [e 24 4 (by decide) (by omega_using [hn])]; exact l.f24,
      by rw [e 28 4 (by decide) (by omega_using [hn])]; exact l.f28, by rw [e 32 p.n (by decide) (by omega_using [])]; exact l.msg⟩
  have hbp₁ : t₁.gpr .r7 = BitVec.ofNat 32 j := by rw [hg₁ _ (by decide), h.r7]
  refine wp_cmpi (by decide) fun t₂ g₂ f₂ => WP.block_nil ?_
  have hm₂ : t₂.mem = t₁.mem := f₂.mem
  refine ⟨⟨hb₁.regs hm₂ f₂.rd f₂.wr f₂.sp fun g _ => by rw [g₂], by rw [g₂, hg₁ _ (by decide), h.r6],
    by rw [g₂, hbp₁], fun k hk => by rw [hm₂]; exact hl₁ k hk,
    by rw [f₂.z, hbp₁]; exact z_eq (by omega_using [hj]) (by decide)⟩,
    fun g hg => by rw [g₂, hg₁ g hg], by rw [hm₂]; exact hs₁, by rw [hm₂]; exact hf₁⟩

/-- A step's hash addresses `j`. -/
theorem hashAdrs_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i j : Nat}
    (hj : j < 15) {t₁ : State} (h : CapInv hE i j t₁) :
    WP isa (.block (Wots.hashAdrs (L p))) t₁ (fun t₂ => Base hE t₂ ∧ (∀ g ∉ TMP, t₂.gpr g = t₁.gpr g) ∧
        (∀ k < 4, LaneA p t₂.mem S k WOTS_HASH (kp + k) i j (cv p skSeed pkSeed a16 kp k i j)) ∧
        Frame ((List.range 4).map (laneR p S)) t₁.mem t₂.mem) := by
  have hn := hz.n32
  have hlR : ∀ {k : Nat}, k < 4 → laneR p S k ∈ (List.range 4).map (laneR p S) := fun hk =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩
  have hjv : (t₁.gpr .r7).toNat = j := by rw [h.r7, toNat_small (by omega_using [hj])]
  simp only [Wots.hashAdrs]
  refine WP.mono (wp_range_flatMap 4 (P := fun j' u => Base hE u ∧ (∀ g ∉ TMP, u.gpr g = t₁.gpr g) ∧
      (∀ k < 4, (k < j' → LaneA p u.mem S k WOTS_HASH (kp + k) i j (cv p skSeed pkSeed a16 kp k i j)) ∧
        (j' ≤ k → ∃ h', LaneA p u.mem S k WOTS_HASH (kp + k) i h' (cv p skSeed pkSeed a16 kp k i j))) ∧
      Frame ((List.range 4).map (laneR p S)) t₁.mem u.mem)
    ⟨h.base, fun _ _ => rfl, fun k hk => ⟨fun h' => absurd h' (by omega_using []), fun _ => h.lanes k hk⟩,
      Frame.refl _ _⟩
    fun j' hj' u hu => ?_) fun t₂ ht₂ => ⟨ht₂.1, ht₂.2.1, fun k hk => (ht₂.2.2.1 k hk).1 hk, ht₂.2.2.2⟩
  simp only [Layout.adrsOff]
  rw [← List.append_nil (setFieldR .r4 (Layout.laneA j' + p.n + 28) .r7)]
  obtain ⟨a₁, b₁, c₁, d₁⟩ := setA_args hE hz hu.1 hj' (o := 28) (by decide) (by decide)
  refine setFieldR_base hE hu.1 (r := .r7) (by decide) a₁ b₁ c₁ d₁ fun u' b' g' y' f' => ?_
  rw [hu.2.1 _ (by decide), hjv] at y'
  refine WP.block_nil ⟨b', fun g hg => by rw [g' g (nt hg .r12), hu.2.1 g hg], fun k hk => ⟨fun hk' => ?_, fun hk' => ?_⟩,
    hu.2.2.2.trans (frame_cat f' (Frame.refl [] _) |>.sub fun r hr => by
      simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hr; subst hr
      exact ⟨_, hlR hj', la_sub (by omega_using []) (by omega_using [hn])⟩)⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h' | rfl
    · exact ((hu.2.2.1 k hk).1 h').keep' hz f' hj' hk (by omega_using [h']) (by omega_using []) (by omega_using [hn])
    · obtain ⟨_, l⟩ := (hu.2.2.1 k hk).2 (Nat.le_refl _)
      exact l.set28 hz hk f' y'
  · obtain ⟨h', l⟩ := (hu.2.2.1 k hk).2 (by omega_using [hk'])
    exact ⟨h', l.keep' hz f' hj' hk (by omega_using [hk']) (by omega_using []) (by omega_using [hn])⟩

/-- After the last step of chain `i` (its capture at 15), from the memory
`m₀` at the chain's start. -/
def EndInv (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (m₀ : Mem) (i : Nat) (t : State) : Prop :=
  ∃ u, StepInv hE m₀ i 15 u ∧ Base hE t ∧ (∀ g ∉ TMP, g ≠ .r7 → t.gpr g = u.gpr g) ∧
    sigC p t.mem sig i = (if InR kp idx ∧ 15 = digitAt σ.mem S i then
      wotsChainAt p skSeed pkSeed a16 idx i 15 else sigC p u.mem sig i) ∧
    Frame [⟨at' sig (i * p.n), p.n⟩] u.mem t.mem

/-- The tail of a step: `j + 1`, with Z set after the 16th. -/
theorem stepEnd_ok {j : Nat} (hj : j < 16) {t : State} (hr7 : t.gpr .r7 = BitVec.ofNat 32 j)
    {Q : State → Prop}
    (k : ∀ t', t'.mem = t.mem → t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp → (∀ g, g ≠ .r7 → t'.gpr g = t.gpr g) →
      t'.gpr .r7 = BitVec.ofNat 32 (j + 1) → t'.z = decide (j + 1 = 16) → Q t') :
    WP isa (.block [.dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm 16)]) t Q := by
  refine wp_addi (by decide) fun t₄ u₄ => wp_cmpi (by decide) fun t₅ g₅ f₅ => WP.block_nil ?_
  have hbp₄ : t₄.gpr .r7 = BitVec.ofNat 32 (j + 1) := by rw [u₄.gpr, hr7, ofNat_succ]
  exact k t₅ (by rw [f₅.mem, u₄.mem]) (by rw [f₅.rd, u₄.rd]) (by rw [f₅.wr, u₄.wr]) (by rw [f₅.sp, u₄.sp])
    (fun g hg => by rw [g₅, u₄.other g hg]) (by rw [g₅, hbp₄])
    (by rw [f₅.z, hbp₄]; exact z_eq (by omega_using [hj]) (by decide))

/-- A step before the last: the capture, the hash addresses `j`, `F`, and
`j + 1`. -/
theorem step_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) {m₀ : Mem} {i j : Nat} (hi : i < p.len) (hj : j < 15) {t : State}
    (h : StepInv hE m₀ i j t) :
    WP isa (Wots.stepBody (L p) name T.code) t (fun t' => StepInv hE m₀ i (j + 1) t' ∧
      t'.z = decide (j + 1 = 16)) := by
  have hn := hz.n32
  have h16 := Env.a16_len hE.env
  refine WP.seq (WP.mono (capCmp_ok hE hz hi (by omega_using [hj]) h) fun t₁ ⟨hc, hg₁, hs₁, hf₁⟩ => ?_)
  refine WP.seq (WP.ite true (by show some (!t₁.z) = _; rw [hc.z, decide_eq_false (by omega_using [hj])]; rfl)
    (fun _ => ?_) (fun e => absurd e (by decide)))
  refine WP.seq (WP.mono (hashAdrs_ok hE hz hj hc) fun t₂ ht₂ => ?_)
  obtain ⟨hb₂, hg₂, hl₂, hf₂⟩ := ht₂
  refine WP.mono (tcall_ok hE hz T name (o := 2752) (st := 128) (len := 2 * p.n + 32) (Or.inl ⟨rfl, rfl⟩)
    (by omega_using []) (by have := hz.n8; omega_using [this]) (by omega_using [hn]) hz.fok.lenF hb₂
    fun t₃ hb₃ hg₃ hout hf₃ => ?_) fun t₃ ht₃ => ht₃
  have hl₃ : ∀ k < 4, LaneA p t₃.mem S k WOTS_HASH (kp + k) i j (cv p skSeed pkSeed a16 kp k i (j + 1)) := fun k hk => by
    have l := hl₂ k hk
    refine ⟨by rw [t4_fields hz hf₃ hk (by decide) (by decide)]; exact l.f16,
      by rw [t4_fields hz hf₃ hk (by decide) (by decide)]; exact l.f20,
      by rw [t4_fields hz hf₃ hk (by decide) (by decide)]; exact l.f24,
      by rw [t4_fields hz hf₃ hk (by decide) (by decide)]; exact l.f28, ?_⟩
    have e := hout k hk
    rw [show 2752 + k * 128 = Layout.laneA k by rw [laneA_eq]; omega_using [], laneA_msg (hb₂.env hz) hk l,
      Env.keyA (hb₂.env hz)] at e
    rw [cv, chainAt_succ hz h16 (Env.pk_len (hb₂.env hz))]
    exact e
  refine stepEnd_ok (j := j) (by omega_using [hj]) (by rw [hg₃ _ preserved_r7 (by decide), hg₂ _ (by decide), hc.r7])
    fun t₅ m₅ rd₅ wr₅ sp₅ g₅ r7₅ z₅ => ⟨⟨hb₃.regs m₅ rd₅ wr₅ sp₅ fun g hg => g₅ g (ne_of_mem hg (by decide)),
      by rw [g₅ _ (by decide), hg₃ _ preserved_r6 (by decide), hg₂ _ (by decide), hc.r6], r7₅,
      fun k hk => ⟨j, by rw [m₅]; exact hl₃ k hk⟩, ?_, ?_⟩, z₅⟩
  · rw [m₅]
    exact ((h.fr.trans (frame_AZ hf₁ sub_AZ_sig)).trans (frame_AZ hf₂ sub_AZ_lanes)).trans (frame_AZ hf₃ (sub_AZ_t4 hz))
  · rw [m₅, sig_t4 hE hz (Or.inl ⟨rfl, rfl⟩) hi hf₃, sig_lanes hE hz hi hf₂, hs₁, h.sigc]
    exact sig_step _ (fun x => wotsChainAt p skSeed pkSeed a16 idx i x) _

/-- The last step: the capture at 15, and `j + 1 = 16`, with Z set. -/
theorem stepLast_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) {m₀ : Mem} {i : Nat} (hi : i < p.len) {t : State} (h : StepInv hE m₀ i 15 t) :
    WP isa (Wots.stepBody (L p) name T.code) t (fun t' => EndInv hE m₀ i t' ∧ t'.z = true) := by
  refine WP.seq (WP.mono (capCmp_ok hE hz hi (by decide) h) fun t₁ ⟨hc, hg₁, hs₁, hf₁⟩ => ?_)
  refine WP.seq (WP.ite false (by show some (!t₁.z) = _; rw [hc.z]; rfl) (fun e => absurd e (by decide))
    fun _ => WP.block_nil ?_)
  refine stepEnd_ok (j := 15) (by decide) hc.r7 fun t₅ m₅ rd₅ wr₅ sp₅ g₅ _ z₅ =>
    ⟨⟨t, h, hc.base.regs m₅ rd₅ wr₅ sp₅ fun g hg => g₅ g (ne_of_mem hg (by decide)),
      fun g hg h7 => by rw [g₅ g h7, hg₁ g hg], by rw [m₅]; exact hs₁, by rw [m₅]; exact hf₁⟩, by rw [z₅]; rfl⟩

/-- The 16 steps of chain `i`. -/
theorem steps_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) {m₀ : Mem} {i : Nat} (hi : i < p.len) {t : State}
    (h : StepInv hE m₀ i 0 t) :
    WP isa (.loop (Wots.stepBody (L p) name T.code) .ne) t (EndInv hE m₀ i) := by
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ 16 ∧ StepInv hE m₀ i (16 - n) u)
    (fun n u hu => ?_) 16 t ⟨by decide, by decide, by rw [Nat.sub_self]; exact h⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  have ev : ∀ u' : State, isa.eval .ne u' = some (!u'.z) := fun _ => rfl
  by_cases e : 16 - n = 15
  · rw [e] at hu
    exact WP.mono (stepLast_ok hE hz T name hi hu) fun u' ⟨hu', hz'⟩ => Or.inl ⟨by rw [ev, hz']; rfl, hu'⟩
  · refine WP.mono (step_ok hE hz T name hi (by omega_using [h₁, e]) hu) fun u' ⟨hu', hz'⟩ =>
      Or.inr ⟨by rw [ev, hz', decide_eq_false (by omega_using [h₁, e])]; rfl, n - 1, by omega_using [h₁],
        ⟨by omega_using [e, h₁, h₂], by omega_using [h₂], ?_⟩⟩
    rw [show 16 - (n - 1) = 16 - n + 1 by omega_using [h₁, h₂, e]]; exact hu'

end VG.Proof.SlhDsa.Arm.Wots4
