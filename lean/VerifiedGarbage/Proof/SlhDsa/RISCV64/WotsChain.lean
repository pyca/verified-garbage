module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.WotsBase
public import VerifiedGarbage.Proof.SlhDsa.Fld
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: `WotsMain` builds on it; keeping the chains' blocks here keeps each module's proofs small.

/-!
# SLH-DSA on RISC-V: `wotsLeaves4`, the steps of the chains

As on AArch64 (`Proof/SlhDsa/AArch64/WotsChain.lean`): what the lanes of
`A` hold (`LaneA`): an address of the type `ty`, key pair `κ`, chain `c`,
hash `h`, and the message `M`, so that `thash` computes `F`, or `PRF`
(`laneA_msg`); the blocks of a chain: the private key values (`prfLanes`),
the type `WOTS_HASH` (`hashType`), the hash addresses (`hashAdrs`) and the
masked capture of the signature (`capture`); and the 15 steps of a chain.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Wots4

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa (fld)

variable {p : Params} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-- The temporaries of the blocks. -/
abbrev TMP : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5, .t6, .a5, .a6, .a7]

/-- A register outside `TMP` is outside a list of temporaries. -/
theorem ntm {g : Reg} (hg : g ∉ TMP) {rs : List Reg} (h : ∀ r ∈ rs, r ∈ TMP := by decide) : g ∉ rs :=
  fun h' => hg (h g h')

theorem mem_of {a b : List Reg} (h : ∀ r ∈ a, r ∈ b) {g : Reg} (hg : g ∈ a) : g ∈ b := h g hg

theorem br_tmp {g : Reg} (hg : g ∈ BR) : g ∉ TMP := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Bytes, split -/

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

/-- A range of `scratch` that a write of `l` bytes elsewhere in it leaves. -/
theorem keepScr {m m' : Mem} {S : Addr} {a l b k : Nat} (hf : Frame [⟨at' S a, l⟩] m m')
    (h : a + l ≤ b ∨ b + k ≤ a) (ha : a + l ≤ 65536) (hb : b + k ≤ 65536) :
    bytesAt m' (at' S b) k = bytesAt m (at' S b) k :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S (Or.symm h) hb ha) (by omega_using [hb])

/-! ## The lanes of `A` -/

/-- `l` bytes at `off` (from 16) after lane `k`'s `PK.seed` in `A`. -/
abbrev la (p : Params) (m : Mem) (S : Addr) (k off l : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneA k + p.n + off)) l

/-- Lane `k` of `A`: the type `ty`, key pair `κ`, chain `c`, hash `h`, message `M`. -/
structure LaneA (p : Params) (m : Mem) (S : Addr) (k ty κ c h : Nat) (M : List Byte) : Prop where
  f16 : la p m S k 16 4 = toByte ty 4
  f20 : la p m S k 20 4 = toByte κ 4
  f24 : la p m S k 24 4 = toByte c 4
  f28 : la p m S k 28 4 = toByte h 4
  msg : la p m S k 32 p.n = M

/-- A range of lane `k₂` that a change of a range of lane `k₁` leaves. -/
theorem la_keep (hz : Sz p) {m m' : Mem} {S : Addr} {k₁ o₁ l₁ k₂ o₂ l₂ : Nat}
    (hf : Frame [⟨at' S (Layout.laneA k₁ + p.n + o₁), l₁⟩] m m') (hk₁ : k₁ < 4) (hk₂ : k₂ < 4)
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ p.n + 32)
    (h : k₁ ≠ k₂ ∨ o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) : la p m' S k₂ o₂ l₂ = la p m S k₂ o₂ l₂ := by
  have hn := hz.n32
  exact keepScr hf (by rw [laneA_eq, laneA_eq]; omega_using [h, hk₁, hk₂, h₁, h₁', h₂, h₂', hn])
    (by rw [laneA_eq]; omega_using [hk₁, h₁', hn]) (by rw [laneA_eq]; omega_using [hk₂, h₂', hn])

/-- The fields and message of lane `k`, after its `PK.seed` and `a16`. -/
abbrev laneR (p : Params) (S : Addr) (k : Nat) : Region := ⟨at' S (Layout.laneA k + p.n + 16), p.n + 16⟩

theorem LaneA.keep (hz : Sz p) {m m' : Mem} {S : Addr} {k k' ty κ c h : Nat} {M : List Byte}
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

/-- A range of lane `k` is in `laneR`. -/
theorem la_sub {S : Addr} {k o l : Nat} (h₁ : 16 ≤ o) (h₂ : o + l ≤ p.n + 32) :
    Region.Sub ⟨at' S (Layout.laneA k + p.n + o), l⟩ (laneR p S k) :=
  Offset.sub S (by omega_using [h₁]) (by omega_using [h₁, h₂])

theorem laneR_tail (hz : Sz p) {k : Nat} (hk : k < 4) (S sig : Addr) (kp : Nat) (sp : Addr) :
    ∃ R ∈ wch p S sig kp sp, Region.Sub (laneR p S k) R := by
  have hn := hz.n32
  exact ⟨_, tailA_mem k hk S sig kp sp, Offset.sub S (by omega_using []) (by rw [strideA_eq]; omega_using [hn])⟩

theorem laneR_save (hz : Sz p) {k : Nat} (hk : k < 4) (S : Addr) : Region.Disjoint (saveR S) (laneR p S k) := by
  have hn := hz.n32
  exact disj_scr S (Or.inl (by rw [laneA_eq]; omega_using [])) (by decide) (by rw [laneA_eq]; omega_using [hk, hn])

/-- The message of lane `k` of `A` to `thash`. -/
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

theorem tailA_of (hz : Sz p) {k o : Nat} (hk : k < 4) (h₁ : 16 ≤ o) (h₂ : o ≤ 28) :
    InTail p (Layout.laneA k + p.n + o) :=
  ⟨k, hk, Or.inl ⟨by omega_using [h₁], by rw [strideA_eq]; have := hz.n32; omega_using [h₂, this]⟩⟩

theorem laneA_al (hz : Sz p) {k o : Nat} (ho : o % 4 = 0) : (Layout.laneA k + p.n + o) % 4 = 0 := by
  have := hz.n8; rw [laneA_eq]; omega_using [this, ho]

theorem laneA_lt (hz : Sz p) {k o : Nat} (hk : k < 4) (ho : o ≤ p.n + 32) : Layout.laneA k + p.n + o ≤ 1536 := by
  have := hz.n32; rw [laneA_eq]; omega_using [this, ho, hk]

variable {is : List Instr} {Q : State → Prop}

/-- A field of lane `k`, from `s2`. -/
theorem fieldA_s2 (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base hE t) (a : Nat) :
    t.gpr .s2 + BitVec.ofNat 64 a = at' S a := by rw [hb.s2]

/-- A copy into lane `k`'s message, with `Base`. -/
theorem copyA_base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t : State} (hb : Base hE t)
    {k src : Nat} (hk : k < 4) (hsrc : src + p.n ≤ 2048) (hs8 : src % 8 = 0)
    (hd : Region.Disjoint ⟨at' S (Layout.laneA k + p.n + 32), p.n⟩ ⟨at' S src, p.n⟩)
    (kk : ∀ t', Base hE t' → Keep [.t6] t t' →
      la p t'.mem S k 32 p.n = bytesAt t.mem (at' S src) p.n →
      Frame [⟨at' S (Layout.laneA k + p.n + 32), p.n⟩] t.mem t'.mem → WP isa (.block is) t' Q) :
    WP isa (.block (copyWords .s2 (Layout.laneA k + (L p).msgOff) .s2 src (p.n / 8) ++ is)) t Q := by
  have hn := hz.n32
  have h8 : 8 * (p.n / 8) = p.n := by have := hz.n8; omega_using [this]
  have hfit := hE.scr_fit
  have hdst : at' S (Layout.laneA k + (L p).msgOff) = at' S (Layout.laneA k + p.n + 32) := by
    simp only [Layout.msgOff, Nat.add_assoc]
  have hlt := laneA_lt hz hk (o := p.n + 32) (by omega_using [])
  have hm8 : (Layout.laneA k + (L p).msgOff) % 8 = 0 := by
    simp only [Layout.msgOff]; rw [laneA_eq]; have := hz.n8; omega_using [this]
  have hmlt : Layout.laneA k + (L p).msgOff + p.n ≤ 1536 := by simp only [Layout.msgOff]; omega_using [hlt]
  have al₁ : (t.gpr .s2 + BitVec.ofNat 64 src).toNat % 8 = 0 := by
    rw [hb.s2]; exact al_at hE.scr_al (by omega_using [hfit, hsrc]) hs8
  have al₂ : (t.gpr .s2 + BitVec.ofNat 64 (Layout.laneA k + (L p).msgOff)).toNat % 8 = 0 := by
    rw [hb.s2]; exact al_at hE.scr_al (by omega_using [hfit, hmlt]) hm8
  refine copyWords_ok (d₁ := src) (d₂ := Layout.laneA k + (L p).msgOff) (w := p.n / 8) (by decide) (by decide)
    (by omega_using [h8, hsrc]) (by omega_using [h8, hmlt]) al₁ al₂
    ⟨by rw [hb.s2, h8]; exact hE.inScr' hb.wr (by omega_using [hsrc]),
      by rw [hb.s2, h8]; exact hE.inScr hb.wr (by omega_using [hmlt]),
      by rw [hb.s2, h8]; show Region.Disjoint ⟨at' S _, _⟩ ⟨at' S _, _⟩; rw [hdst]; exact hd,
      by omega_using [h8, hn]⟩ fun t' c f e => ?_
  rw [hb.s2, h8] at f e
  change Frame [⟨at' S _, _⟩] _ _ at f
  change bytesAt _ (at' S _) _ = bytesAt _ (at' S _) _ at e
  rw [hdst] at f e
  obtain ⟨R, hR, hs⟩ := laneR_tail hz hk S sig kp σ.sp
  exact kk t' (hb.ofFrame c.rd c.wr c.sp (fun g hg => c.gpr g (nBR (by decide) hg)) f
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨R, hR, fun x hx => hs x (la_sub (by omega_using []) (by omega_using []) x hx)⟩)
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (laneR_save hz hk S).sub_right (la_sub (by omega_using []) (by omega_using []))))
    c e f

/-- Lane `k` of `A` for `PRF`. -/
theorem prfLane_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i : Nat} (hk : k < 4)
    {t : State} (hb : Base hE t) (hr : t.gpr .s4 = BitVec.ofNat 64 i) (hi : i < 2 ^ 32) :
    WP isa (.block (Wots.prfLane (L p) k)) t (fun t' => Base hE t' ∧ (∀ g ∉ TMP, t'.gpr g = t.gpr g) ∧
      la p t'.mem S k 16 4 = toByte WOTS_PRF 4 ∧ la p t'.mem S k 24 4 = toByte i 4 ∧
      la p t'.mem S k 28 4 = toByte 0 4 ∧ la p t'.mem S k 32 p.n = skSeed ∧
      la p t'.mem S k 20 4 = la p t.mem S k 20 4 ∧ Frame [laneR p S k] t.mem t'.mem) := by
  have hn := hz.n32
  simp only [Wots.prfLane, List.append_assoc, Layout.adrsOff]
  rw [← List.append_nil (copyWords .s2 _ .s2 _ _)]
  refine setField_base hE hb (by decide) (by have := laneA_lt hz hk (o := 16) (by omega_using []); omega_using [this])
    (fieldA_s2 hE hb _) (tailA_of hz hk (by decide) (by decide)) (laneA_al hz (by decide))
    fun t₁ b₁ g₁ y₁ f₁ => ?_
  have hv : (t₁.gpr .s4).toNat = i := by
    rw [g₁.gpr _ (by decide), hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hi])]
  refine setFieldR_base hE b₁ (by decide) (by decide)
    (by have := laneA_lt hz hk (o := 28) (by omega_using []); omega_using [this])
    (fieldA_s2 hE b₁ _) (tailA_of hz hk (by decide) (by decide)) fun t₂ b₂ g₂ y₂ f₂ => ?_
  refine setField_base hE b₂ (by decide) (by have := laneA_lt hz hk (o := 28) (by omega_using []); omega_using [this])
    (fieldA_s2 hE b₂ _) (tailA_of hz hk (by decide) (by decide)) (laneA_al hz (by decide))
    fun t₃ b₃ g₃ y₃ f₃ => ?_
  refine copyA_base hE hz b₃ hk (src := Layout.oSkSeed) (by rw [oSkSeed_eq]; omega_using [hn]) (by decide)
    (disj_scr S (Or.inr (by rw [laneA_eq, oSkSeed_eq]; omega_using [hn])) (by rw [laneA_eq]; omega_using [hk, hn])
      (by rw [oSkSeed_eq]; omega_using [hn])) fun t₄ b₄ g₄ y₄ f₄ => WP.block_nil ?_
  rw [hv] at y₂
  have K := fun {m m' : Mem} {o₁ l₁ o₂ l₂ : Nat} (hf : Frame [⟨at' S (Layout.laneA k + p.n + o₁), l₁⟩] m m')
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ p.n + 32)
    (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) => la_keep hz hf hk hk h₁ h₁' h₂ h₂' (Or.inr h)
  refine ⟨b₄, fun g hg => by rw [g₄.gpr g (ntm hg), g₃.gpr g (ntm hg), g₂.gpr g (ntm hg), g₁.gpr g (ntm hg)],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₂ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
    exact y₁
  · rw [K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
    exact y₂
  · rw [K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
    exact y₃
  · rw [y₄]; exact (b₃.sk hz)
  · rw [K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₂ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₁ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
  · have s : ∀ {o l : Nat}, 16 ≤ o → o + l ≤ p.n + 32 → ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + o), l⟩ : Region)],
        ∃ R ∈ [laneR p S k], Region.Sub r R := fun h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, la_sub h₁ h₂⟩
    exact (((f₁.sub (s (by omega_using []) (by omega_using [hn]))).trans (f₂.sub (s (by omega_using [])
      (by omega_using [hn])))).trans (f₃.sub (s (by omega_using []) (by omega_using [hn])))).trans
      (f₄.sub (s (by omega_using []) (by omega_using [])))

/-! ## The capture -/

/-- Chain `i` of the signature. -/
abbrev sigC (p : Params) (m : Mem) (sig : Addr) (i : Nat) : List Byte := bytesAt m (sig + BitVec.ofNat 64 (i * p.n)) p.n

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this,
   fun h => by rw [h]⟩

theorem toNat_lt_of {a : Nat} (h : a < 2 ^ 32) : (BitVec.ofNat 64 a).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h])]; exact h

/-- What the mask of `captureLane` is the mask of. -/
theorem mask_or {A B C E : BitVec 64} (hA : A.toNat < 2 ^ 32) (hB : B.toNat < 2 ^ 32) (hC : C.toNat < 2 ^ 32)
    (hE : E.toNat < 2 ^ 32) :
    ((A ^^^ B) ||| (C ^^^ E)).toNat < 2 ^ 63 ∧ (((A ^^^ B) ||| (C ^^^ E)) = 0 ↔ (A = B ∧ C = E)) := by
  have hx : ((A ^^^ B) ||| (C ^^^ E)).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_or, BitVec.toNat_xor, BitVec.toNat_xor]
    exact Nat.or_lt_two_pow (Nat.xor_lt_two_pow hA hB) (Nat.xor_lt_two_pow hC hE)
  refine ⟨by omega_using [hx], ?_⟩
  show A ^^^ B ||| C ^^^ E = 0#64 ↔ _
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]

theorem captureLane_eq (L : Layout) : Wots.captureLane L =
    ([.logic .xor .t4 .t1 .s6, .logic .or .t4 .t4 .t2] : List Instr) ++
      maskZero .t4 .t5 ++ selWordsU .t3 .t0 L.msgOff .t4 (L.n / 8) ++
      ([.addi .t1 .t1 1, .addi .t0 .t0 Layout.strideA, .sub .t5 .t1 .s3, .addi .t5 .t5 (-4)] : List Instr) := rfl

theorem lenN {i : Nat} (hi : i < p.len) : i * p.n + p.n ≤ p.len * p.n := by
  have := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.len by omega_using [hi]); rwa [Nat.add_mul, Nat.one_mul] at this

theorem sub_ne_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = !decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := fun e => h ((ofNat_eq_iff ha hb).mp (by
      have := congrArg (· + BitVec.ofNat 64 b) e
      rw [BitVec.sub_add_cancel] at this; exact this.trans (by simp)))
    rw [decide_eq_false h]; simpa using this

/-- The registers `captureLane` changes. -/
abbrev CL : List Reg := [.t4, .t5, .t6, .a5, .a6, .a7, .t0, .t1]

/-- The masked copy of lane `K`'s value (the lane at `t0`, its key pair in
`t1`) into chain `i` of the signature (at `t3`), and the next lane's. -/
theorem capLane_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {K i j : Nat} {D : BitVec 64}
    (hk : K < 4) (hi : i < p.len) (hj : j < 2 ^ 32) (hD : D.toNat < 2 ^ 32) {t : State} (hb : Base hE t)
    (hdx : t.gpr .t2 = BitVec.ofNat 64 j ^^^ D) (hsi : t.gpr .t3 = sig + BitVec.ofNat 64 (i * p.n))
    (h1 : t.gpr .t1 = BitVec.ofNat 64 (kp + K)) (h0 : t.gpr .t0 = at' S (Layout.laneA K)) :
    WP isa (.block (Wots.captureLane (L p))) t (fun t' => Base hE t' ∧
      (∀ g ∉ CL, t'.gpr g = t.gpr g) ∧ t'.gpr .t1 = BitVec.ofNat 64 (kp + (K + 1)) ∧
      t'.gpr .t0 = at' S (Layout.laneA (K + 1)) ∧ t'.gpr .t5 = BitVec.ofNat 64 (K + 1) - BitVec.ofNat 64 4 ∧
      sigC p t'.mem sig i = (if kp + K = idx ∧ j = D.toNat then la p t.mem S K 32 p.n else sigC p t.mem sig i) ∧
      Frame [⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩] t.mem t'.mem) := by
  have hn := hz.n32
  have hkp := hE.kp_lt hz
  have hfit := hE.scr_fit
  have h8 : 8 * (p.n / 8) = p.n := by have := hz.n8; omega_using [this]
  have hlen := lenN hi
  have hlt := laneA_lt hz hk (o := p.n + 32) (by omega_using [])
  rw [captureLane_eq]
  simp only [List.cons_append, List.append_assoc]
  refine wp_xor fun t₂ u₂ => wp_or fun t₃ u₃ => ?_
  let P := kp + K = idx ∧ j = D.toNat
  have a3 : t₃.gpr .t4 = (BitVec.ofNat 64 (kp + K) ^^^ BitVec.ofNat 64 idx) ||| (BitVec.ofNat 64 j ^^^ D) := by
    rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), h1, hb.s6, hdx]
  obtain ⟨hx63, hx0⟩ := mask_or (toNat_lt_of (a := kp + K) (by omega_using [hkp, hk])) (toNat_lt_of hE.idx32) (toNat_lt_of hj) hD
  refine maskZero_ok (r := .t4) (tmp := .t5) (by decide) (by rw [a3]; exact hx63) fun t₄ o₄ e₄ => ?_
  have hg₄ : ∀ g ∉ CL, t₄.gpr g = t.gpr g := fun g hg => by
    rw [o₄.get g (fun h => hg (mem_of (by decide) h)),
      u₃.other _ (ne_of_mem (show Reg.t4 ∈ CL by decide) hg).symm,
      u₂.other _ (ne_of_mem (show Reg.t4 ∈ CL by decide) hg).symm]
  have hm₄ : t₄.mem = t.mem := by rw [o₄.mem, u₃.mem, u₂.mem]
  have hb₄ : Base hE t₄ := hb.regs hm₄ (by rw [o₄.rd, u₃.rd, u₂.rd]) (by rw [o₄.wr, u₃.wr, u₂.wr])
    (by rw [o₄.sp, u₃.sp, u₂.sp]) fun g h' => hg₄ g (by revert h'; revert g; decide)
  have hmask : t₄.gpr .t4 = if decide P then BitVec.allOnes 64 else 0 := by
    rw [e₄, a3]
    have e : (BitVec.ofNat 64 (kp + K) = BitVec.ofNat 64 idx ∧ BitVec.ofNat 64 j = D) ↔ P := by
      rw [ofNat_eq_iff (by omega_using [hkp, hk]) (by have := hE.idx32; omega_using [this])]
      refine and_congr Iff.rfl ⟨fun h => by rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj])],
        fun h => by rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    by_cases c : P
    · rw [ite_eq_left (hx0.mpr (e.mpr c)), decide_eq_true c]; rfl
    · rw [ite_eq_right (fun h => c (e.mp (hx0.mp h))), decide_eq_false c]; rfl
  have hsi₄ : t₄.gpr .t3 = sig + BitVec.ofNat 64 (i * p.n) := by rw [hg₄ _ (by decide), hsi]
  have h0₄ : t₄.gpr .t0 = at' S (Layout.laneA K) := by
    rw [o₄.get _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), h0]
  have h1₄ : t₄.gpr .t1 = BitVec.ofNat 64 (kp + K) := by
    rw [o₄.get _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), h1]
  have hsrc : at' S (Layout.laneA K + p.n + 32) = t₄.gpr .t0 + BitVec.ofNat 64 (L p).msgOff := by
    rw [h0₄, at_add]; simp only [Layout.msgOff, Nat.add_assoc]
  have hm8 : (Layout.laneA K + (L p).msgOff) % 8 = 0 := by
    simp only [Layout.msgOff]; rw [laneA_eq]; have := hz.n8; omega_using [this]
  have hmlt : Layout.laneA K + (L p).msgOff + p.n ≤ 1536 := by simp only [Layout.msgOff]; omega_using [hlt]
  have hal : (t₄.gpr .t0 + BitVec.ofNat 64 (L p).msgOff).toNat % 8 = 0 := by
    rw [h0₄, at_add]; exact al_at hE.scr_al (by omega_using [hfit, hmlt]) hm8
  have hin : InRegions (t₄.rd ++ t₄.wr) (t₄.gpr .t0 + BitVec.ofNat 64 (L p).msgOff) (8 * (p.n / 8)) := by
    rw [h0₄, at_add, h8]; exact hE.inScr' hb₄.wr (by omega_using [hmlt])
  have hout : InRegions t₄.wr (t₄.gpr .t3) (8 * (p.n / 8)) := by
    rw [hsi₄, h8]; exact hE.inSig hb₄.wr (by omega_using [hlen]) (by have := hz.n16; omega_using [this])
  have hdis : Region.Disjoint ⟨t₄.gpr .t3, 8 * (p.n / 8)⟩
      ⟨t₄.gpr .t0 + BitVec.ofNat 64 (L p).msgOff, 8 * (p.n / 8)⟩ := by
    rw [hsi₄, h0₄, at_add, h8]; exact hE.dsig (by omega_using [hlen]) (by rw [oSigTmp_eq]; omega_using [hmlt])
  refine selWordsU_ok (dst := .t3) (src := .t0) (m := .t4) (e := (L p).msgOff) (W := p.n / 8)
    (c := decide P) ⟨by decide, by decide, by decide, hmask, by simp only [Layout.msgOff]; omega_using [h8, hn],
      by omega_using [h8, hn], hal, ⟨hin, hout, hdis, by omega_using [h8, hn]⟩⟩ fun t' c => ?_
  rw [hsi₄, ← hsrc, h8] at c
  have hsub : ∀ r ∈ [(⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ : Region)], ∃ R ∈ wch p S sig kp σ.sp,
      Region.Sub r R := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨⟨sig, p.len * p.n⟩, sig_mem S sig kp _, Offset.sub_base _ (by omega_using [hlen])⟩
  have hb' : Base hE t' := hb₄.ofFrame c.keep.rd c.keep.wr c.keep.sp
    (fun g hg' => c.keep.gpr g (by revert hg'; revert g; decide)) c.frame hsub (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hE.dsig (o := i * p.n) (l := p.n) (a := 0) (m := 56) (by omega_using [hlen])
          (by rw [oSigTmp_eq]; decide)).symm)
  have hg' : ∀ g ∉ CL, t'.gpr g = t.gpr g := fun g hg => by
    rw [c.keep.gpr g (fun h => hg (mem_of (by decide) h)), hg₄ g hg]
  refine wp_addi (imm := 1) (by decide) fun t₅ u₅ => wp_addi (imm := Layout.strideA) (by decide) fun t₆ u₆ =>
    wp_sub fun t₇ u₇ => wp_subi (imm := 4) (by decide) fun t₈ u₈ => WP.block_nil ?_
  have O : Only [.t1, .t0, .t5] t' t₈ :=
    ((((upd_only u₅).trans (upd_only u₆)).trans (upd_only u₇)).trans (upd_only u₈)).mono (by simp)
  have g1 : t₈.gpr .t1 = BitVec.ofNat 64 (kp + (K + 1)) := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr,
      c.keep.gpr _ (by decide), h1₄, ← BitVec.ofNat_add, Nat.add_assoc]
  refine ⟨hb'.only O (by decide), fun g hg => by rw [O.get g (fun h => hg (mem_of (by decide) h)), hg' g hg], g1,
    ?_, ?_, ?_, by rw [O.mem, ← hm₄]; exact c.frame⟩
  · rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), c.keep.gpr _ (by decide),
      h0₄, at_add, laneA_eq, laneA_eq, strideA_eq, show 1024 + 128 * K + 128 = 1024 + 128 * (K + 1) by omega_using []]
  · have e1 : t₆.gpr .t1 = BitVec.ofNat 64 (kp + (K + 1)) := by
      rw [u₆.other _ (by decide), u₅.gpr, c.keep.gpr _ (by decide), h1₄, ← BitVec.ofNat_add, Nat.add_assoc]
    have e3 : t₆.gpr .s3 = BitVec.ofNat 64 kp := by
      rw [u₆.other _ (by decide), u₅.other _ (by decide), c.keep.gpr _ (by decide), hg₄ _ (by decide), hb.s3]
    rw [u₈.gpr, u₇.gpr, e1, e3, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 kp), BitVec.add_sub_cancel]
  · rw [O.mem]
    by_cases hc : P
    · rw [ite_eq_left hc]
      exact bytesAt_ext fun q hq => by rw [c.bytes q hq, decide_eq_true hc, ite_eq_left rfl, hm₄]
    · rw [ite_eq_right hc]
      exact bytesAt_ext fun q hq => by rw [c.bytes q hq, decide_eq_false hc, hm₄]; rfl

/-- The value chain `i` of lane `k` holds after `j` steps. -/
abbrev cv (p : Params) (skSeed pkSeed a16 : List Byte) (kp k i j : Nat) : List Byte :=
  wotsChainAt p skSeed pkSeed a16 (kp + k) i j

/-- Whether the signature's key pair is one of the four. -/
abbrev InR (kp idx : Nat) : Prop := kp ≤ idx ∧ idx < kp + 4

theorem capture_eq (L : Layout) :
    Wots.capture L = .seq (.block (([.add .t0 .s2 .s4, .load .b .t0 .t0 Layout.oDigits, .logic .xor .t2 .s5 .t0,
      Thash4.mov .t3 .s4] : List Instr) ++ mulN L.n .t3 .t4 ++ ([.add .t3 .t3 .s7, Thash4.mov .t1 .s3] : List Instr) ++
      lea .t0 .s2 (Layout.laneA 0)))
      (.loop (.block (Wots.captureLane L)) (.nonzero .t5)) := rfl

/-- The capture's loop with `m` of the four lanes left. -/
structure CapI (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t t₀ : State) (i j : Nat) (D : BitVec 64)
    (m : Nat) (u : State) : Prop where
  pos : 0 < m
  le : m ≤ 4
  base : Base hE u
  regs : ∀ g ∉ CL, u.gpr g = t₀.gpr g
  t1 : u.gpr .t1 = BitVec.ofNat 64 (kp + (4 - m))
  t0 : u.gpr .t0 = at' S (Layout.laneA (4 - m))
  lanes : ∀ k < 4, la p u.mem S k 32 p.n = la p t.mem S k 32 p.n
  sigc : sigC p u.mem sig i = (if ∃ k < 4 - m, kp + k = idx ∧ j = D.toNat then wotsChainAt p skSeed pkSeed a16 idx i j
    else sigC p t.mem sig i)
  fr : Frame [⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩] t.mem u.mem

/-- The capture at step `j` of chain `i`: the signature's chain `i` gets
lane `k`'s value if `kp + k = idx` and `j` is digit `i`. -/
theorem capture_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i j : Nat} (hi : i < p.len)
    (hj : j < 16) {t : State} (hb : Base hE t) (hr4 : t.gpr .s4 = BitVec.ofNat 64 i)
    (hr5 : t.gpr .s5 = BitVec.ofNat 64 j) (hl : ∀ k < 4, la p t.mem S k 32 p.n = cv p skSeed pkSeed a16 kp k i j) :
    WP isa (Wots.capture (L p)) t (fun t' => Base hE t' ∧
      (∀ g ∉ TMP, t'.gpr g = t.gpr g) ∧
      sigC p t'.mem sig i = (if InR kp idx ∧ j = digitAt σ.mem S i then
        wotsChainAt p skSeed pkSeed a16 idx i j else sigC p t.mem sig i) ∧
      Frame [⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩] t.mem t'.mem) := by
  have hn := hz.n32
  have hlen := lenN hi
  have hdig := hE.dig i hi
  have hlt : Layout.oDigits + i + 1 ≤ 65536 := by rw [oDigits_eq]; have := hz.len; omega_using [hi, this, hn]
  rw [capture_eq]
  refine WP.seq ?_
  simp only [Thash4.mov, List.cons_append, List.append_assoc]
  refine wp_add fun t₁ u₁ => ?_
  have h0 : t₁.gpr .t0 + BitVec.ofNat 64 Layout.oDigits = at' S (Layout.oDigits + i) := by
    rw [u₁.gpr, hb.s2, hr4, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  refine wp_lbu (by rw [oDigits_eq]; decide) h0 (by rw [u₁.rd, u₁.wr]; exact hE.inScr' hb.wr hlt)
    fun t₂ u₂ => wp_xor fun t₃ u₃ => wp_mv fun t₄ u₄ => ?_
  let D : BitVec 64 := (σ.mem (at' S (Layout.oDigits + i))).setWidth 64
  have hD : D.toNat = digitAt σ.mem S i := by
    simp only [D, digitAt, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))
  have hdx : t₄.gpr .t2 = BitVec.ofNat 64 j ^^^ D := by
    rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hr5, u₁.mem,
      hb.digit hz hi]
  have h3 : t₄.gpr .t3 = BitVec.ofNat 64 i := by
    rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hr4]
  refine mulN_ok hz.nv (r := .t3) (tmp := .t4) (by decide) fun t₅ o₅ e₅ => wp_add fun t₆ u₆ => ?_
  refine wp_mv fun t₇ u₇ => ?_
  rw [← List.append_nil (lea .t0 .s2 _)]
  refine lea_ok (.inl (by decide)) (by decide) fun t₈ o₈ e₈ => WP.block_nil ?_
  have hm₈ : t₈.mem = t.mem := by rw [o₈.mem, u₇.mem, u₆.mem, o₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hg₈ : ∀ g ∉ TMP, t₈.gpr g = t.gpr g := fun g hg => by
    rw [o₈.get g (ntm hg), u₇.other _ (ne_of_mem (show Reg.t1 ∈ TMP by decide) hg).symm,
      u₆.other _ (ne_of_mem (show Reg.t3 ∈ TMP by decide) hg).symm, o₅.get g (ntm hg),
      u₄.other _ (ne_of_mem (show Reg.t3 ∈ TMP by decide) hg).symm,
      u₃.other _ (ne_of_mem (show Reg.t2 ∈ TMP by decide) hg).symm,
      u₂.other _ (ne_of_mem (show Reg.t0 ∈ TMP by decide) hg).symm,
      u₁.other _ (ne_of_mem (show Reg.t0 ∈ TMP by decide) hg).symm]
  have hb₈ : Base hE t₈ := hb.regs hm₈ (by rw [o₈.rd, u₇.rd, u₆.rd, o₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd])
    (by rw [o₈.wr, u₇.wr, u₆.wr, o₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr])
    (by rw [o₈.sp, u₇.sp, u₆.sp, o₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp]) fun g h' => hg₈ g (br_tmp h')
  have hsi : t₈.gpr .t3 = sig + BitVec.ofNat 64 (i * p.n) := by
    rw [o₈.get _ (by decide), u₇.other _ (by decide), u₆.gpr, e₅, h3, o₅.get _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb.s7, BitVec.ofNat_mul_ofNat,
      BitVec.add_comm]
  have hdx₈ : t₈.gpr .t2 = BitVec.ofNat 64 j ^^^ D := by
    rw [o₈.get _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), o₅.get _ (by decide), hdx]
  have h1₈ : t₈.gpr .t1 = BitVec.ofNat 64 (kp + (4 - 4)) := by
    rw [o₈.get _ (by decide), u₇.gpr, u₆.other _ (by decide), o₅.get _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb.s3]
    rfl
  have h0₈ : t₈.gpr .t0 = at' S (Layout.laneA (4 - 4)) := by rw [e₈, u₇.other _ (by decide), u₆.other _ (by decide),
      o₅.get _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hb.s2]
  have hD32 : D.toNat < 2 ^ 32 := by rw [hD]; omega_using [hdig]
  refine wpLoop (I := CapI hE t t₈ i j D) (fun m => !decide (m = 1)) (fun m => m - 1) (fun m u hu => ?_) 4
    ⟨by decide, by decide, hb₈, fun _ _ => rfl, h1₈, h0₈, fun k _ => by rw [hm₈],
      by rw [ite_eq_right (fun ⟨k, hk, _⟩ => absurd hk (by omega_using [])), hm₈],
      by rw [hm₈]; exact Frame.refl _ _⟩
  have hK : 4 - m < 4 := by omega_using [hu.pos]
  refine WP.mono (capLane_ok hE hz (D := D) (i := i) (j := j) hK hi (by omega_using [hj]) hD32 hu.base
    (by rw [hu.regs _ (by decide), hdx₈]) (by rw [hu.regs _ (by decide), hsi]) hu.t1 hu.t0) fun u' hu' => ?_
  obtain ⟨hb', hg', h1', h0', h5', hs', hf'⟩ := hu'
  have hkeep : ∀ k < 4, la p u'.mem S k 32 p.n = la p u.mem S k 32 p.n := fun k hk =>
    bytesAt_frame hf' (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hE.dsig (o := i * p.n) (l := p.n) (a := Layout.laneA k + p.n + 32) (m := p.n) (by omega_using [hlen])
        (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])).symm) (by omega_using [hn])
  have hsig : sigC p u'.mem sig i = (if ∃ k < 4 - m + 1, kp + k = idx ∧ j = D.toNat then
      wotsChainAt p skSeed pkSeed a16 idx i j else sigC p t.mem sig i) := by
    rw [hs']
    by_cases c : kp + (4 - m) = idx ∧ j = D.toNat
    · rw [ite_eq_left c, ite_eq_left ⟨4 - m, by omega_using [], c⟩, hu.lanes (4 - m) hK, hl (4 - m) hK, cv, c.1]
    · rw [ite_eq_right c, hu.sigc]
      have e : (∃ k < 4 - m + 1, kp + k = idx ∧ j = D.toNat) ↔ (∃ k < 4 - m, kp + k = idx ∧ j = D.toNat) :=
        ⟨fun ⟨k, hk, h⟩ => ⟨k, by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
          · exact h'
          · subst h'; exact absurd h c, h⟩, fun ⟨k, hk, h⟩ => ⟨k, by omega_using [hk], h⟩⟩
      simp only [e]
  have hlanes : ∀ k < 4, la p u'.mem S k 32 p.n = la p t.mem S k 32 p.n := fun k hk => by
    rw [hkeep k hk, hu.lanes k hk]
  have hc5 : (u'.gpr .t5 != 0) = !decide (m = 1) := by
    rw [h5', sub_ne_zero (by omega_using []) (by decide)]
    by_cases e : m = 1
    · subst e; rfl
    · rw [decide_eq_false (show ¬ 4 - m + 1 = 4 by omega_using [hu.pos, e]), decide_eq_false e]
  refine ⟨by rw [eval_nonzero, hc5], fun hc => ?_, fun hc => ⟨by omega_using [hu.pos], ?_⟩⟩
  · have hm : m = 1 := by simpa using hc
    subst hm
    refine ⟨hb', fun g hg => by rw [hg' g (fun h => hg (mem_of (by decide) h)), hu.regs g (fun h => hg (mem_of (by decide) h)),
      hg₈ g hg], ?_, hu.fr.trans hf'⟩
    rw [hsig]
    have e : (∃ k < 4 - 1 + 1, kp + k = idx ∧ j = D.toNat) ↔ (InR kp idx ∧ j = digitAt σ.mem S i) := by
      rw [hD]
      exact ⟨fun ⟨k, hk, h₁, h₂⟩ => ⟨⟨by omega_using [h₁], by omega_using [h₁, hk]⟩, h₂⟩,
        fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨idx - kp, by omega_using [h₁, h₂], by omega_using [h₁], h₃⟩⟩
    simp only [e]
  · have hm : m ≠ 1 := by simpa using hc
    have e' : 4 - (m - 1) = 4 - m + 1 := by omega_using [hu.pos, hu.le, hm]
    exact ⟨by omega_using [hu.pos, hm], by omega_using [hu.le], hb',
      fun g hg => by rw [hg' g hg, hu.regs g hg], by rw [e', h1'], by rw [e', h0'], hlanes,
      by rw [e', hsig], hu.fr.trans hf'⟩

/-! ## What a chain changes -/

/-- What a chain changes, but the lanes of `B`. -/
def AZ (p : Params) (S sig : Addr) (i : Nat) (sp : Addr) : List Region :=
  (List.range 4).map (laneR p S) ++
    [⟨at' S Layout.oW, workUsed⟩, ⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩, below sp t4Stack]

theorem laneR_AZ {k : Nat} (hk : k < 4) (S sig : Addr) (i : Nat) (sp : Addr) : laneR p S k ∈ AZ p S sig i sp := by
  simp only [AZ, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl ⟨k, hk, rfl⟩

theorem frame_AZ {rs : List Region} {m m' : Mem} {S sig : Addr} {i : Nat} {sp : Addr} (hf : Frame rs m m')
    (hs : ∀ r ∈ rs, ∃ R ∈ AZ p S sig i sp, Region.Sub r R) : Frame (AZ p S sig i sp) m m' := hf.sub hs

theorem sub_AZ_lanes {S sig : Addr} {i : Nat} {sp : Addr} :
    ∀ r ∈ (List.range 4).map (laneR p S), ∃ R ∈ AZ p S sig i sp, Region.Sub r R := by
  intro r hr
  exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩

theorem sub_AZ_sig {S sig : Addr} {i : Nat} {sp : Addr} :
    ∀ r ∈ [(⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ : Region)], ∃ R ∈ AZ p S sig i sp, Region.Sub r R := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, by simp [AZ], fun _ h => h⟩

/-- `thash` on `A` changes only `AZ`. -/
theorem sub_AZ_t4 (hz : Sz p) {S sig : Addr} {i : Nat} {sp : Addr} :
    ∀ r ∈ t4ch p.n S 1024 128 sp, ∃ R ∈ AZ p S sig i sp, Region.Sub r R := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · exact ⟨_, laneR_AZ hj S sig i sp, Offset.sub S (by rw [laneA_eq]; omega_using []) (by rw [laneA_eq]; omega_using [])⟩
  · exact ⟨_, by simp [AZ], fun _ h => h⟩
  · exact ⟨_, by simp [AZ], fun _ h => h⟩

/-- A range of the lanes of `B` is apart from `AZ`. -/
theorem B_AZ (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {a l i : Nat} (h₁ : 3488 ≤ a)
    (h₂ : a + l ≤ 12320) (hi : i < p.len) : ∀ r ∈ AZ p S sig i σ.sp, Region.Disjoint ⟨at' S a, l⟩ r := by
  have hn := hz.n32
  have hlen := lenN hi
  intro r hr
  simp only [AZ, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · exact disj_scr S (Or.inr (by rw [laneA_eq]; omega_using [hk, hn, h₁])) (by omega_using [h₂])
      (by rw [laneA_eq]; omega_using [hk, hn])
  · exact disj_scr S (Or.inr (by simp only [workUsed, oW_eq]; omega_using [h₁])) (by omega_using [h₂]) (by decide)
  · exact (hE.dsig (o := i * p.n) (l := p.n) (by omega_using [hlen]) (by rw [oSigTmp_eq]; omega_using [h₂])).symm
  · exact (hE.stk.sub_right (sub_scr S (by omega_using [h₂]))).symm

/-- Another chain of the signature is apart from `AZ`. -/
theorem sig_AZ (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i i' : Nat} (hi : i < p.len)
    (hi' : i' < p.len) (hne : i' ≠ i) :
    ∀ r ∈ AZ p S sig i σ.sp, Region.Disjoint ⟨sig + BitVec.ofNat 64 (i' * p.n), p.n⟩ r := by
  have hn := hz.n32
  have hfit := hE.reg.out_fit; simp only at hfit
  intro r hr
  simp only [AZ, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · exact hE.dsig (lenN hi') (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])
  · exact hE.dsig (lenN hi') (by rw [oW_eq, oSigTmp_eq]; decide)
  · have hc : i' * p.n + p.n ≤ i * p.n ∨ i * p.n + p.n ≤ i' * p.n := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · left; have := Nat.mul_le_mul_right p.n (show i' + 1 ≤ i by omega_using [h])
        rwa [Nat.add_mul, Nat.one_mul] at this
      · right; have := Nat.mul_le_mul_right p.n (show i + 1 ≤ i' by omega_using [h])
        rwa [Nat.add_mul, Nat.one_mul] at this
    exact Offset.disjoint sig hc (by omega_using [lenN hi', hfit]) (by omega_using [lenN hi, hfit])
  · exact (hE.reg.stk_out.sub_right (Offset.sub_base sig (lenN hi'))).symm

/-! ## Updates of a lane's address -/

theorem LaneA.set16 (hz : Sz p) {m m' : Mem} {S : Addr} {k ty κ c h ty' : Nat} {M : List Byte} (hk : k < 4)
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

theorem LaneA.set28 (hz : Sz p) {m m' : Mem} {S : Addr} {k ty κ c h h' : Nat} {M : List Byte} (hk : k < 4)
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
theorem LaneA.keep' (hz : Sz p) {m m' : Mem} {S : Addr} {k k' ty κ c h o l : Nat} {M : List Byte}
    (hl : LaneA p m S k' ty κ c h M) (hf : Frame [⟨at' S (Layout.laneA k + p.n + o), l⟩] m m') (hk : k < 4)
    (hk' : k' < 4) (hne : k ≠ k') (h₁ : 16 ≤ o) (h₂ : o + l ≤ p.n + 32) : LaneA p m' S k' ty κ c h M :=
  hl.keep hz (hf.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, la_sub h₁ h₂⟩) hk hk' hne

/-- `thash` on `A` leaves the addresses of the lanes. -/
theorem t4_fields (hz : Sz p) {sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {m m' : Mem}
    (hf : Frame (t4ch p.n S 1024 128 sp) m m') {k o : Nat} (hk : k < 4)
    (h₁ : 16 ≤ o) (h₂ : o ≤ 28) : la p m' S k o 4 = la p m S k o 4 := by
  have hn := hz.n32
  refine bytesAt_frame hf (fun r hr => ?_) (by decide)
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · refine disj_scr S ?_ (by rw [laneA_eq]; omega_using [hk, hn, h₂]) (by omega_using [hj, hn])
    rw [laneA_eq]
    rcases Nat.lt_or_ge j k with h | h
    · right; omega_using [h, h₁, hn]
    · rcases Nat.lt_or_ge k j with h' | h'
      · left; omega_using [h', h₂, hn]
      · left; have : j = k := by omega_using [h, h']
        subst this; omega_using [h₂]
  · exact disj_scr S (by rw [laneA_eq, oW_eq]; omega_using [hk, hn, h₂]) (by rw [laneA_eq]; omega_using [hk, hn, h₂])
      (by decide)
  · exact (hstk.sub_right (sub_scr S (by rw [laneA_eq]; omega_using [hk, hn, h₂]))).symm

/-- The signature's chains are apart from the lanes of `A` and from what `thash` changes. -/
theorem sig_lanes (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {m m' : Mem} {i : Nat}
    (hi : i < p.len) (hf : Frame ((List.range 4).map (laneR p S)) m m') : sigC p m' sig i = sigC p m sig i := by
  have hn := hz.n32
  refine bytesAt_frame hf (fun r hr => ?_) (by omega_using [hn])
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  exact hE.dsig (lenN hi) (by rw [laneA_eq, oSigTmp_eq]; have := List.mem_range.mp hk; omega_using [this, hn])

theorem sig_t4 (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p)
    {o st : Nat} (hlo : Lanes o st) {m m' : Mem} {i : Nat} (hi : i < p.len)
    (hf : Frame (t4ch p.n S o st σ.sp) m m') : sigC p m' sig i = sigC p m sig i := by
  have hn := hz.n32
  refine bytesAt_frame hf (fun r hr => ?_) (by omega_using [hn])
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · exact hE.dsig (lenN hi) (by rw [oSigTmp_eq]; rcases hlo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega_using [hj, hn])
  · exact hE.dsig (lenN hi) (by rw [oW_eq, oSigTmp_eq]; decide)
  · exact (hE.reg.stk_out.sub_right (Offset.sub_base sig (lenN hi))).symm

/-! ## The head of a chain -/

/-- Before step `j` of chain `i`, from the memory `m₀` at the chain's start. -/
structure StepInv (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (m₀ : Mem) (i j : Nat) (t : State) : Prop where
  base : Base hE t
  s4 : t.gpr .s4 = BitVec.ofNat 64 i
  s5 : t.gpr .s5 = BitVec.ofNat 64 j
  lanes : ∀ k < 4, ∃ h, LaneA p t.mem S k WOTS_HASH (kp + k) i h (cv p skSeed pkSeed a16 kp k i j)
  fr : Frame (AZ p S sig i σ.sp) m₀ t.mem
  sigc : sigC p t.mem sig i = if InR kp idx ∧ digitAt σ.mem S i < j then
    wotsChainAt p skSeed pkSeed a16 idx i (digitAt σ.mem S i) else sigC p m₀ sig i

/-- The private key values' addresses and messages, the type `WOTS_PRF`. -/
theorem prfs_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i : Nat} (hi : i < p.len)
    {t₀ : State} (hb : Base hE t₀) (hr4 : t₀.gpr .s4 = BitVec.ofNat 64 i)
    (h20 : ∀ k < 4, la p t₀.mem S k 20 4 = toByte (kp + k) 4) :
    WP isa (.block (Wots.prfLanes (L p))) t₀ (fun t => Base hE t ∧ (∀ g ∉ TMP, t.gpr g = t₀.gpr g) ∧
      (∀ k < 4, la p t.mem S k 20 4 = toByte (kp + k) 4) ∧ (∀ k < 4, LaneA p t.mem S k WOTS_PRF (kp + k) i 0 skSeed) ∧
      Frame ((List.range 4).map (laneR p S)) t₀.mem t.mem) := by
  have hn := hz.n32
  have hi32 : i < 2 ^ 32 := by have := hz.len; omega_using [hi, this, hn]
  have hlR : ∀ {k : Nat}, k < 4 → laneR p S k ∈ (List.range 4).map (laneR p S) := fun hk =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩
  refine WP.mono (wp_range_flatMap 4 (P := fun j t => Base hE t ∧ (∀ g ∉ TMP, t.gpr g = t₀.gpr g) ∧
      (∀ k < 4, la p t.mem S k 20 4 = toByte (kp + k) 4) ∧ (∀ k < j, LaneA p t.mem S k WOTS_PRF (kp + k) i 0 skSeed) ∧
      Frame ((List.range 4).map (laneR p S)) t₀.mem t.mem)
    ⟨hb, fun _ _ => rfl, h20, fun _ h => absurd h (by omega_using []), Frame.refl _ _⟩ fun j hj t ht => ?_)
    fun t₁ ht₁ => ht₁
  refine WP.mono (prfLane_ok hE hz hj ht.1 (by rw [ht.2.1 _ (by decide), hr4]) hi32) fun t' h => ?_
  obtain ⟨b', g', y16, y24, y28, ym, y20, f'⟩ := h
  refine ⟨b', fun g hg => by rw [g' g hg, ht.2.1 g hg], fun k hk => ?_, fun k hk => ?_,
    ht.2.2.2.2.trans (f'.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hlR hj)⟩
  · by_cases e : k = j
    · subst e; rw [y20, ht.2.2.1 k hk]
    · rw [la_keep hz (o₁ := 16) (f'.sub fun r hr => ⟨_, hr, fun _ h => h⟩) hj hk (by omega_using [])
        (by omega_using []) (by omega_using []) (by omega_using [hn]) (Or.inl (Ne.symm e)), ht.2.2.1 k hk]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · exact (ht.2.2.2.1 k hk').keep hz f' hj (by omega_using [hk', hj]) (by omega_using [hk'])
    · exact ⟨y16, by rw [y20, ht.2.2.1 _ hj], y24, y28, ym⟩

theorem preserved_s4 : Reg.s4 ∈ preserved := by decide
theorem preserved_s5 : Reg.s5 ∈ preserved := by decide

theorem Env.keyA {m : Mem} (h : Env p m S pkSeed a16) : bytesAt m (at' S 1024) p.n = pkSeed := h.seedA 0 (by decide)

/-- The private key values, `PRF` of them, and the type `WOTS_HASH`. -/
theorem chainHead_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t4 : Prog isa} (hv : T4Ok p t4)
    (hd : sdepth t4 ≤ t4Stack) (name : String) {i : Nat} (hi : i < p.len) {t₀ : State} (hb : Base hE t₀)
    (hr4 : t₀.gpr .s4 = BitVec.ofNat 64 i)
    (h20 : ∀ k < 4, la p t₀.mem S k 20 4 = toByte (kp + k) 4) {X : Prog isa} {Q : State → Prop}
    (kk : ∀ t, StepInv hE t₀.mem i 0 t → WP isa X t Q) :
    WP isa (.seq (.block (Wots.prfLanes (L p))) (.seq (thashCall (L p) name t4 Layout.oA Layout.strideA
      (2 * (L p).n + 32)) (.seq (.block (Wots.hashType (L p))) X))) t₀ Q := by
  have hn := hz.n32
  have hkp := hE.kp_lt hz
  have h16 := env_a16 hE.env
  have hlR : ∀ {k : Nat}, k < 4 → laneR p S k ∈ (List.range 4).map (laneR p S) := fun hk =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩
  refine WP.seq (WP.mono (prfs_ok hE hz hi hb hr4 h20) fun t₁ ht₁ => ?_)
  obtain ⟨hb₁, hg₁, _, hl₁, hf₁⟩ := ht₁
  refine WP.seq (tcall_ok hE hz hv hd name (o := 1024) (st := 128) (len := 2 * p.n + 32) (Or.inl ⟨rfl, rfl⟩)
    (by omega_using []) (by have := hz.n8; omega_using [this]) (by omega_using [hn]) hz.fok.lenF hb₁
    fun t₂ hb₂ hg₂ hout hf₂ => ?_)
  have hl₂ : ∀ k < 4, LaneA p t₂.mem S k WOTS_PRF (kp + k) i 0 (cv p skSeed pkSeed a16 kp k i 0) := fun k hk => by
    have l := hl₁ k hk
    refine ⟨by rw [t4_fields hz hE.stk hf₂ hk (by decide) (by decide)]; exact l.f16,
      by rw [t4_fields hz hE.stk hf₂ hk (by decide) (by decide)]; exact l.f20,
      by rw [t4_fields hz hE.stk hf₂ hk (by decide) (by decide)]; exact l.f24,
      by rw [t4_fields hz hE.stk hf₂ hk (by decide) (by decide)]; exact l.f28, ?_⟩
    have e := hout k hk
    rw [show 1024 + k * 128 = Layout.laneA k by rw [laneA_eq]; omega_using [], laneA_msg (hb₁.env hz) hk l,
      Env.keyA (hb₁.env hz)] at e
    rw [cv, chainAt_zero hz h16 (env_pk (hb₁.env hz)) (by omega_using [hkp, hk])]
    exact e
  refine WP.seq ?_
  simp only [Wots.hashType]
  refine WP.block_append (WP.mono (wp_range_flatMap 4 (P := fun j t => Base hE t ∧
      (∀ g ∉ TMP, t.gpr g = t₂.gpr g) ∧
      (∀ k < 4, (k < j → LaneA p t.mem S k WOTS_HASH (kp + k) i 0 (cv p skSeed pkSeed a16 kp k i 0)) ∧
        (j ≤ k → LaneA p t.mem S k WOTS_PRF (kp + k) i 0 (cv p skSeed pkSeed a16 kp k i 0))) ∧
      Frame ((List.range 4).map (laneR p S)) t₂.mem t.mem)
    ⟨hb₂, fun _ _ => rfl, fun k hk => ⟨fun h => absurd h (by omega_using []), fun _ => hl₂ k hk⟩, Frame.refl _ _⟩
    fun j hj t ht => ?_) fun t₃ ht₃ => ?_)
  · simp only [Layout.adrsOff]
    rw [← List.append_nil (setField .s2 (Layout.laneA j + p.n + 16) 0)]
    refine setField_base hE ht.1 (by decide) (by have := laneA_lt hz hj (o := 16) (by omega_using []); omega_using [this])
      (fieldA_s2 hE ht.1 _) (tailA_of hz hj (by decide) (by decide)) (laneA_al hz (by decide))
      fun t' b' g' y' f' => ?_
    refine WP.block_nil ⟨b', fun g hg => by rw [g'.gpr g (ntm hg), ht.2.1 g hg], fun k hk => ⟨fun hk' => ?_, fun hk' => ?_⟩,
      ht.2.2.2.trans (f'.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, hlR hj, la_sub (by omega_using []) (by omega_using [hn])⟩)⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h' | rfl
      · exact ((ht.2.2.1 k hk).1 h').keep' hz f' hj hk (by omega_using [h']) (by omega_using []) (by omega_using [hn])
      · exact ((ht.2.2.1 k hk).2 (Nat.le_refl _)).set16 hz hk f' y'
    · exact ((ht.2.2.1 k hk).2 (by omega_using [hk'])).keep' hz f' hj hk (by omega_using [hk']) (by omega_using [])
        (by omega_using [hn])
  refine wp_li (imm := 0) (by decide) fun t₄ u₄ => WP.block_nil (kk t₄ ?_)
  obtain ⟨hb₃, hg₃, hl₃, hf₃⟩ := ht₃
  have hf : Frame ((List.range 4).map (laneR p S)) t₃.mem t₄.mem := by rw [u₄.mem]; exact Frame.refl _ _
  refine ⟨hb₃.only (upd_only u₄) (by decide),
    by rw [u₄.other _ (by decide), hg₃ _ (by decide), hg₂ _ preserved_s4, hg₁ _ (by decide), hr4],
    by rw [u₄.gpr], fun k hk => ⟨0, by rw [u₄.mem]; exact (hl₃ k hk).1 hk⟩,
    (((frame_AZ hf₁ sub_AZ_lanes).trans (frame_AZ hf₂ (sub_AZ_t4 hz))).trans (frame_AZ hf₃ sub_AZ_lanes)).trans
      (frame_AZ hf sub_AZ_lanes), ?_⟩
  rw [ite_eq_right (fun h => absurd h.2 (by omega_using [])),
    sig_lanes hE hz hi hf, sig_lanes hE hz hi hf₃, sig_t4 hE hz (Or.inl ⟨rfl, rfl⟩) hi hf₂, sig_lanes hE hz hi hf₁]

/-! ## A step of the chains -/

/-- A loop's condition, `t0 ≠ 0`, for `t0 = a - b`. -/
theorem eval_nz {s : State} {a b : Nat} (h : s.gpr .t0 = BitVec.ofNat 64 a - BitVec.ofNat 64 b) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) : isa.eval (.nonzero .t0) s = some (!decide (a = b)) := by
  rw [eval_nonzero, h, sub_ne_zero ha hb]

theorem sig_step (P : Prop) [Decidable P] {d j : Nat} (f : Nat → List Byte) (Y : List Byte) :
    (if P ∧ j = d then f j else if P ∧ d < j then f d else Y) = if P ∧ d < j + 1 then f d else Y := by
  by_cases hP : P
  · by_cases h₁ : j = d
    · subst h₁; simp [hP]
    · by_cases h₂ : d < j
      · simp [hP, h₁, h₂, show d < j + 1 by omega_using [h₂]]
      · simp [hP, h₁, h₂, show ¬ d < j + 1 by omega_using [h₁, h₂]]
  · simp [hP]

/-- A step's capture and hash addresses `j`. -/
theorem stepPre_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {m₀ : Mem} {i j : Nat}
    (hi : i < p.len) (hj : j < 15) {t : State} (h : StepInv hE m₀ i j t) :
    WP isa (.seq (Wots.capture (L p)) (.block (Wots.hashAdrs (L p)))) t (fun t₂ => ∃ t₁ : State,
      (Base hE t₁ ∧ (∀ g ∉ TMP, t₁.gpr g = t.gpr g) ∧
        sigC p t₁.mem sig i = (if InR kp idx ∧ j = digitAt σ.mem S i then
          wotsChainAt p skSeed pkSeed a16 idx i j else sigC p t.mem sig i) ∧
        Frame [⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩] t.mem t₁.mem) ∧
      (Base hE t₂ ∧ (∀ g ∉ TMP, t₂.gpr g = t₁.gpr g) ∧
        (∀ k < 4, LaneA p t₂.mem S k WOTS_HASH (kp + k) i j (cv p skSeed pkSeed a16 kp k i j)) ∧
        Frame ((List.range 4).map (laneR p S)) t₁.mem t₂.mem)) := by
  have hn := hz.n32
  have hlR : ∀ {k : Nat}, k < 4 → laneR p S k ∈ (List.range 4).map (laneR p S) := fun hk =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩
  refine WP.seq (WP.mono (capture_ok hE hz hi (by omega_using [hj]) h.base h.s4 h.s5 fun k hk => by
      obtain ⟨_, l⟩ := h.lanes k hk; exact l.msg) fun t₁ ⟨hb₁, hg₁, hs₁, hf₁⟩ => ?_)
  have hl₁ : ∀ k < 4, ∃ h', LaneA p t₁.mem S k WOTS_HASH (kp + k) i h' (cv p skSeed pkSeed a16 kp k i j) := by
    intro k hk
    obtain ⟨h', l⟩ := h.lanes k hk
    have e : ∀ o l, 16 ≤ o → o + l ≤ p.n + 32 → la p t₁.mem S k o l = la p t.mem S k o l := fun o l h₁ h₂ =>
      bytesAt_frame hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hE.dsig (o := i * p.n) (l := p.n) (by omega_using [lenN hi])
          (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn, h₂])).symm) (by omega_using [h₂, hn])
    exact ⟨h', by rw [e 16 4 (by decide) (by omega_using [hn])]; exact l.f16,
      by rw [e 20 4 (by decide) (by omega_using [hn])]; exact l.f20,
      by rw [e 24 4 (by decide) (by omega_using [hn])]; exact l.f24,
      by rw [e 28 4 (by decide) (by omega_using [hn])]; exact l.f28,
      by rw [e 32 p.n (by decide) (by omega_using [])]; exact l.msg⟩
  have hbp₁ : t₁.gpr .s5 = BitVec.ofNat 64 j := by rw [hg₁ _ (by decide), h.s5]
  have hjv : (t₁.gpr .s5).toNat = j := by rw [hbp₁, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj])]
  simp only [Wots.hashAdrs]
  refine WP.mono (wp_range_flatMap 4 (P := fun j' u => Base hE u ∧ (∀ g ∉ TMP, u.gpr g = t₁.gpr g) ∧
      (∀ k < 4, (k < j' → LaneA p u.mem S k WOTS_HASH (kp + k) i j (cv p skSeed pkSeed a16 kp k i j)) ∧
        (j' ≤ k → ∃ h', LaneA p u.mem S k WOTS_HASH (kp + k) i h' (cv p skSeed pkSeed a16 kp k i j))) ∧
      Frame ((List.range 4).map (laneR p S)) t₁.mem u.mem)
    ⟨hb₁, fun _ _ => rfl, fun k hk => ⟨fun h' => absurd h' (by omega_using []), fun _ => hl₁ k hk⟩, Frame.refl _ _⟩
    fun j' hj' u hu => ?_) fun t₂ ht₂ => ⟨t₁, ⟨hb₁, hg₁, hs₁, hf₁⟩,
      ⟨ht₂.1, ht₂.2.1, fun k hk => (ht₂.2.2.1 k hk).1 hk, ht₂.2.2.2⟩⟩
  simp only [Layout.adrsOff]
  rw [← List.append_nil (setFieldR .s2 (Layout.laneA j' + p.n + 28) .s5)]
  refine setFieldR_base hE hu.1 (by decide) (by decide)
    (by have := laneA_lt hz hj' (o := 28) (by omega_using []); omega_using [this])
    (fieldA_s2 hE hu.1 _) (tailA_of hz hj' (by decide) (by decide)) fun u' b' g' y' f' => ?_
  rw [hu.2.1 _ (by decide), hjv] at y'
  refine WP.block_nil ⟨b', fun g hg => by rw [g'.gpr g (ntm hg), hu.2.1 g hg], fun k hk => ⟨fun hk' => ?_, fun hk' => ?_⟩,
    hu.2.2.2.trans (f'.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, hlR hj', la_sub (by omega_using []) (by omega_using [hn])⟩)⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h' | rfl
    · exact ((hu.2.2.1 k hk).1 h').keep' hz f' hj' hk (by omega_using [h']) (by omega_using []) (by omega_using [hn])
    · obtain ⟨_, l⟩ := (hu.2.2.1 k hk).2 (Nat.le_refl _)
      exact l.set28 hz hk f' y'
  · obtain ⟨h', l⟩ := (hu.2.2.1 k hk).2 (by omega_using [hk'])
    exact ⟨h', l.keep' hz f' hj' hk (by omega_using [hk']) (by omega_using []) (by omega_using [hn])⟩

/-- A step: the capture, the hash addresses `j`, `F`, and `j + 1`. -/
theorem step_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t4 : Prog isa} (hv : T4Ok p t4)
    (hd : sdepth t4 ≤ t4Stack) (name : String) {m₀ : Mem} {i j : Nat} (hi : i < p.len) (hj : j < 15) {t : State}
    (h : StepInv hE m₀ i j t) :
    WP isa (Wots.stepBody (L p) name t4) t (fun t' => StepInv hE m₀ i (j + 1) t' ∧
      t'.gpr .t0 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 15) := by
  have hn := hz.n32
  have h16 := env_a16 hE.env
  refine WP.seq (WP.mono (stepPre_ok hE hz hi hj h) fun t₂ ⟨t₁, ⟨hb₁, hg₁, hs₁, hf₁⟩, ht₂⟩ => ?_)
  have hbp₁ : t₁.gpr .s5 = BitVec.ofNat 64 j := by rw [hg₁ _ (by decide), h.s5]
  obtain ⟨hb₂, hg₂, hl₂, hf₂⟩ := ht₂
  refine WP.seq (tcall_ok hE hz hv hd name (o := 1024) (st := 128) (len := 2 * p.n + 32) (Or.inl ⟨rfl, rfl⟩)
    (by omega_using []) (by have := hz.n8; omega_using [this]) (by omega_using [hn]) hz.fok.lenF hb₂
    fun t₃ hb₃ hg₃ hout hf₃ => ?_)
  have hl₃ : ∀ k < 4, LaneA p t₃.mem S k WOTS_HASH (kp + k) i j (cv p skSeed pkSeed a16 kp k i (j + 1)) :=
    fun k hk => by
    have l := hl₂ k hk
    refine ⟨by rw [t4_fields hz hE.stk hf₃ hk (by decide) (by decide)]; exact l.f16,
      by rw [t4_fields hz hE.stk hf₃ hk (by decide) (by decide)]; exact l.f20,
      by rw [t4_fields hz hE.stk hf₃ hk (by decide) (by decide)]; exact l.f24,
      by rw [t4_fields hz hE.stk hf₃ hk (by decide) (by decide)]; exact l.f28, ?_⟩
    have e := hout k hk
    rw [show 1024 + k * 128 = Layout.laneA k by rw [laneA_eq]; omega_using [], laneA_msg (hb₂.env hz) hk l,
      Env.keyA (hb₂.env hz)] at e
    rw [cv, chainAt_succ hz h16 (env_pk (hb₂.env hz))]
    exact e
  refine wp_addi (imm := 1) (by decide) fun t₄ u₄ => wp_subi (imm := 15) (by decide) fun t₅ u₅ => WP.block_nil ?_
  have hbp₄ : t₄.gpr .s5 = BitVec.ofNat 64 (j + 1) := by
    rw [u₄.gpr, hg₃ _ preserved_s5, hg₂ _ (by decide), hbp₁, ← BitVec.ofNat_add]
  have hm₅ : t₅.mem = t₃.mem := by rw [u₅.mem, u₄.mem]
  refine ⟨⟨hb₃.regs hm₅ (by rw [u₅.rd, u₄.rd]) (by rw [u₅.wr, u₄.wr]) (by rw [u₅.sp, u₄.sp]) fun g hg => by
      rw [u₅.other g (ne_of_mem hg (by decide)), u₄.other g (ne_of_mem hg (by decide))],
    by rw [u₅.other _ (by decide), u₄.other _ (by decide), hg₃ _ preserved_s4, hg₂ _ (by decide),
      hg₁ _ (by decide), h.s4],
    by rw [u₅.other _ (by decide), hbp₄], fun k hk => ⟨j, by rw [hm₅]; exact hl₃ k hk⟩, ?_, ?_⟩, ?_⟩
  · rw [hm₅]
    exact ((h.fr.trans (frame_AZ hf₁ sub_AZ_sig)).trans (frame_AZ hf₂ sub_AZ_lanes)).trans
      (frame_AZ hf₃ (sub_AZ_t4 hz))
  · rw [hm₅, sig_t4 hE hz (Or.inl ⟨rfl, rfl⟩) hi hf₃, sig_lanes hE hz hi hf₂, hs₁, h.sigc]
    exact sig_step _ (fun x => wotsChainAt p skSeed pkSeed a16 idx i x) _
  · rw [u₅.gpr, hbp₄]

/-- The 15 steps of chain `i`. -/
theorem steps_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t4 : Prog isa} (hv : T4Ok p t4)
    (hd : sdepth t4 ≤ t4Stack) (name : String) {m₀ : Mem} {i : Nat} (hi : i < p.len) {t : State}
    (h : StepInv hE m₀ i 0 t) :
    WP isa (.loop (Wots.stepBody (L p) name t4) (.nonzero .t0)) t (StepInv hE m₀ i 15) := by
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ 15 ∧ StepInv hE m₀ i (15 - n) u)
    (fun n u hu => ?_) 15 t ⟨by decide, by decide, by rw [Nat.sub_self]; exact h⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine WP.mono (step_ok hE hz hv hd name hi (by omega_using [h₁]) hu) fun u' ⟨hu', h9⟩ => ?_
  have ev := eval_nz h9 (by omega_using [h₂]) (by decide)
  by_cases e : 15 - n + 1 = 15
  · rw [e] at hu'
    exact Or.inl ⟨by rw [ev, decide_eq_true e]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [ev, decide_eq_false e]; rfl, n - 1, by omega_using [h₁],
      ⟨by omega_using [e, h₁, h₂], by omega_using [h₂], ?_⟩⟩
    rw [show 15 - (n - 1) = 15 - n + 1 by omega_using [h₁, h₂, e]]; exact hu'

end VG.Proof.SlhDsa.RISCV64.Wots4
