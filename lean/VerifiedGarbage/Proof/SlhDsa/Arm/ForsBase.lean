module

-- separate module: FORS's layout, entry facts and prologue, apart from the leaves so that the parts of FORS's proof build in parallel.

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsBase
public import VerifiedGarbage.Proof.SlhDsa.Arm.WotsBase
public import VerifiedGarbage.Proof.SlhDsa.ForsSpec
public import VerifiedGarbage.Impl.SlhDsa.Arm.Fors
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `forsSign`, its parameters, invariant and prologue

`forsSign(scratch = r0, sig = r1, kp = r2)` (`Impl/SlhDsa/Arm/Fors.lean`),
as on AArch64 (`Proof/SlhDsa/AArch64/Fors*.lean`). Here: the facts of the
parameter sets the proof uses (`FP`), those of the entry state (`Entry`),
what holds at every point after the prologue (`Base`: `scratch` in `r4`,
`kp` in `r5`, the caller's registers in frame 2, the indices at `oFidx`,
`PK.seed`, the tree's address and `SK.seed`, and memory changed only in the
contract's changes and the signature), the regions the steps may write
(`WOk`), and the prologue: the saves, the indices (`index_ok`, whose value
is `base_2b(md, a, k)`'s, `VerifyFors.ix_eq`), the trees' counters
(`front_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.VerifyFors (Ix ix_lt index_val ix_eq IP rB)

/-! ## The parameter sets -/

/-- The height of the subtrees. -/
abbrev sh (a : Nat) : Nat := Impl.SlhDsa.Arm.Fors.s a

/-- The bytes of a tree's part of the signature. -/
abbrev tsl (p : Params) : Nat := (p.a + 1) * p.n

/-- What the proof uses of a parameter set. -/
structure FP (p : Params) : Prop where
  vp : VP p
  sz : Wots4.Sz p
  s6 : 6 ≤ sh p.a
  s9 : sh p.a ≤ 9
  sa : sh p.a ≤ p.a
  as5 : p.a - sh p.a ≤ 5
  ka : p.k * 2 ^ p.a ≤ 2 ^ 19
  kb : p.k * p.n + p.n + 32 ≤ 2208
  kl : p.k * tsl p ≤ 16384

theorem FP.of {p : Params} (h : VSet p) : FP p := by
  refine ⟨VP.of h, Wots4.Sz.of4 h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rcases h with rfl | rfl | rfl | rfl <;> decide

variable {p : Params}

theorem FP.n32 (h : FP p) : p.n ≤ 32 := h.vp.n32
theorem FP.n16 (h : FP p) : 16 ≤ p.n := h.vp.n16
theorem FP.n4 (h : FP p) : 4 * (p.n / 4) = p.n := h.vp.nw
theorem FP.k33 (h : FP p) : p.k ≤ 33 := h.vp.k
theorem FP.a14 (h : FP p) : p.a ≤ 14 := h.vp.a

theorem sigLen_eq (p : Params) : p.forsSigLen = p.k * tsl p := by
  simp only [Params.forsSigLen, tsl]; rw [Nat.add_comm 1 p.a, Nat.mul_assoc]

theorem FP.sigLen (h : FP p) : p.forsSigLen ≤ 16384 := by rw [sigLen_eq]; exact h.kl

/-- `2^s` is a multiple of 4. -/
theorem FP.pow_s4 (h : FP p) : 2 ^ sh p.a % 4 = 0 := by
  have : 2 ^ sh p.a = 2 ^ (sh p.a - 2) * 4 := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by have := h.s6; omega)]
  rw [this, Nat.mul_mod_left]

theorem FP.pow_s (h : FP p) : 2 ^ sh p.a ≤ 512 :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) h.s9) (by decide)

theorem FP.pow_s64 (h : FP p) : 64 ≤ 2 ^ sh p.a :=
  Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h.s6)

theorem FP.pow_as (h : FP p) : 2 ^ (p.a - sh p.a) ≤ 32 :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) h.as5) (by decide)

theorem FP.pow_a (h : FP p) : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) h.a14

/-- `2^a = 2^(a-s)·2^s`. -/
theorem pow_split (p : Params) (h : sh p.a ≤ p.a) : 2 ^ p.a = 2 ^ (p.a - sh p.a) * 2 ^ sh p.a := by
  rw [← Nat.pow_add, Nat.sub_add_cancel h]

theorem FP.tsl_le (h : FP p) : tsl p ≤ 480 := Nat.mul_le_mul (show p.a + 1 ≤ 15 by have := h.a14; omega) h.n32

/-- A tree's part of the signature, in it. -/
theorem part_le {t : Nat} (ht : t < p.k) : t * tsl p + tsl p ≤ p.k * tsl p := by
  have := Nat.mul_le_mul_right (tsl p) (show t + 1 ≤ p.k by omega); rw [Nat.succ_mul] at this; exact this

/-- A range of tree `t`'s part of the signature, in the signature. -/
theorem part_in {t o l : Nat} (ht : t < p.k) (h : o + l ≤ tsl p) :
    t * tsl p + o + l ≤ p.forsSigLen := by
  have := part_le (p := p) ht; rw [sigLen_eq]; omega_using [this, h]

/-- The private key value part of tree `t`. -/
theorem sk_in {t : Nat} (ht : t < p.k) : t * tsl p + p.n ≤ p.forsSigLen := by
  have := part_in (o := 0) (l := p.n) ht (by simp only [tsl]; rw [Nat.add_mul]; omega_using [])
  omega_using [this]

/-! ## The layout, as numbers -/

theorem oSave2_eq (i : Nat) : Layout.oSave 2 i = 1152 + 4 * i := rfl
theorem oFidx_eq : Layout.oFidx = 1728 := rfl
theorem oDigest_eq : Layout.oDigest = 1472 := rfl
theorem oMsg_eq : Layout.oMsg = 1664 := rfl
theorem oRoots_eq : Layout.oRoots = 28736 := rfl
theorem oFrame3_eq : Layout.oFrame 3 = 1216 := rfl
theorem oVar3_eq (i : Nat) : Layout.oVar 3 i = 1256 + 4 * i := rfl
theorem var_eq (i : Nat) : Impl.SlhDsa.Arm.Tree.var i = 1256 + 4 * i := rfl

/-- Arithmetic on the layout's offsets. -/
macro "flay" : tactic => `(tactic| ((try simp only [rB, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB,
  Layout.strideA, Layout.strideB, Layout.oFidx, Layout.oMsg, Layout.oDigest, Layout.oSave, Layout.oFrame,
  Layout.oVars, Layout.frameLen, Layout.oN, Layout.workLen, workUsed, scratchLen, Layout.oRoots, Layout.nodeSlots,
  Wots4.oSigTmp_eq, Layout.oSkSeed, Layout.oKeys, Layout.oVar, Layout.oDigits, Layout.msgOff, Layout.adrsOff,
  Impl.SlhDsa.Arm.Tree.var]) <;> omega))

/-! ## The entry state -/

/-- The signature's region. -/
abbrev sigR (p : Params) (SG : BitVec 32) : Region := ⟨State.addr SG, p.forsSigLen⟩

/-- What the proof uses of the entry state `σ`. -/
structure Entry (p : Params) (σ : State) (S SG : BitVec 32) (KP : Nat) (pk a16 sk : List Byte) : Prop where
  r0 : σ.gpr .r0 = S
  r1 : σ.gpr .r1 = SG
  r2 : σ.gpr .r2 = BitVec.ofNat 32 KP
  kp : KP < 2 ^ 32
  reg : Regions σ S [] (sigR p SG)
  env : Env p σ.mem S pk a16
  sk : SkAt p σ.mem S sk

variable {σ : State} {S SG : BitVec 32} {KP : Nat} {pk a16 sk : List Byte}

namespace Entry

variable (hE : Entry p σ S SG KP pk a16 sk)
include hE

theorem scr_fit : S.toNat + 65536 ≤ 2 ^ 32 := by have := hE.reg.scr_fit; simpa [scratchLen] using this

theorem sig_fit : SG.toNat + p.forsSigLen ≤ 2 ^ 32 := by
  have := hE.reg.out_fit; simp only at this; rwa [Wots4.addr_toNat] at this

theorem scr_mem {u : State} (hw : u.wr = σ.wr) : (⟨State.addr S, 65536⟩ : Region) ∈ u.wr := by
  rw [hw, hE.reg.wr_eq]; exact List.mem_cons_self ..

theorem sig_mem {u : State} (hw : u.wr = σ.wr) : sigR p SG ∈ u.wr := by
  rw [hw, hE.reg.wr_eq]; simp

/-- A range of the signature is writable. -/
theorem inSig {u : State} (hw : u.wr = σ.wr) {o n : Nat} (h : o + n ≤ p.forsSigLen) (hn : 0 < n) :
    InRegions u.wr (at' SG o) n :=
  ⟨sigR p SG, hE.sig_mem hw, Offset.contains_base _ h (by have hf := hE.sig_fit; omega_using [hf, h, hn])⟩

/-- A range of the signature and one of `scratch` below `oSigTmp`. -/
theorem dsig {o l a m : Nat} (hl : o + l ≤ p.forsSigLen) (ha : a + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨at' SG o, l⟩ ⟨at' S a, m⟩ :=
  (hE.reg.out_scr.sub_left (Offset.sub_base _ hl)).sub_right (Offset.sub_base _ ha)

/-- `sig + o` (32 bits) does not wrap. -/
theorem sig_at {o d : Nat} (h : o < p.forsSigLen) : at' (SG + BitVec.ofNat 32 o) d = at' SG (o + d) :=
  Wots4.at'_reg d (by have := hE.sig_fit; omega_using [this, h])

theorem sig_toNat {o : Nat} (h : o < p.forsSigLen) : (SG + BitVec.ofNat 32 o).toNat = SG.toNat + o :=
  Wots4.toNat_reg (by have := hE.sig_fit; omega_using [this, h])

theorem scr_at {o d : Nat} (h : o + d < 65536) : at' (S + BitVec.ofNat 32 o) d = at' S (o + d) :=
  Wots4.at'_reg d (by have := hE.scr_fit; omega_using [this, h])

theorem scr_toNat {o : Nat} (h : o < 65536) : (S + BitVec.ofNat 32 o).toNat = S.toNat + o :=
  Wots4.toNat_reg (by have := hE.scr_fit; omega_using [this, h])

end Entry

/-! ## The regions the steps write -/

/-- The words `Base` keeps that the contract's changes contain: frame 2's
saves and the indices. -/
abbrev prot (S : BitVec 32) : List Region := [⟨at' S 1152, 36⟩, ⟨at' S 1728, 132⟩]

/-- What may change: the contract's changes and the signature. -/
abbrev fch (p : Params) (S SG : BitVec 32) : List Region := changes p S ++ [sigR p SG]

/-- A region a step after the prologue may write. -/
def WOk (p : Params) (S SG : BitVec 32) (r : Region) : Prop :=
  (∃ R ∈ fch p S SG, Region.Sub r R) ∧ ∀ q ∈ prot S, Region.Disjoint r q

theorem wok_mono {S SG : BitVec 32} {r r' : Region} (h : WOk p S SG r') (hs : Region.Sub r r') : WOk p S SG r :=
  ⟨let ⟨R, hR, hs'⟩ := h.1; ⟨R, hR, fun x hx => hs' x (hs x hx)⟩, fun q hq => (h.2 q hq).sub_left hs⟩

/-- A part of `scratch` in one of the changes, outside `prot`. -/
theorem wok_scr {S SG : BitVec 32} {R : Region} (hR : R ∈ changes p S) {o l : Nat} (hs : Region.Sub ⟨at' S o, l⟩ R)
    (h₁ : o + l ≤ 1152 ∨ 1188 ≤ o) (h₂ : o + l ≤ 1728 ∨ 1860 ≤ o) (hl : o + l ≤ 65536) :
    WOk p S SG ⟨at' S o, l⟩ := by
  refine ⟨⟨R, List.mem_append_left _ hR, hs⟩, fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact disj_scr S (by omega_using [h₁]) hl (by decide)
  · exact disj_scr S (by omega_using [h₂]) hl (by decide)

section
variable (hP : FP p) (S SG : BitVec 32)
include hP

theorem wok_laneA {k o l : Nat} (hk : k < 4) (h₁ : p.n + 16 ≤ o) (h₂ : o + l ≤ 128) :
    WOk p S SG ⟨at' S (Layout.laneA k + o), l⟩ := by
  have hn := hP.n32
  refine wok_scr (VerifyFors.laneA_tail_mem S hk) (sub_scr S (by omega_using [h₁]) ?_) (.inr (by flay))
    (.inr (by flay)) (by flay)
  simp only [Layout.strideA]; omega_using [h₂, hn]

theorem wok_laneB0 {o l : Nat} (h₁ : p.n + 16 ≤ o) (h₂ : o + l ≤ 2208) :
    WOk p S SG ⟨at' S (Layout.laneB 0 + o), l⟩ := by
  have hn := hP.n32
  refine wok_scr (VerifyFors.laneB_tail_mem S (k := 0) (by decide)) (sub_scr S (by omega_using [h₁]) ?_)
    (.inr (by flay)) (.inr (by flay)) (by flay)
  simp only [Layout.strideB]; omega_using [h₂, hn]

omit hP in
theorem wok_work {o l : Nat} (h : o + l ≤ workUsed) : WOk p S SG ⟨at' S o, l⟩ := by
  refine wok_scr (VerifyFors.work_mem S) (by rw [← at0]; exact sub_scr S (Nat.zero_le _) (by omega_using [h]))
    (.inl (by simp only [workUsed] at h; omega_using [h])) (.inl (by simp only [workUsed] at h; omega_using [h]))
    (by simp only [workUsed] at h; omega_using [h])

omit hP in
theorem wok_frame3 {o l : Nat} (h₁ : 1216 ≤ o) (h₂ : o + l ≤ 1280) : WOk p S SG ⟨at' S o, l⟩ :=
  wok_scr (R := ⟨at' S Layout.oVars, 4 * Layout.frameLen⟩)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (sub_scr S (by flay) (by flay)) (.inr (by omega_using [h₁])) (.inl (by omega_using [h₂])) (by omega_using [h₂])

omit hP in
theorem wok_nodes {o l : Nat} (h₁ : 12096 ≤ o) (h₂ : o + l ≤ 28736) : WOk p S SG ⟨at' S o, l⟩ :=
  wok_scr (R := ⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (sub_scr S (by flay) (by flay)) (.inr (by omega_using [h₁])) (.inr (by omega_using [h₁])) (by omega_using [h₂])

omit hP in
theorem wok_roots {o l : Nat} (h₁ : 28736 ≤ o) (h₂ : o + l ≤ 29760) : WOk p S SG ⟨at' S o, l⟩ :=
  wok_scr (R := ⟨at' S Layout.oRoots, 1024⟩)
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (sub_scr S (by flay) (by flay)) (.inr (by omega_using [h₁])) (.inr (by omega_using [h₁])) (by omega_using [h₂])

omit hP in
theorem wok_msg {o l : Nat} (h₁ : 1664 ≤ o) (h₂ : o + l ≤ 1728) : WOk p S SG ⟨at' S o, l⟩ :=
  wok_scr (R := ⟨at' S Layout.oMsg, 64⟩)
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))) (sub_scr S (by flay) (by flay)) (.inr (by omega_using [h₁])) (.inl (by omega_using [h₂]))
    (by omega_using [h₂])

end

theorem wok_sig (hE : Entry p σ S SG KP pk a16 sk) {o l : Nat} (h : o + l ≤ p.forsSigLen) :
    WOk p S SG ⟨at' SG o, l⟩ := by
  refine ⟨⟨sigR p SG, List.mem_append_right _ (List.mem_singleton_self _), Offset.sub_base _ h⟩, fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact hE.dsig h (by flay)
  · exact hE.dsig h (by flay)

/-- The changes and the signature leave a part of `scratch` they do not
contain. -/
theorem fch_disj (hE : Entry p σ S SG KP pk a16 sk) {o l : Nat}
    (hc : ∀ r ∈ changes p S, Region.Disjoint ⟨at' S o, l⟩ r) (hl : o + l ≤ Layout.oSigTmp) :
    ∀ r ∈ fch p S SG, Region.Disjoint ⟨at' S o, l⟩ r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hc r hr
  · rw [List.mem_singleton.mp hr]
    have := (hE.dsig (o := 0) (l := p.forsSigLen) (by omega_using []) hl).symm
    rwa [at0] at this

/-- The bytes of `scratch` outside the changes and the signature, across
writes of regions that `WOk` allows. -/
theorem keep_wok {W : List Region} {m m' : Mem} (hf : Frame W m m') (hW : ∀ r ∈ W, WOk p S SG r) {o l : Nat}
    (hd : ∀ r ∈ fch p S SG, Region.Disjoint ⟨at' S o, l⟩ r) (hl : l ≤ 65536) :
    bytesAt m' (at' S o) l = bytesAt m (at' S o) l :=
  bytesAt_keep hf (fun r hr => by
    obtain ⟨R, hR, hs⟩ := (hW r hr).1
    exact (hd R hR).sub_right hs) hl

/-- … and the words of `prot`. -/
theorem keepW_wok {W : List Region} {m m' : Mem} (hf : Frame W m m') (hW : ∀ r ∈ W, WOk p S SG r) {o : Nat}
    (hd : ∃ q ∈ prot S, Region.Sub ⟨at' S o, 4⟩ q) : m'.readW (at' S o) 32 = m.readW (at' S o) 32 :=
  readW_keep hf fun r hr => by
    obtain ⟨q, hq, hs⟩ := hd
    exact ((hW r hr).2 q hq).symm.sub_left hs

theorem frame_wok {W : List Region} {m m' : Mem} (hf : Frame W m m') (hW : ∀ r ∈ W, WOk p S SG r) :
    Frame (fch p S SG) m m' :=
  hf.sub fun r hr => (hW r hr).1

/-! ## What holds after the prologue -/

/-- The registers the code saves in frame 2. -/
abbrev saved : List Reg := Impl.SlhDsa.Arm.Fors.saved

/-- What holds at every point of the code after the prologue, from the
entry state `σ`. -/
structure Base (hE : Entry p σ S SG KP pk a16 sk) (u : State) : Prop where
  rd : u.rd = σ.rd
  wr : u.wr = σ.wr
  sp : u.sp = σ.sp
  r4 : u.gpr .r4 = S
  r5 : u.gpr .r5 = BitVec.ofNat 32 KP
  env : Env p u.mem S pk a16
  sk : bytesAt u.mem (at' S Layout.oSkSeed) p.n = sk
  saved : ∀ i < 9, u.mem.readW (at' S (1152 + 4 * i)) 32 = σ.gpr (saved.getD i .r4)
  fidx : ∀ i < p.k, u.mem.readW (at' S (1728 + 4 * i)) 32 = BitVec.ofNat 32 (Ix p σ.mem S i)
  frame : Frame (fch p S SG) σ.mem u.mem

/-- The lanes' `PK.seed` and address are outside the changes and the signature. -/
theorem env_fch (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {W : List Region} {m m' : Mem} (hf : Frame W m m')
    (hW : ∀ r ∈ W, WOk p S SG r) (henv : Env p m S pk a16) : Env p m' S pk a16 := by
  have hn := hP.n32
  have split : ∀ o, o + p.n + 16 ≤ Layout.oSigTmp → (∀ r ∈ changes p S, Region.Disjoint ⟨at' S o, p.n + 16⟩ r) →
      bytesAt m' (at' S o) p.n = bytesAt m (at' S o) p.n ∧
        bytesAt m' (at' S (o + p.n)) 16 = bytesAt m (at' S (o + p.n)) 16 := fun o ho hc => by
    have h := keep_wok hf hW (fch_disj hE hc (by omega_using [ho])) (by omega_using [hn])
    rw [bytesAt_add, bytesAt_add m] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [bytesAt_length, bytesAt_length])
    exact ⟨h₁, by rw [at'_add]; exact h₂⟩
  have kA := fun k (hk : k < 4) => split _ (by flay) (lane_disjA hP.vp S hk)
  have kB := fun k (hk : k < 4) => split _ (by flay) (lane_disjB hP.vp S hk)
  have kM := keep_wok hf hW (fch_disj hE (mid_changes hP.vp S) (by decide))
    (show 32 ≤ 65536 by decide)
  exact ⟨fun k hk => (kA k hk).1.trans (henv.seedA k hk), fun k hk => (kB k hk).1.trans (henv.seedB k hk),
    fun k hk => (kA k hk).2.trans (henv.adrsA k hk), fun k hk => (kB k hk).2.trans (henv.adrsB k hk),
    by rw [kM]; exact henv.mid⟩

/-- `SK.seed` is outside the changes and the signature. -/
theorem sk_fch (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {W : List Region} {m m' : Mem} (hf : Frame W m m')
    (hW : ∀ r ∈ W, WOk p S SG r) : bytesAt m' (at' S Layout.oSkSeed) p.n = bytesAt m (at' S Layout.oSkSeed) p.n := by
  have hn := hP.n32
  refine keep_wok hf hW (fch_disj hE (fun r hr => ?_) (by flay)) (by omega_using [hn])
  simp only [changes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | rfl) | hr) | (rfl | rfl | rfl | rfl | rfl))
  · rw [← at0]; exact disj_scr S (.inr (by flay)) (by flay) (by flay)
  · exact disj_scr S (.inr (by flay)) (by flay) (by flay)
  · obtain ⟨k, hk, rfl | rfl⟩ := laneTails_mem hr
    · exact disj_scr S (.inl (by flay)) (by flay) (by flay)
    · exact disj_scr S (.inl (by flay)) (by flay) (by flay)
  · exact disj_scr S (.inl (by flay)) (by flay) (by flay)
  · exact disj_scr S (.inl (by flay)) (by flay) (by flay)
  · exact disj_scr S (.inl (by flay)) (by flay) (by flay)
  · exact disj_scr S (.inl (by flay)) (by flay) (by flay)
  · exact disj_scr S (.inl (by flay)) (by flay) (by flay)

/-- `Base` across a step that writes regions `WOk` allows and keeps `r4`
and `r5`. -/
theorem Base.mono (hP : FP p) {hE : Entry p σ S SG KP pk a16 sk} {u u' : State} (hb : Base hE u)
    (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr) (hsp : u'.sp = u.sp) (h4 : u'.gpr .r4 = u.gpr .r4)
    (h5 : u'.gpr .r5 = u.gpr .r5) {W : List Region} (hf : Frame W u.mem u'.mem) (hW : ∀ r ∈ W, WOk p S SG r) :
    Base hE u' := by
  have hk := hP.k33
  refine ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [h4, hb.r4], by rw [h5, hb.r5],
    env_fch hP hE hf hW hb.env, by rw [sk_fch hP hE hf hW, hb.sk], fun i hi => ?_, fun i hi => ?_,
    hb.frame.trans (frame_wok hf hW)⟩
  · rw [keepW_wok hf hW ⟨_, List.mem_cons_self, sub_scr S (by omega_using []) (by omega_using [hi])⟩]
    exact hb.saved i hi
  · rw [keepW_wok hf hW ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
      sub_scr S (by omega_using []) (by omega_using [hi, hk])⟩]
    exact hb.fidx i hi

/-- `Base` across a step that writes no memory. -/
theorem Base.regs {hE : Entry p σ S SG KP pk a16 sk} {u u' : State} (hb : Base hE u) (hk : Keep u u')
    (hm : u'.mem = u.mem) (h4 : u'.gpr .r4 = u.gpr .r4) (h5 : u'.gpr .r5 = u.gpr .r5) : Base hE u' := by
  refine ⟨by rw [hk.rd, hb.rd], by rw [hk.wr, hb.wr], by rw [hk.sp, hb.sp], by rw [h4, hb.r4], by rw [h5, hb.r5],
    by rw [hm]; exact hb.env, by rw [hm]; exact hb.sk, fun i hi => by rw [hm]; exact hb.saved i hi,
    fun i hi => by rw [hm]; exact hb.fidx i hi, by rw [hm]; exact hb.frame⟩

/-- `Base` across a step that keeps memory, the regions, `sp`, `r4` and `r5`. -/
theorem Base.same {hE : Entry p σ S SG KP pk a16 sk} {u u' : State} (hb : Base hE u) (hrd : u'.rd = u.rd)
    (hwr : u'.wr = u.wr) (hsp : u'.sp = u.sp) (hm : u'.mem = u.mem) (h4 : u'.gpr .r4 = u.gpr .r4)
    (h5 : u'.gpr .r5 = u.gpr .r5) : Base hE u' := by
  refine ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [h4, hb.r4], by rw [h5, hb.r5],
    by rw [hm]; exact hb.env, by rw [hm]; exact hb.sk, fun i hi => by rw [hm]; exact hb.saved i hi,
    fun i hi => by rw [hm]; exact hb.fidx i hi, by rw [hm]; exact hb.frame⟩

/-- `Base` across an update of a register but `r4` and `r5`. -/
theorem Base.upd {hE : Entry p σ S SG KP pk a16 sk} {u u' : State} {d : Reg} {v : BitVec 32} (hb : Base hE u)
    (hu : Upd u u' d v) (h4 : d ≠ .r4) (h5 : d ≠ .r5) : Base hE u' :=
  hb.regs (upd_keep hu) hu.mem (hu.other _ (Ne.symm h4)) (hu.other _ (Ne.symm h5))

/-! ## The prologue -/

/-- Index `t`, from the state `s₁` after the saves (`r4 = scratch`). -/
theorem index_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {s₁ : State} (h4 : s₁.gpr .r4 = S)
    (hw : s₁.wr = σ.wr)
    (hdg : ∀ j < 64, s₁.mem (at' S (Layout.oDigest + j)) = σ.mem (at' S (Layout.oDigest + j)))
    {t : Nat} (ht : t < p.k) (u : State) (hu : IP p σ s₁ t u) :
    WP isa (.block (Impl.SlhDsa.Arm.Fors.index p.a t)) u (IP p σ s₁ (t + 1)) := by
  have hfit := hE.scr_fit
  have ha := hP.vp.a
  have ha1 := hP.vp.a1
  have hk := hP.vp.k
  have hS : σ.gpr .r0 = S := hE.r0
  have hta : t * p.a ≤ 33 * 14 := Nat.mul_le_mul (by omega) ha
  have hwr : (⟨State.addr S, 65536⟩ : Region) ∈ u.wr := by rw [hu.keep.wr]; exact hE.scr_mem hw
  have hr4 : u.gpr .r4 = S := by rw [hu.gpr _ (by decide) (by decide), h4]
  have hm : ∀ j < 64, u.mem (at' S (Layout.oDigest + j)) = σ.mem (at' S (Layout.oDigest + j)) := fun j hj => by
    rw [← hdg j hj]
    have hd : Region.Disjoint ⟨at' S (Layout.oDigest + j), 1⟩ ⟨at' (σ.gpr .r0) Layout.oFidx, 4 * t⟩ := by
      rw [hS]; exact disj_scr S (.inl (by simp only [Layout.oDigest, Layout.oFidx]; omega))
        (by simp only [Layout.oDigest]; omega) (by simp only [Layout.oFidx]; omega)
    exact frame_byte hu.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact hd
  simp only [Impl.SlhDsa.Arm.Fors.index]
  have hq : t * p.a % 8 < 8 := Nat.mod_lt _ (by decide)
  refine wp_ldrb (by simp only [Layout.oDigest]; omega) (by rw [hr4]; exact addr_at' (by simp only [Layout.oDigest]; omega))
    (in_scr' hwr (by simp only [Layout.oDigest]; omega)) fun u₁ v₁ => ?_
  rw [← v₁.other _ (by decide)] at hr4
  refine wp_ldrb (by simp only [Layout.oDigest]; omega) (by rw [hr4]; exact addr_at' (by simp only [Layout.oDigest]; omega))
    (in_scr' (by rw [v₁.wr]; exact hwr) (by simp only [Layout.oDigest]; omega)) fun u₂ v₂ => ?_
  rw [← v₂.other _ (by decide)] at hr4
  refine wp_mov (eval_lsl (by decide)) fun u₃ v₃ => ?_
  rw [← v₃.other _ (by decide)] at hr4
  refine wp_dp (op := .orr) (eval_lsl (by decide)) fun u₄ v₄ => ?_
  rw [← v₄.other _ (by decide)] at hr4
  refine wp_ldrb (by simp only [Layout.oDigest]; omega) (by rw [hr4]; exact addr_at' (by simp only [Layout.oDigest]; omega))
    (in_scr' (by rw [v₄.wr, v₃.wr, v₂.wr, v₁.wr]; exact hwr) (by simp only [Layout.oDigest]; omega)) fun u₅ v₅ => ?_
  rw [← v₅.other _ (by decide)] at hr4
  refine wp_dp (op := .orr) (eval_reg _ _) fun u₆ v₆ => ?_
  rw [← v₆.other _ (by decide)] at hr4
  refine wp_mov (eval_lsl (by omega)) fun u₇ v₇ => ?_
  rw [← v₇.other _ (by decide)] at hr4
  refine wp_mov (eval_lsr (by omega)) fun u₈ v₈ => ?_
  rw [← v₈.other _ (by decide)] at hr4
  have hw8 : InRegions u₈.wr (at' (u₈.gpr .r4) (Layout.oFidx + 4 * t)) 4 := by
    rw [hr4, v₈.wr, v₇.wr, v₆.wr, v₅.wr, v₄.wr, v₃.wr, v₂.wr, v₁.wr]
    exact in_scr hwr (by simp only [Layout.oFidx]; omega)
  refine wp_str' (by simp only [Layout.oFidx]; omega) (by rw [hr4]; simp only [Layout.oFidx]; omega) hw8
    fun u₉ v₉ => WP.block_nil ?_
  have e5 : u₅.gpr .r1 = (u.mem (at' S (Layout.oDigest + t * p.a / 8 + 2))).setWidth 32 := by
    rw [v₅.gpr, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  have e6 : u₆.gpr .r0 = ((u.mem (at' S (Layout.oDigest + t * p.a / 8))).setWidth 32 <<< 16 |||
      (u.mem (at' S (Layout.oDigest + t * p.a / 8 + 1))).setWidth 32 <<< 8) |||
      (u.mem (at' S (Layout.oDigest + t * p.a / 8 + 2))).setWidth 32 := by
    rw [v₆.gpr, e5, v₅.other _ (by decide), v₄.gpr, v₃.gpr, v₃.other _ (by decide), v₂.gpr, v₂.other _ (by decide),
      v₁.gpr, v₁.mem]
    rfl
  have hval : u₈.gpr .r0 = BitVec.ofNat 32 (Ix p σ.mem S t) := by
    rw [v₈.gpr, v₇.gpr, e6, index_val _ _ _ hq ha]
    refine congrArg (BitVec.ofNat 32) (ix_eq hP.vp ht (hm _ (by omega)) (fun _ => ?_) (fun _ => ?_)).symm
    · rw [Nat.add_assoc]; exact hm _ (by omega)
    · rw [Nat.add_assoc]; exact hm _ (by omega)
  have hk8 : Keep u u₈ := (upd_keep v₁).trans ((upd_keep v₂).trans ((upd_keep v₃).trans ((upd_keep v₄).trans
    ((upd_keep v₅).trans ((upd_keep v₆).trans ((upd_keep v₇).trans (upd_keep v₈)))))))
  have hm8 : u₈.mem = u.mem := by rw [v₈.mem, v₇.mem, v₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  have hfw : Frame [⟨at' S (Layout.oFidx + 4 * t), 4⟩] u.mem u₉.mem := by
    rw [v₉.mem, hr4, hm8]; exact frame_writeW32 _ _ _
  refine ⟨fun r h0 h1 => ?_, hu.keep.trans (hk8.trans (mupd_keep v₉)), fun i hi => ?_, ?_⟩
  · rw [v₉.gpr, v₈.other _ h0, v₇.other _ h0, v₆.other _ h0, v₅.other _ h1, v₄.other _ h0, v₃.other _ h0,
      v₂.other _ h1, v₁.other _ h0, hu.gpr r h0 h1]
  · rw [hS]
    by_cases hit : i = t
    · subst hit
      rw [v₉.mem, hr4, Mem.readW_writeW_self32, hval]
    · rw [readW_keep hfw fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact disj_scr _ (by omega) (by simp only [Layout.oFidx]; omega) (by simp only [Layout.oFidx]; omega)]
      have := hu.fidx i (by omega)
      rwa [hS] at this
  · rw [hS]
    have hf := hu.frame
    rw [hS] at hf
    refine (hf.sub fun r hr => ?_).trans (hfw.sub fun r hr => ?_) <;>
      rw [List.mem_singleton.mp hr] <;> refine ⟨_, List.mem_singleton_self _, ?_⟩
    · exact sub_scr _ (Nat.le_refl _) (by omega)
    · exact sub_scr _ (by omega) (by omega)

/-- What the prologue leaves: `Base`, `sig` in `r8`, the tree `t = 0` in `r7`
and `t·2^a = 0` in `r11`. -/
theorem front_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) :
    WP isa (.block (Impl.SlhDsa.Arm.Fors.pro ++ Impl.SlhDsa.Arm.Fors.indices p.a p.k ++
      ([.mov .r7 (.imm 0), .mov .r11 (.imm 0)] : List Instr))) σ (fun u => Base hE u ∧ u.gpr .r8 = SG ∧
        u.gpr .r7 = 0 ∧ u.gpr .r11 = 0) := by
  have hfit := hE.scr_fit
  have hk := hP.k33
  have hn := hP.n32
  refine WP.block_append (WP.block_append ?_)
  unfold Impl.SlhDsa.Arm.Fors.pro Impl.SlhDsa.Arm.saveRegs
  refine WP.block_append (WP.mono (saveRegsAt_ok (b := .r0) (o := Layout.oSave 2 0) (rs := saved) (by decide)
    (by rw [show saved.length = 9 from rfl, hE.r0]; simp only [Layout.oSave, Layout.oFrame, Layout.oVars,
        Layout.frameLen]; omega)
    (by rw [hE.r0]; exact in_scr (hE.scr_mem rfl) (by decide))) fun s₀ h₀ => ?_)
  rw [hE.r0] at h₀
  simp only [Impl.SlhDsa.Arm.mov]
  refine wp_movr fun s₁ u₁ => wp_movr fun s₂ u₂ => wp_movr fun s₃ u₃ => WP.block_nil ?_
  have k3 : Keep σ s₃ := h₀.keep.trans ((upd_keep u₁).trans ((upd_keep u₂).trans (upd_keep u₃)))
  have m3 : s₃.mem = s₀.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have r4 : s₃.gpr .r4 = S := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h₀.gpr, hE.r0]
  have r5 : s₃.gpr .r5 = BitVec.ofNat 32 KP := by
    rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h₀.gpr, hE.r2]
  have r8 : s₃.gpr .r8 = SG := by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h₀.gpr, hE.r1]
  have f0 : Frame [⟨at' S 1152, 36⟩] σ.mem s₃.mem := by rw [m3]; exact h₀.frame
  have hdg : ∀ j < 64, s₃.mem (at' S (Layout.oDigest + j)) = σ.mem (at' S (Layout.oDigest + j)) := fun j hj =>
    frame_byte f0 fun r hr => by
      rw [List.mem_singleton.mp hr]; exact disj_scr _ (.inr (by flay)) (by flay) (by decide)
  unfold Impl.SlhDsa.Arm.Fors.indices
  refine WP.mono (wp_range_flatMap (P := IP p σ s₃) p.k ⟨fun _ _ _ => rfl, Keep.refl _, fun _ h => absurd h
    (Nat.not_lt_zero _), Frame.refl _ _⟩ fun j hj u hu =>
      index_ok hP hE r4 (k3.wr) hdg hj u hu) fun u hu => ?_
  refine wp_mov (eval_imm (by decide)) fun u₁ v₁ => wp_mov (eval_imm (by decide)) fun u₂ v₂ => WP.block_nil ?_
  have k2 : Keep σ u₂ := k3.trans (hu.keep.trans ((upd_keep v₁).trans (upd_keep v₂)))
  have m2 : u₂.mem = u.mem := by rw [v₂.mem, v₁.mem]
  have g2 : ∀ r, r ≠ .r7 → r ≠ .r11 → r ≠ .r0 → r ≠ .r1 → u₂.gpr r = s₃.gpr r := fun r h7 h10 h0 h1 => by
    rw [v₂.other _ h10, v₁.other _ h7, hu.gpr _ h0 h1]
  have f1 : Frame [⟨at' S Layout.oFidx, 4 * p.k⟩] s₃.mem u₂.mem := by
    rw [m2]; have := hu.frame; rwa [hE.r0] at this
  have W : ∀ r ∈ [(⟨at' S 1152, 36⟩ : Region), ⟨at' S Layout.oFidx, 4 * p.k⟩],
      ∃ R ∈ fch p S SG, Region.Sub r R := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))),
        sub_scr S (by flay) (by flay)⟩
    · exact ⟨⟨at' S Layout.oFidx, 160⟩, List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))),
        sub_scr S (Nat.le_refl _) (by omega)⟩
  have fr : Frame [(⟨at' S 1152, 36⟩ : Region), ⟨at' S Layout.oFidx, 4 * p.k⟩] σ.mem u₂.mem :=
    (f0.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self).trans
      (f1.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have kp : ∀ {o l : Nat}, (o + l ≤ 1152 ∨ 1188 ≤ o) → (o + l ≤ 1728 ∨ 1860 ≤ o) → o + l ≤ 65536 →
      bytesAt u₂.mem (at' S o) l = bytesAt σ.mem (at' S o) l := fun h₁ h₂ h₃ =>
    bytesAt_frame fr (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact disj_scr S (by omega_using [h₁]) h₃ (by decide)
      · exact disj_scr S (by simp only [Layout.oFidx]; omega_using [h₂, hk]) h₃ (by flay)) (by omega_using [h₃])
  refine ⟨⟨by rw [k2.rd], by rw [k2.wr], by rw [k2.sp], by rw [g2 _ (by decide) (by decide) (by decide) (by decide), r4],
    by rw [g2 _ (by decide) (by decide) (by decide) (by decide), r5], ?_, ?_, fun i hi => ?_, fun i hi => ?_,
    fr.sub W⟩, by rw [g2 _ (by decide) (by decide) (by decide) (by decide), r8],
    by rw [v₂.other _ (by decide), v₁.gpr], by rw [v₂.gpr]⟩
  · have henv := hE.env
    exact ⟨fun k hk' => by rw [kp (.inr (by flay)) (.inr (by flay)) (by flay)]; exact henv.seedA k hk',
      fun k hk' => by rw [kp (.inr (by flay)) (.inr (by flay)) (by flay)]; exact henv.seedB k hk',
      fun k hk' => by rw [kp (.inr (by flay)) (.inr (by flay)) (by flay)]; exact henv.adrsA k hk',
      fun k hk' => by rw [kp (.inr (by flay)) (.inr (by flay)) (by flay)]; exact henv.adrsB k hk',
      by rw [kp (.inl (by simp only [Layout.oMid]; omega)) (.inl (by simp only [Layout.oMid]; omega))
        (by simp only [Layout.oMid]; omega)]; exact henv.mid⟩
  · rw [kp (.inr (by flay)) (.inl (by flay)) (by flay)]; exact hE.sk
  · have hi9 : i < saved.length := hi
    have e : u₂.mem.readW (at' S (1152 + 4 * i)) 32 = s₃.mem.readW (at' S (1152 + 4 * i)) 32 :=
      readW_keep f1 fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact disj_scr S (o' := Layout.oFidx) (l' := 4 * p.k) (.inl (by flay)) (by omega_using [hi]) (by flay)
    rw [e, m3, show 1152 + 4 * i = Layout.oSave 2 0 + 4 * i from rfl, at'_add, h₀.words i hi9]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi9, Option.getD_some]
  · rw [m2]; have := hu.fidx i hi; rwa [hE.r0] at this

end VG.Proof.SlhDsa.Arm.Fors
