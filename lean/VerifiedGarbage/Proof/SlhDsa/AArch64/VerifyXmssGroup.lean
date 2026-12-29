module

-- separate module: a group's lanes, which the steps' proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyXmssLanes
public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyForsBase
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.AArch64.TopLanes
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA (SHAKE) on AArch64, `xmssPk`: the lanes of a group of chains

The loop over the lanes sets up lane `k` of group `g` for chain
`c = cOf p D g k`: its address's type (`WOTS_HASH`), key pair (`idx`) and
chain (`c`), and its message the signature's value of chain `c`
(`laneStep`, `chainLanes_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.XmssPk

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Proof.MlKem.AArch64 (Only Keep)
open VG.Proof.SlhDsa.AArch64.ForsPk (LaneRegs Stable overLanes_ok)
open VG.Proof.SlhDsa.AArch64.TreeBase (Up in_scr in_scr' wp_subr wp_lsr wp_movz wp_and wp_eor wp_addr wp_mov)

variable {p : Params}

/-- What lane `k` (of `A`) holds for chain `c`: its address's type, key
pair and chain, and its message `X`. -/
structure LaneC (p : Params) (m : Mem) (S : Addr) (k idx c : Nat) (X : List Byte) : Prop where
  ty : bytesAt m (at' S (Layout.laneA k + p.n + 16)) 4 = toByte 0 4
  kp : bytesAt m (at' S (Layout.laneA k + p.n + 20)) 4 = toByte idx 4
  ch : bytesAt m (at' S (Layout.laneA k + p.n + 24)) 4 = toByte c 4
  msg : bytesAt m (at' S (Layout.laneA k + p.n + 32)) p.n = X

theorem g4_lt (hz : Sz p) {g : Nat} (hg : 4 * g < p.len) : 4 * g < 2 ^ 32 := by
  have := hz.len; have := hz.n32; omega

/-- The ranges lane `k`'s setup writes. -/
def laneW (p : Params) (S : Addr) (k : Nat) : List Region :=
  [⟨at' S (Layout.laneA k + p.n + 16), 12⟩, ⟨at' S (Layout.laneA k + p.n + 32), p.n⟩]

/-- The facts of the state a lane's setup runs from. -/
structure LaneIn (p : Params) (S sig : Addr) (t : State) : Prop where
  x19 : t.gpr .x19 = S
  x21 : t.gpr .x21 = sig
  x20 : (t.gpr .x20).toNat < 2 ^ 32
  scr : (⟨S, 65536⟩ : Region) ∈ t.wr
  insig : (⟨sig, p.xmssSigLen⟩ : Region) ∈ t.rd
  dsig : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 65536⟩
  slen : p.xmssSigLen ≤ 2 ^ 64

theorem xmssSigLen_eq' : p.xmssSigLen = p.len * p.n + p.hp * p.n := by
  simp only [Params.xmssSigLen]; rw [Nat.add_mul]

/-- A lane's setup after its chain: its address's fields and its message. -/
def laneTail (p : Params) : List Instr :=
  Impl.SlhDsa.AArch64.setField .x24 (Layout.laneA 0 + p.n + 16) 0 ++
    Impl.SlhDsa.AArch64.setFieldR .x24 (Layout.laneA 0 + p.n + 20) .x20 ++
    Impl.SlhDsa.AArch64.setFieldR .x24 (Layout.laneA 0 + p.n + 24) .x10 ++
    Impl.SlhDsa.AArch64.Verify.chainSig p ++
    Impl.SlhDsa.AArch64.copyWords .x24 (Layout.laneA 0 + (p.n + 32)) .x12 0 (p.n / 8)

/-- Lane 0's offset from lane `k`'s base is lane `k`'s offset. -/
theorem lane_base (S : Addr) (k o : Nat) :
    at' S (128 * k) + BitVec.ofNat 64 (Layout.laneA 0 + o) = at' S (Layout.laneA k + o) := by
  rw [TreeBase.at_add, TreeBase.laneA_eq, TreeBase.laneA_eq, show 128 * k + (3136 + 128 * 0 + o) = 3136 + 128 * k + o by omega]

/-- Lane 0's fields from `x24` are lane `k`'s. -/
theorem lane_at (S : Addr) (k n i : Nat) :
    at' S (128 * k) + BitVec.ofNat 64 (Layout.laneA 0 + n + i) = at' S (Layout.laneA k + n + i) := by
  rw [Nat.add_assoc, lane_base, Nat.add_assoc]

/-- The setup of lane `k` of group `g` after its chain (`chainIdx`). -/
theorem laneRest_ok (hz : Sz p) {g k : Nat} (hk : k < 4) {t : State} {S sig : Addr} {D : List Nat}
    (hI : LaneIn p S sig t) (hD : ∀ i < p.len, D.getD i 0 < 16) (h24 : t.gpr .x24 = at' S (128 * k))
    (c₁ : t.gpr .x10 = BitVec.ofNat 64 (cOf p D g k)) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep [.x9, .x12, .x13, .x14] t t' → Frame (laneW p S k) t.mem t'.mem →
      LaneC p t'.mem S k (t.gpr .x20).toNat (cOf p D g k) (bytesAt t.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n) →
      WP isa (.block is) t' Q) :
    WP isa (.block (laneTail p ++ is)) t Q := by
  have hn32 := hz.n32
  have hn16 := hz.n16
  have hn8 := hz.n8
  have hl := hz.len
  have eA : Layout.laneA k = 3136 + 128 * k := rfl
  have e0 : Layout.laneA 0 = 3136 := rfl
  have hcl : cOf p D g k < p.len := cOf_lt hz hD g k
  have a := lane_at S k p.n
  simp only [laneTail, List.append_assoc]
  refine setField_ok (b := .x24) (by decide) ⟨by rw [e0]; omega, by rw [e0]; omega⟩
    (by rw [h24, a]; exact in_scr hI.scr (by rw [eA]; omega)) fun t₂ f₂ => ?_
  refine setFieldR_ok (b := .x24) (r := .x20) (by decide)
    (by rw [f₂.keep.get .x20]; exact hI.x20) ⟨by rw [e0]; omega, by rw [e0]; omega⟩
    (by rw [f₂.keep.get .x24, h24, a, f₂.keep.wr]; exact in_scr hI.scr (by rw [eA]; omega)) fun t₃ f₃ => ?_
  refine setFieldR_ok (b := .x24) (r := .x10) (by decide)
    (by rw [f₃.keep.get .x10, f₂.keep.get .x10, c₁, BitVec.toNat_ofNat]; omega_using [hcl, hl, hn32])
    ⟨by rw [e0]; omega, by rw [e0]; omega⟩
    (by rw [f₃.keep.get .x24, f₂.keep.get .x24, h24, a, f₃.keep.wr, f₂.keep.wr]
        exact in_scr hI.scr (by rw [eA]; omega)) fun t₄ f₄ => ?_
  simp only [Impl.SlhDsa.AArch64.Verify.chainSig, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_mov fun t₅ u₅ => mulN_ok hz.nv (r := .x12) (tmp := .x13) (by decide) fun t₆ o₆ e₆ =>
    wp_addr fun t₇ u₇ => ?_
  have K₄ : Keep [.x9, .x9, .x9] t t₄ := f₂.keep.trans (f₃.keep.trans f₄.keep)
  have e12 : t₇.gpr .x12 = sig + BitVec.ofNat 64 (cOf p D g k * p.n) := by
    rw [u₇.gpr, e₆, u₅.gpr, K₄.get .x10, c₁, o₆.get .x21, u₅.other _ (by decide), K₄.get .x21, hI.x21,
      ← BitVec.ofNat_mul, BitVec.add_comm]
  have hcn : cOf p D g k * p.n + p.n ≤ p.xmssSigLen := by
    rw [xmssSigLen_eq', ← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show cOf p D g k + 1 ≤ p.len by omega_using [hcl])) (Nat.le_add_right _ _)
  have hcn64 : cOf p D g k * p.n < 2 ^ 64 := by
    have : cOf p D g k * p.n ≤ 67 * 32 := Nat.mul_le_mul (by omega_using [hcl, hl, hn32]) hn32
    omega_using [this]
  have g7 : t₇.gpr .x24 = at' S (128 * k) := by
    rw [u₇.other _ (by decide), o₆.get .x24, u₅.other _ (by decide), K₄.get .x24, h24]
  have w7 : t₇.wr = t.wr := by rw [u₇.wr, o₆.wr, u₅.wr, K₄.wr]
  have r7 : t₇.rd = t.rd := by rw [u₇.rd, o₆.rd, u₅.rd, K₄.rd]
  have h8n : 8 * (p.n / 8) = p.n := by omega_using [hn8]
  have dS : Region.Disjoint ⟨at' S (Layout.laneA k + (p.n + 32)), p.n⟩ ⟨sig + BitVec.ofNat 64 (cOf p D g k * p.n), p.n⟩ :=
    (hI.dsig.symm.sub_left (Offset.sub_base S (by rw [eA]; omega))).sub_right
      (Offset.sub_base sig hcn)
  refine copyWords_ok (t := .x24) (sr := .x12) (d₂ := Layout.laneA 0 + (p.n + 32)) (d₁ := 0) (w := p.n / 8)
    ⟨by decide, by decide, ⟨by decide, by omega⟩, ⟨by rw [e0]; omega, by rw [e0]; omega⟩,
      (by rw [e12, BitVec.add_zero, r7, w7, h8n]
          exact ⟨_, List.mem_append_left _ hI.insig, Offset.contains_base sig hcn hcn64⟩),
      (by rw [g7, lane_base, w7, h8n]; exact in_scr hI.scr (by rw [eA]; omega)),
      (by rw [g7, lane_base, e12, BitVec.add_zero, h8n]; exact dS)⟩ fun t₈ k₈ fr₈ b₈ => ?_
  rw [h8n, g7, lane_base] at fr₈
  rw [e12, BitVec.add_zero, h8n, g7, lane_base] at b₈
  have m₇ : t₇.mem = t₄.mem := by rw [u₇.mem, o₆.mem, u₅.mem]
  have F2 := f₂.frame; have F3 := f₃.frame; have F4 := f₄.frame
  have B2 := f₂.bytes; have B3 := f₃.bytes; have B4 := f₄.bytes
  rw [h24, a] at F2 B2; rw [f₂.keep.get .x24, h24, a] at F3 B3
  rw [f₃.keep.get .x24, f₂.keep.get .x24, h24, a] at F4 B4
  have dj : ∀ {o l o' l' : Nat}, (o + l ≤ o' ∨ o' + l' ≤ o) → o + l ≤ 65536 → o' + l' ≤ 65536 →
      ∀ r ∈ [(⟨at' S o', l'⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S h (by omega) (by omega)
  refine K t₈ ?_ ?_ ?_
  · exact ((((K₄.trans (upOnly u₅).keep).trans o₆.keep).trans (upOnly u₇).keep).trans k₈).mono (by simp)
  · have S16 : Region.Sub ⟨at' S (Layout.laneA k + p.n + 16), 4⟩ ⟨at' S (Layout.laneA k + p.n + 16), 12⟩ :=
      Region.sub_prefix (by decide)
    have S20 : Region.Sub ⟨at' S (Layout.laneA k + p.n + 20), 4⟩ ⟨at' S (Layout.laneA k + p.n + 16), 12⟩ :=
      Offset.sub S (by omega) (by omega)
    have S24 : Region.Sub ⟨at' S (Layout.laneA k + p.n + 24), 4⟩ ⟨at' S (Layout.laneA k + p.n + 16), 12⟩ :=
      Offset.sub S (by omega) (by omega)
    have mW1 : (⟨at' S (Layout.laneA k + p.n + 16), 12⟩ : Region) ∈ laneW p S k := List.mem_cons_self
    have mW2 : (⟨at' S (Layout.laneA k + p.n + 32), p.n⟩ : Region) ∈ laneW p S k :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have one : ∀ {r R : Region} {m m' : Mem}, Frame [r] m m' → Region.Sub r R → R ∈ laneW p S k →
        Frame (laneW p S k) m m' := fun hf hs hm => hf.sub fun r' hr' => by
      simp only [List.mem_singleton] at hr'; subst hr'; exact ⟨_, hm, hs⟩
    rw [m₇, ← Nat.add_assoc] at fr₈
    exact ((one F2 S16 mW1).trans (one F3 S20 mW1)).trans ((one F4 S24 mW1).trans (one fr₈ (fun _ h => h) mW2))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [TreeBase.bytesAt_frame fr₈ (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), m₇,
        TreeBase.bytesAt_frame F4 (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega),
        TreeBase.bytesAt_frame F3 (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), B2]
    · rw [TreeBase.bytesAt_frame fr₈ (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), m₇,
        TreeBase.bytesAt_frame F4 (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), B3,
        f₂.keep.get .x20]
    · rw [TreeBase.bytesAt_frame fr₈ (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), m₇,
        B4, f₃.keep.get .x10, f₂.keep.get .x10, c₁, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hcl, hl, hn32])]
    · have ds : ∀ {o l : Nat}, o + l ≤ 65536 → ∀ r ∈ [(⟨at' S o, l⟩ : Region)],
          Region.Disjoint ⟨sig + BitVec.ofNat 64 (cOf p D g k * p.n), p.n⟩ r := fun h r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hI.dsig.sub_left (Offset.sub_base sig hcn)).sub_right (Offset.sub_base S h)
      rw [Nat.add_assoc, b₈, m₇,
        TreeBase.bytesAt_frame F4 (ds (by rw [eA]; omega)) (by omega),
        TreeBase.bytesAt_frame F3 (ds (by rw [eA]; omega)) (by omega)]
      exact TreeBase.bytesAt_frame F2 (ds (by rw [eA]; omega)) (by omega)

/-- The ranges the lanes' setups write. -/
def allW (p : Params) (S : Addr) : List Region := (List.range 4).flatMap (laneW p S)

theorem laneW_sub {S : Addr} {k : Nat} (hk : k < 4) : ∀ r ∈ laneW p S k, r ∈ allW p S := fun _ hr =>
  List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hr⟩

theorem laneW_safe (hz : Sz p) {S : Addr} {k : Nat} (hk : k < 4) :
    ∀ r ∈ laneW p S k, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l := by
  have hn32 := hz.n32
  intro r hr
  simp only [laneW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨_, _, rfl, .inr (.inr ⟨k, hk, .inl ⟨Nat.le_refl _, by simp only [Layout.strideA]; omega⟩⟩)⟩
  · exact ⟨_, _, rfl, .inr (.inr ⟨k, hk, .inl ⟨by omega, by simp only [Layout.strideA]; omega⟩⟩)⟩

theorem allW_safe (hz : Sz p) {S : Addr} : ∀ r ∈ allW p S, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l := by
  intro r hr
  obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp hr
  exact laneW_safe hz (List.mem_range.mp hk) r hr

/-- What the lanes' setups have done after `j` lanes, from `t₀`. -/
structure CLI (p : Params) (D : List Nat) (t₀ : State) (S sig : Addr) (g j : Nat) (t : State) : Prop where
  keep : Keep [.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x24, .x25] t₀ t
  frame : Frame (allW p S) t₀.mem t.mem
  lanes : ∀ k < j, LaneC p t.mem S k (t₀.gpr .x20).toNat (cOf p D g k)
    (bytesAt t₀.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n)

theorem CLI.stable {D : List Nat} {t₀ : State} {S sig : Addr} {g : Nat} : Stable (CLI p D t₀ S sig g) :=
  fun _ _ _ o h => ⟨(h.keep.trans o.keep).mono (by simp), by rw [o.mem]; exact h.frame, by rw [o.mem]; exact h.lanes⟩

/-- A lane's start, after the lanes before it. -/
theorem CLI.laneIn {g j : Nat} {t₀ t : State} {S sig : Addr} {D : List Nat} (hI : LaneIn p S sig t₀)
    (ht : CLI p D t₀ S sig g j t) : LaneIn p S sig t :=
  ⟨by rw [ht.keep.get .x19, hI.x19], by rw [ht.keep.get .x21, hI.x21],
    by rw [ht.keep.get .x20]; exact hI.x20, by rw [ht.keep.wr]; exact hI.scr, by rw [ht.keep.rd]; exact hI.insig,
    hI.dsig, hI.slen⟩

/-- `CLI` past lane `j`'s setup. -/
theorem cli_step (hz : Sz p) {g j : Nat} (hj : j < 4) {t₀ t t' : State} {S sig : Addr}
    {D : List Nat} (hI : LaneIn p S sig t₀) (hT : TblOk p D S t₀.mem) (ht : CLI p D t₀ S sig g j t)
    (k₁ : Keep [.x9, .x10, .x11, .x12, .x13, .x14, .x15] t t') (f₁ : Frame (laneW p S j) t.mem t'.mem)
    (l₁ : LaneC p t'.mem S j (t.gpr .x20).toNat (cOf p D g j)
      (bytesAt t.mem (sig + BitVec.ofNat 64 (cOf p D g j * p.n)) p.n)) :
    CLI p D t₀ S sig g (j + 1) t' := by
  have hn32 := hz.n32
  have dsg : ∀ {W : List Region}, (∀ r ∈ W, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) →
      ∀ r ∈ W, Region.Disjoint ⟨sig + BitVec.ofNat 64 0, p.xmssSigLen⟩ r := fun hW r hr => by
    obtain ⟨o, l, rfl, hs⟩ := hW r hr
    rw [BitVec.add_zero]
    exact hI.dsig.sub_right (Offset.sub_base S (Safe.lt hz hs))
  have hcl : cOf p D g j < p.len := cOf_lt hz hT.dlt g j
  have sgb : ∀ {o l : Nat}, o + l ≤ p.xmssSigLen →
      bytesAt t.mem (sig + BitVec.ofNat 64 o) l = bytesAt t₀.mem (sig + BitVec.ofNat 64 o) l := fun h =>
    TreeBase.bytesAt_frame ht.frame (fun r hr => (dsg (allW_safe hz) r hr).sub_left
      (by rw [BitVec.add_zero]; exact Offset.sub_base sig h)) (by have := hI.slen; omega)
  have hcn : cOf p D g j * p.n + p.n ≤ p.xmssSigLen := by
    rw [xmssSigLen_eq', ← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show cOf p D g j + 1 ≤ p.len by omega_using [hcl])) (Nat.le_add_right _ _)
  refine ⟨(ht.keep.trans k₁).mono (by simp), ht.frame.trans (f₁.mono (laneW_sub hj)), fun k hk => ?_⟩
  · rw [ht.keep.get .x20] at l₁
    by_cases e : k = j
    · subst e; rw [← sgb hcn]; exact l₁
    · have hk' : k < j := by omega
      have L := ht.lanes k hk'
      have eA : ∀ i, Layout.laneA i = 3136 + 128 * i := fun _ => rfl
      have dj : ∀ {o l : Nat}, Layout.laneA k ≤ o → o + l ≤ Layout.laneA k + 128 →
          ∀ r ∈ laneW p S j, Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
        simp only [laneW, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [eA] at h₁ h₂
        rcases hr with rfl | rfl <;> exact Offset.disjoint S (by rw [eA]; omega) (by omega) (by rw [eA]; omega)
      exact ⟨by rw [TreeBase.bytesAt_frame f₁ (dj (by omega) (by omega)) (by omega)]; exact L.ty,
        by rw [TreeBase.bytesAt_frame f₁ (dj (by omega) (by omega)) (by omega)]; exact L.kp,
        by rw [TreeBase.bytesAt_frame f₁ (dj (by omega) (by omega)) (by omega)]; exact L.ch,
        by rw [TreeBase.bytesAt_frame f₁ (dj (by omega) (by omega)) (by omega)]; exact L.msg⟩

/-- A lane's setup in the loop over the lanes. -/
theorem laneStep (hz : Sz p) {g : Nat} (hg : 4 * g < p.len) {t₀ : State} {S sig : Addr} {D : List Nat}
    (hI : LaneIn p S sig t₀) (hT : TblOk p D S t₀.mem) (j : Nat) (hj : j < 4) (u : State)
    (h : CLI p D t₀ S sig g j u) (hr : LaneRegs S (4 * g) j u) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.chainLane p)) u fun u' =>
      CLI p D t₀ S sig g (j + 1) u' ∧ LaneRegs S (4 * g) j u' ∧ u'.gpr .x22 = u.gpr .x22 := by
  have hu := h.laneIn hI
  refine chainIdx_ok hz hg hj rfl hu.x19 hr.x25 hu.scr (hT.frame hz h.frame (allW_safe hz)) fun u₁ o₁ c₁ => ?_
  have h₁ : CLI p D t₀ S sig g j u₁ := ⟨(h.keep.trans o₁.keep).mono (by simp), by rw [o₁.mem]; exact h.frame,
    by rw [o₁.mem]; exact h.lanes⟩
  have := laneRest_ok hz hj (h₁.laneIn hI) hT.dlt (by rw [o₁.get .x24, hr.x24]) c₁ (is := [])
    (Q := fun u' => CLI p D t₀ S sig g (j + 1) u' ∧ LaneRegs S (4 * g) j u' ∧ u'.gpr .x22 = u.gpr .x22)
    fun u' k₁ f₁ l₁ => WP.block_nil ⟨cli_step hz hj hI hT h₁ (k₁.mono (by simp)) f₁ l₁,
      ⟨by rw [k₁.get .x24, o₁.get .x24, hr.x24], by rw [k₁.get .x25, o₁.get .x25, hr.x25]⟩,
      by rw [k₁.get .x22, o₁.get .x22]⟩
  rw [List.append_nil] at this
  exact this

/-- The setup of the four lanes of group `g`. -/
theorem chainLanes_ok (hz : Sz p) {g : Nat} (hg : 4 * g < p.len) {t₀ : State} {S sig : Addr} {D : List Nat}
    (hI : LaneIn p S sig t₀) (hT : TblOk p D S t₀.mem) (h22 : t₀.gpr .x22 = BitVec.ofNat 64 (4 * g)) :
    WP isa (Impl.SlhDsa.AArch64.Verify.overLanes (.block (Impl.SlhDsa.AArch64.Verify.chainLane p))) t₀
      (CLI p D t₀ S sig g 4) :=
  overLanes_ok (g4_lt hz hg) CLI.stable (laneStep hz hg hI hT) hI.x19 h22
    ⟨Keep.refl _ _, Frame.refl _ _, fun _ hk => absurd hk (by omega)⟩

end VG.Proof.SlhDsa.AArch64.XmssPk
