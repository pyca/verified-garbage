module

-- separate module: a group's lanes, which the steps' proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyXmssLanes
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsLane
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `xmssPk`: the lanes of a group of chains

As AArch64's (`Proof/SlhDsa/AArch64/VerifyXmssGroup.lean`). `chainLanes`
sets up lane `k` of group `g` for chain `c = cOf p D g k`, the table's entry: its address's type
(`WOTS_HASH`), key pair (`idx`) and chain (`c`), its message the signature's
value of chain `c`, and the group's first step, the least of the lanes'
digits, in `r24` (`lane_ok`, `chainLanes_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.XmssPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame getD_bytesAt)
open VG.Proof.SlhDsa.PPC64LE.ForsPk (wo_add wo_sub wo_and wo_xor wo_li wo_addi wo_subi wo_lsl wo_lsr wo_mov wo_mulN
  copyW wp_flatRange bytesAt_cat lt_bit neg_bit clamp_eq FieldPost.keep k4)

variable {p : Params}

/-- What lane `k` (of `A`) holds for chain `c`: its address's type, key
pair and chain, and its message `X`. -/
structure LaneC (p : Params) (m : Mem) (S : Addr) (k idx c : Nat) (X : List Byte) : Prop where
  ty : bytesAt m (at' S (Layout.laneA k + p.n + 16)) 4 = toByte 0 4
  kp : bytesAt m (at' S (Layout.laneA k + p.n + 20)) 4 = toByte idx 4
  ch : bytesAt m (at' S (Layout.laneA k + p.n + 24)) 4 = toByte c 4
  msg : bytesAt m (at' S (Layout.laneA k + p.n + 32)) p.n = X

/-- The ranges lane `k`'s setup writes. -/
def laneW (p : Params) (S : Addr) (k : Nat) : List Region :=
  [⟨at' S (Layout.laneA k + p.n + 16), 12⟩, ⟨at' S (Layout.laneA k + p.n + 32), p.n⟩]

/-- The facts of the state a lane's setup runs from. -/
structure LaneIn (p : Params) (S sig : Addr) (t : State) : Prop where
  r19 : t.gpr .r19 = S
  r21 : t.gpr .r21 = sig
  r20 : (t.gpr .r20).toNat < 2 ^ 32
  scr : (⟨S, 65536⟩ : Region) ∈ t.wr
  insig : (⟨sig, p.xmssSigLen⟩ : Region) ∈ t.rd
  dsig : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 65536⟩
  slen : p.xmssSigLen ≤ 2 ^ 64

theorem xmssSigLen_eq' : p.xmssSigLen = p.len * p.n + p.hp * p.n := by
  simp only [Params.xmssSigLen]; rw [Nat.add_mul]

theorem LaneIn.keep {S sig : Addr} {t t' : State} (h : LaneIn p S sig t) {R : List Reg}
    (hR : ∀ r ∈ [Reg.r19, .r20, .r21], r ∉ R) (hk : Keep R t t') : LaneIn p S sig t' :=
  ⟨by rw [hk.gpr _ (hR _ (by decide)), h.r19], by rw [hk.gpr _ (hR _ (by decide)), h.r21],
    by rw [hk.gpr _ (hR _ (by decide))]; exact h.r20, by rw [hk.wr]; exact h.scr, by rw [hk.rd]; exact h.insig,
    h.dsig, h.slen⟩

/-- Chain `c`'s value in the signature is in it. -/
theorem cn_le {c : Nat} (hc : c < p.len) : c * p.n + p.n ≤ p.xmssSigLen := by
  rw [xmssSigLen_eq', ← Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show c + 1 ≤ p.len by omega)) (Nat.le_add_right _ _)

/-- `chainSig` and the copy of chain `c`'s signature value to lane `k`'s message. -/
theorem sigCopy_ok (hz : Sz p) {k c : Nat} (hk : k < 4) (hc : c < p.len) {t : State} {S sig : Addr}
    (hI : LaneIn p S sig t) (h10 : t.gpr .r10 = BitVec.ofNat 64 c) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep [.r12, .r8, .r7] t t' → Frame [⟨at' S (Layout.laneA k + p.n + 32), p.n⟩] t.mem t'.mem →
      bytesAt t'.mem (at' S (Layout.laneA k + p.n + 32)) p.n = bytesAt t.mem (sig + BitVec.ofNat 64 (c * p.n)) p.n →
      WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.chainSig p ++
      (Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA k + (p.n + 32)) .r12 0 (p.n / 8) ++ is))) t Q := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hl := hz.len
  have eA : Layout.laneA k = 3216 + 128 * k := rfl
  simp only [Impl.SlhDsa.PPC64LE.Verify.chainSig, List.append_assoc, List.cons_append, List.nil_append]
  refine wo_mov (by decide) fun t₅ o₅ e₅ => ?_
  rw [h10] at e₅
  refine wo_mulN hz.nv (r := .r12) (tmp := .r8) (by decide) e₅ fun t₆ o₆ e₆ => wo_add fun t₇ o₇ e₇ => ?_
  have O₇ : Only [.r12, .r8] t t₇ := (o₅.vcat (o₆.vcat o₇)).mono (by decide)
  have e12 : t₇.gpr .r12 = sig + BitVec.ofNat 64 (c * p.n) := by
    rw [e₇, e₆, o₆.vg .r21, o₅.vg .r21, hI.r21, BitVec.add_comm]
  have hcn := cn_le hc
  have hcn64 : c * p.n < 2 ^ 64 := by
    have : c * p.n ≤ 67 * 32 := Nat.mul_le_mul (by omega) hn32
    omega
  have g7 : t₇.gpr .r19 = S := by rw [O₇.vg .r19, hI.r19]
  have h8n : 8 * (p.n / 8) = p.n := by omega
  have dS : Region.Disjoint ⟨at' S (Layout.laneA k + (p.n + 32)), p.n⟩ ⟨sig + BitVec.ofNat 64 (c * p.n), p.n⟩ :=
    (hI.dsig.symm.sub_left (Offset.sub_base S (by rw [eA]; omega))).sub_right (Offset.sub_base sig hcn)
  refine copyW (t := .r19) (sr := .r12) (d₂ := Layout.laneA k + (p.n + 32)) (d₁ := 0) (w := p.n / 8)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by rw [eA]; omega)
    (by rw [e12, BitVec.add_zero, O₇.rd, O₇.wr, h8n]
        exact ⟨_, List.mem_append_left _ hI.insig, Offset.contains_base sig hcn (by omega)⟩)
    (by rw [g7, O₇.wr, h8n]; exact in_scr hI.scr (by rw [eA]; omega))
    (by rw [g7, e12, BitVec.add_zero, h8n]; exact dS) (by omega) (by rw [eA]; omega) fun t₈ k₈ fr₈ b₈ => ?_
  rw [h8n, g7, O₇.mem, show Layout.laneA k + (p.n + 32) = Layout.laneA k + p.n + 32 by omega] at fr₈
  rw [e12, BitVec.add_zero, h8n, g7, O₇.mem, show Layout.laneA k + (p.n + 32) = Layout.laneA k + p.n + 32 by omega] at b₈
  exact K t₈ ((O₇.keep.vcat k₈).mono (by decide)) fr₈ b₈

/-- The registers a lane's setup changes. -/
abbrev lRegs : List Reg := [.r6, .r7, .r8, .r9, .r10, .r11, .r12, .r24]

/-- A lane's setup after its chain and digit: its address's fields, its
message, and the least digit so far. -/
def laneTail (p : Params) (k : Nat) : List Instr :=
  Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneA k + p.n + 16) 0 ++
    Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA k + p.n + 20) .r20 ++
    Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA k + p.n + 24) .r10 ++
    Impl.SlhDsa.PPC64LE.Verify.chainSig p ++
    Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA k + (p.n + 32)) .r12 0 (p.n / 8) ++
    ([.sub .r8 .r24 .r11, .lsr .d .r8 .r8 63, .li .r6 0, .sub .r6 .r6 .r8,
      .logic .xor .r8 .r11 .r24, .logic .and .r8 .r8 .r6, .logic .xor .r24 .r8 .r11] : List Instr)

/-- The setup of lane `k` of group `g` after its chain (`chainIdx`), from `t₀`. -/
theorem laneRest_ok (hz : Sz p) {g k : Nat} (hg : 4 * g < p.len) (hk : k < 4) {t : State} {S sig : Addr}
    {D : List Nat} (hI : LaneIn p S sig t) (hT : TblOk p D S t.mem) {mn : Nat} (hmn : mn < 16)
    (h24 : t.gpr .r24 = BitVec.ofNat 64 mn) {t₀ : State} (o₀ : Only [.r10, .r8, .r7, .r6] t t₀)
    (c₀ : t₀.gpr .r10 = BitVec.ofNat 64 (cOf p D g k)) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep lRegs t t' → Frame (laneW p S k) t.mem t'.mem →
      LaneC p t'.mem S k (t.gpr .r20).toNat (cOf p D g k)
        (bytesAt t.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n) →
      t'.gpr .r24 = BitVec.ofNat 64 (min mn (digitAt t.mem S (cOf p D g k))) → WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.chainDig ++ (laneTail p k ++ is))) t₀ Q := by
  have hn32 := hz.n32
  have hn16 := hz.n16
  have hn8 := hz.n8
  have hl := hz.len
  have eA : Layout.laneA k = 3216 + 128 * k := rfl
  have hcl := cOf_lt hz hT.dlt g k
  simp only [laneTail, List.append_assoc, List.cons_append, List.nil_append]
  refine chainDig_ok hz hcl (by rw [o₀.vg .r19, hI.r19]) c₀ (by rw [o₀.wr]; exact hI.scr) fun t₁ o₁' d₁' => ?_
  have o₁ : Only [.r10, .r8, .r7, .r6, .r11] t t₁ := (o₀.vcat o₁').mono (by decide)
  have c₁ : t₁.gpr .r10 = BitVec.ofNat 64 (cOf p D g k) := by rw [o₁'.vg .r10, c₀]
  have d₁ : t₁.gpr .r11 = BitVec.ofNat 64 (digitAt t.mem S (cOf p D g k)) := by rw [d₁', o₀.mem]
  have g19 : t₁.gpr .r19 = S := by rw [o₁.vg .r19, hI.r19]
  refine Blocks.setField_ok (b := .r19) ⟨by decide, by decide⟩ (by rw [eA]; omega) (by decide)
    (by rw [g19, o₁.wr]; exact in_scr hI.scr (by rw [eA]; omega)) fun t₂ f₂ => ?_
  refine Blocks.setFieldR_ok (b := .r19) (r := .r20) ⟨by decide, by decide⟩ (by decide) (by rw [eA]; omega)
    (by rw [f₂.gpr .r20 (by decide), o₁.vg .r20]; exact hI.r20)
    (by rw [f₂.gpr .r19 (by decide), g19, f₂.wr, o₁.wr]; exact in_scr hI.scr (by rw [eA]; omega)) fun t₃ f₃ => ?_
  refine Blocks.setFieldR_ok (b := .r19) (r := .r10) ⟨by decide, by decide⟩ (by decide) (by rw [eA]; omega)
    (by rw [f₃.gpr .r10 (by decide), f₂.gpr .r10 (by decide), c₁, BitVec.toNat_ofNat]; omega)
    (by rw [f₃.gpr .r19 (by decide), f₂.gpr .r19 (by decide), g19, f₃.wr, f₂.wr, o₁.wr]
        exact in_scr hI.scr (by rw [eA]; omega)) fun t₄ f₄ => ?_
  have K₄ : Keep [.r10, .r8, .r7, .r6, .r11, .r9] t t₄ :=
    ((o₁.keep.vcat ((FieldPost.keep f₂).vcat ((FieldPost.keep f₃).vcat (FieldPost.keep f₄))))).mono (by decide)
  have e10 : t₄.gpr .r10 = BitVec.ofNat 64 (cOf p D g k) := by
    rw [f₄.gpr .r10 (by decide), f₃.gpr .r10 (by decide), f₂.gpr .r10 (by decide), c₁]
  refine sigCopy_ok hz hk hcl (hI.keep (by decide) K₄) e10 fun t₈ k₈ fr₈ b₈ => ?_
  refine wo_sub fun t₉ o₉ e₉ => wo_lsr (by decide) fun t₁₀ o₁₀ e₁₀ => wo_li (by decide) fun t₁₁ o₁₁ e₁₁ =>
    wo_sub fun t₁₂ o₁₂ e₁₂ => wo_xor fun t₁₃ o₁₃ e₁₃ => wo_and fun t₁₄ o₁₄ e₁₄ => wo_xor fun t₁₅ o₁₅ e₁₅ => ?_
  have O₁₅ : Only [.r8, .r6, .r24] t₈ t₁₅ :=
    (o₉.vcat (o₁₀.vcat (o₁₁.vcat (o₁₂.vcat (o₁₃.vcat (o₁₄.vcat o₁₅)))))).mono (by decide)
  have m₁₅ : t₁₅.mem = t₈.mem := O₁₅.mem
  have F2 := f₂.frame; have F3 := f₃.frame; have F4 := f₄.frame
  have B2 := f₂.bytes; have B3 := f₃.bytes; have B4 := f₄.bytes
  rw [g19, o₁.mem] at F2
  rw [g19] at B2
  rw [f₂.gpr .r19 (by decide), g19] at F3 B3
  rw [f₃.gpr .r19 (by decide), f₂.gpr .r19 (by decide), g19] at F4 B4
  rw [f₂.gpr .r20 (by decide), o₁.vg .r20] at B3
  rw [f₃.gpr .r10 (by decide), f₂.gpr .r10 (by decide), c₁, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at B4
  have dj : ∀ {o l o' l' : Nat}, (o + l ≤ o' ∨ o' + l' ≤ o) → o + l ≤ 65536 → o' + l' ≤ 65536 →
      ∀ r ∈ [(⟨at' S o', l'⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S h (by omega) (by omega)
  refine K t₁₅ (((K₄.vcat k₈).vcat O₁₅.keep).mono (by decide)) ?_ ⟨?_, ?_, ?_, ?_⟩ ?_
  · rw [m₁₅]
    have one : ∀ {o l o' l' : Nat} {m m' : Mem}, Frame [⟨at' S o, l⟩] m m' → o' ≤ o → o + l ≤ o' + l' →
        (⟨at' S o', l'⟩ : Region) ∈ laneW p S k → Frame (laneW p S k) m m' := fun hf h₁ h₂ hm =>
      hf.sub fun r' hr' => by simp only [List.mem_singleton] at hr'; subst hr'; exact ⟨_, hm, Offset.sub S h₁ h₂⟩
    have mW1 : (⟨at' S (Layout.laneA k + p.n + 16), 12⟩ : Region) ∈ laneW p S k := List.mem_cons_self
    have mW2 : (⟨at' S (Layout.laneA k + p.n + 32), p.n⟩ : Region) ∈ laneW p S k :=
      List.mem_cons_of_mem _ List.mem_cons_self
    exact ((one F2 (Nat.le_refl _) (by omega) mW1).trans (one F3 (by omega) (by omega) mW1)).trans
      ((one F4 (by omega) (by omega) mW1).trans (one fr₈ (Nat.le_refl _) (Nat.le_refl _) mW2))
  · rw [m₁₅, bytesAt_frame fr₈ (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega),
      bytesAt_frame F4 (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega),
      bytesAt_frame F3 (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), B2]
  · rw [m₁₅, bytesAt_frame fr₈ (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega),
      bytesAt_frame F4 (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), B3]
  · rw [m₁₅, bytesAt_frame fr₈ (dj (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), B4]
  · have hcn := cn_le hcl
    have ds : ∀ {o l : Nat}, o + l ≤ 65536 → ∀ r ∈ [(⟨at' S o, l⟩ : Region)],
        Region.Disjoint ⟨sig + BitVec.ofNat 64 (cOf p D g k * p.n), p.n⟩ r := fun h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hI.dsig.sub_left (Offset.sub_base sig hcn)).sub_right (Offset.sub_base S h)
    rw [m₁₅, b₈, bytesAt_frame F4 (ds (by rw [eA]; omega)) (by omega),
      bytesAt_frame F3 (ds (by rw [eA]; omega)) (by omega), bytesAt_frame F2 (ds (by rw [eA]; omega)) (by omega)]
  · have e24 : t₈.gpr .r24 = BitVec.ofNat 64 mn := by rw [k₈.vg .r24, K₄.vg .r24, h24]
    have e11 : t₈.gpr .r11 = BitVec.ofNat 64 (digitAt t.mem S (cOf p D g k)) := by
      rw [k₈.vg .r11, f₄.gpr .r11 (by decide), f₃.gpr .r11 (by decide), f₂.gpr .r11 (by decide), d₁]
    have hd16 : digitAt t.mem S (cOf p D g k) < 2 ^ 62 := by
      have := (t.mem (at' S (Layout.oDigits + cOf p D g k))).isLt; simp only [digitAt]; omega
    have v10 : t₁₀.gpr .r8 = (BitVec.ofNat 64 mn - BitVec.ofNat 64 (digitAt t.mem S (cOf p D g k))) >>> 63 := by
      rw [e₁₀, e₉, e24, e11]
    have v12 : t₁₂.gpr .r6 = BitVec.ofNat 64 0 -
        (BitVec.ofNat 64 mn - BitVec.ofNat 64 (digitAt t.mem S (cOf p D g k))) >>> 63 := by
      rw [e₁₂, e₁₁, o₁₁.vg .r8, v10]
    have x11₁₂ : t₁₂.gpr .r11 = BitVec.ofNat 64 (digitAt t.mem S (cOf p D g k)) := by
      rw [o₁₂.vg .r11, o₁₁.vg .r11, o₁₀.vg .r11, o₉.vg .r11, e11]
    have x24₁₂ : t₁₂.gpr .r24 = BitVec.ofNat 64 mn := by
      rw [o₁₂.vg .r24, o₁₁.vg .r24, o₁₀.vg .r24, o₉.vg .r24, e24]
    have v14 : t₁₄.gpr .r8 = (BitVec.ofNat 64 (digitAt t.mem S (cOf p D g k)) ^^^ BitVec.ofNat 64 mn) &&&
        (BitVec.ofNat 64 0 - (BitVec.ofNat 64 mn - BitVec.ofNat 64 (digitAt t.mem S (cOf p D g k))) >>> 63) := by
      rw [e₁₄, e₁₃, o₁₃.vg .r6, x11₁₂, x24₁₂, v12]
    rw [e₁₅, v14, o₁₄.vg .r11, o₁₃.vg .r11, x11₁₂]
    exact min_eq (by omega) hd16

/-- The setup of lane `k` of group `g`. -/
theorem lane_ok (hz : Sz p) {g k : Nat} (hg : 4 * g < p.len) (hk : k < 4) {t : State} {S sig : Addr}
    {D : List Nat} (hI : LaneIn p S sig t) (hT : TblOk p D S t.mem) (h22 : t.gpr .r22 = BitVec.ofNat 64 (4 * g))
    {mn : Nat} (hmn : mn < 16) (h24 : t.gpr .r24 = BitVec.ofNat 64 mn) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep lRegs t t' → Frame (laneW p S k) t.mem t'.mem →
      LaneC p t'.mem S k (t.gpr .r20).toNat (cOf p D g k)
        (bytesAt t.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n) →
      t'.gpr .r24 = BitVec.ofNat 64 (min mn (digitAt t.mem S (cOf p D g k))) → WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.chainOf k ++ (laneTail p k ++ is))) t Q := by
  rw [Impl.SlhDsa.PPC64LE.Verify.chainOf, List.append_assoc]
  exact chainIdx_ok hz hg hk hI.r19 h22 hI.scr hT fun t₀ o₀ c₀ => laneRest_ok hz hg hk hI hT hmn h24 o₀ c₀ K

/-- The least digit of the first `j` lanes of group `g` (from 15). -/
def mnOf (p : Params) (D : List Nat) (m : Mem) (S : Addr) (g : Nat) : Nat → Nat
  | 0 => 15
  | j + 1 => min (mnOf p D m S g j) (digitAt m S (cOf p D g j))

theorem mnOf_lt (p : Params) (D : List Nat) (m : Mem) (S : Addr) (g : Nat) : ∀ j, mnOf p D m S g j < 16
  | 0 => by simp [mnOf]
  | j + 1 => by simp only [mnOf]; have := mnOf_lt p D m S g j; omega

/-- The ranges `chainLanes` writes. -/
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

/-- What `chainLanes` has done after `j` lanes, from `t₀`. -/
structure CLI (p : Params) (D : List Nat) (t₀ : State) (S sig : Addr) (g j : Nat) (t : State) : Prop where
  keep : Keep lRegs t₀ t
  frame : Frame (allW p S) t₀.mem t.mem
  lanes : ∀ k < j, LaneC p t.mem S k (t₀.gpr .r20).toNat (cOf p D g k)
    (bytesAt t₀.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n)
  r24 : t.gpr .r24 = BitVec.ofNat 64 (mnOf p D t₀.mem S g j)

/-- A lane's start, after the lanes before it. -/
theorem CLI.laneIn {g j : Nat} {t₀ t : State} {S sig : Addr} {D : List Nat} (hI : LaneIn p S sig t₀)
    (ht : CLI p D t₀ S sig g j t) : LaneIn p S sig t :=
  hI.keep (by decide) ht.keep

/-- `CLI` past lane `j`'s setup. -/
theorem cli_step (hz : Sz p) {g j : Nat} (hj : j < 4) {t₀ t t' : State} {S sig : Addr}
    {D : List Nat} (hI : LaneIn p S sig t₀) (hT : TblOk p D S t₀.mem) (ht : CLI p D t₀ S sig g j t)
    (k₁ : Keep lRegs t t') (f₁ : Frame (laneW p S j) t.mem t'.mem)
    (l₁ : LaneC p t'.mem S j (t.gpr .r20).toNat (cOf p D g j)
      (bytesAt t.mem (sig + BitVec.ofNat 64 (cOf p D g j * p.n)) p.n))
    (x₁ : t'.gpr .r24 = BitVec.ofNat 64 (min (mnOf p D t₀.mem S g j) (digitAt t.mem S (cOf p D g j)))) :
    CLI p D t₀ S sig g (j + 1) t' := by
  have hn32 := hz.n32
  have dsg : ∀ {W : List Region}, (∀ r ∈ W, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) →
      ∀ r ∈ W, Region.Disjoint ⟨sig + BitVec.ofNat 64 0, p.xmssSigLen⟩ r := fun hW r hr => by
    obtain ⟨o, l, rfl, hs⟩ := hW r hr
    rw [BitVec.add_zero]
    exact hI.dsig.sub_right (Offset.sub_base S (Safe.lt hz hs))
  have hcl := cOf_lt hz hT.dlt g j
  have dig : digitAt t.mem S (cOf p D g j) = digitAt t₀.mem S (cOf p D g j) := by
    have e := bytesAt_frame (a := at' S (Layout.oDigits + cOf p D g j)) (n := 1) ht.frame
      (safe_disj hz (allW_safe hz) (.inr (.inl ⟨by omega, by have := hz.len; simp only [Layout.oDigits]; omega⟩)))
      (by decide)
    have e' := congrArg (fun l => l.getD 0 0) e
    simp only [getD_bytesAt _ _ (show 0 < 1 by decide), BitVec.add_zero] at e'
    simp only [digitAt, e']
  have sgb : ∀ {o l : Nat}, o + l ≤ p.xmssSigLen →
      bytesAt t.mem (sig + BitVec.ofNat 64 o) l = bytesAt t₀.mem (sig + BitVec.ofNat 64 o) l := fun h =>
    bytesAt_frame ht.frame (fun r hr => (dsg (allW_safe hz) r hr).sub_left
      (by rw [BitVec.add_zero]; exact Offset.sub_base sig h)) (by have := hI.slen; omega)
  have hcn := cn_le hcl
  refine ⟨(ht.keep.trans (k₁.mono (by decide))), ht.frame.trans (f₁.mono (laneW_sub hj)), fun k hk => ?_, ?_⟩
  · rw [ht.keep.vg .r20] at l₁
    by_cases e : k = j
    · subst e; rw [← sgb hcn]; exact l₁
    · have hk' : k < j := by omega
      have L := ht.lanes k hk'
      have eA : ∀ i, Layout.laneA i = 3216 + 128 * i := fun _ => rfl
      have dj : ∀ {o l : Nat}, Layout.laneA k ≤ o → o + l ≤ Layout.laneA k + 128 →
          ∀ r ∈ laneW p S j, Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
        simp only [laneW, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [eA] at h₁ h₂
        rcases hr with rfl | rfl <;> exact Offset.disjoint S (by rw [eA]; omega) (by omega) (by rw [eA]; omega)
      exact ⟨by rw [bytesAt_frame f₁ (dj (by omega) (by omega)) (by omega)]; exact L.ty,
        by rw [bytesAt_frame f₁ (dj (by omega) (by omega)) (by omega)]; exact L.kp,
        by rw [bytesAt_frame f₁ (dj (by omega) (by omega)) (by omega)]; exact L.ch,
        by rw [bytesAt_frame f₁ (dj (by omega) (by omega)) (by omega)]; exact L.msg⟩
  · rw [x₁, dig]; rfl

/-- `chainLanes` as a first instruction and the four lanes' code. -/
theorem chainLanes_eq : Impl.SlhDsa.PPC64LE.Verify.chainLanes p =
    ([.li .r24 15] : List Instr) ++ (List.range 4).flatMap fun k =>
      Impl.SlhDsa.PPC64LE.Verify.chainOf k ++ laneTail p k := by
  simp only [Impl.SlhDsa.PPC64LE.Verify.chainLanes, laneTail, Impl.SlhDsa.PPC64LE.Shake.layout, Layout.adrsOff,
    Layout.msgOff, List.append_assoc]

/-- `chainLanes`: the four lanes of group `g`. -/
theorem chainLanes_ok (hz : Sz p) {g : Nat} (hg : 4 * g < p.len) {t₀ : State} {S sig : Addr} {D : List Nat}
    (hI : LaneIn p S sig t₀) (hT : TblOk p D S t₀.mem) (h22 : t₀.gpr .r22 = BitVec.ofNat 64 (4 * g))
    {is : List Instr} {Q : State → Prop} (K : ∀ t', CLI p D t₀ S sig g 4 t' → WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.chainLanes p ++ is)) t₀ Q := by
  rw [chainLanes_eq, List.append_assoc, List.cons_append, List.nil_append]
  refine wo_li (by decide) fun t₁ o₁ e₁ => wp_flatRange (P := CLI p D t₀ S sig g) 4
    ⟨(o₁.keep).mono (by decide), by rw [o₁.mem]; exact Frame.refl _ _, fun k hk => absurd hk (by omega),
      by rw [e₁]; rfl⟩ (fun j hj t is' ht k' => ?_) K
  rw [List.append_assoc]
  exact lane_ok hz hg hj (ht.laneIn hI) (hT.frame hz ht.frame (allW_safe hz)) (by rw [ht.keep.vg .r22, h22])
    (mnOf_lt p D t₀.mem S g j) ht.r24 fun t' k₁ f₁ l₁ x₁ => k' t' (cli_step hz hj hI hT ht k₁ f₁ l₁ x₁)

end VG.Proof.SlhDsa.PPC64LE.XmssPk
