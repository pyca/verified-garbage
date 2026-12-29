module

-- separate module: a step of a group, which the groups' proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyXmssGroup
public import VerifiedGarbage.Proof.SlhDsa.AArch64.WotsBase
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
import VerifiedGarbage.Proof.SlhDsa.AArch64.TopLanes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA (SHAKE) on AArch64, `xmssPk`: a step of a group of chains

Step `j` of a group (`stepBody`): each lane's hash address set to `j`, the
required `F`s, and each lane whose digit is above `j` given its signature value
back (`step_ok`): each lane's value runs as `restoreRun` does
(`Proof/SlhDsa/VerifySpec.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.XmssPk

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt shake256)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Proof.MlKem.AArch64 (Only Keep)
open VG.Proof.SlhDsa.AArch64.ForsPk (LaneRegs Stable overLanes_ok)
open VG.Proof.SlhDsa (adrsOf)
open VG.Proof.SlhDsa.AArch64.TreeBase (Up in_scr in_scr' wp_subr wp_lsr wp_movz wp_mov wp_addi wp_subi)

variable {p : Params}

/-- The value of a lane after the steps from `t₀` up to `j`. -/
def V (p : Params) (pk a : List Byte) (idx c d : Nat) (X : List Byte) (t₀ j : Nat) : List Byte :=
  (List.range (j - t₀)).foldl (fun v j' => if t₀ + j' < d then X else F p pk (adrsOf a 0 idx c (t₀ + j')) v) X

theorem V_succ (p : Params) (pk a : List Byte) (idx c d : Nat) (X : List Byte) {t₀ j : Nat} (h : t₀ ≤ j) :
    V p pk a idx c d X t₀ (j + 1) = if j < d then X else F p pk (adrsOf a 0 idx c j) (V p pk a idx c d X t₀ j) := by
  simp only [V]
  rw [show j + 1 - t₀ = (j - t₀) + 1 by omega_using [h], List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil, show t₀ + (j - t₀) = j by omega_using [h]]

/-- The fields of lane `k`'s address but its hash address. -/
structure LaneF (p : Params) (m : Mem) (S : Addr) (k idx c : Nat) : Prop where
  ty : bytesAt m (at' S (Layout.laneA k + p.n + 16)) 4 = toByte 0 4
  kp : bytesAt m (at' S (Layout.laneA k + p.n + 20)) 4 = toByte idx 4
  ch : bytesAt m (at' S (Layout.laneA k + p.n + 24)) 4 = toByte c 4

/-- The lanes `A`, `work` and the stack below `sp`, which a step writes. -/
def aW (p : Params) (S sp : Addr) : List Region :=
  ⟨S, workUsed⟩ :: ((List.range 4).map (fun k => ⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩) ++
    [below sp t4Stack])

theorem aW_sub (hz : Sz p) {S sp : Addr} {k o l : Nat} (hk : k < 4) (h₁ : Layout.laneA k + p.n + 16 ≤ o)
    (h₂ : o + l ≤ Layout.laneA k + Layout.strideA) : ∃ R ∈ aW p S sp, Region.Sub ⟨at' S o, l⟩ R := by
  have hn32 := hz.n32
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)),
    Offset.sub S h₁ (by simp only [Layout.strideA] at h₂ ⊢; omega)⟩

/-- Step `j` of group `g`, whose first step is `t₀`, from the group's state `tg`. -/
structure SI (p : Params) (σ tg : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (g t₀ j : Nat)
    (t : State) : Prop where
  xk : XK p σ S sig pk a D t
  x22 : t.gpr .x22 = BitVec.ofNat 64 (4 * g)
  x23 : t.gpr .x23 = BitVec.ofNat 64 j
  fields : ∀ k < 4, LaneF p t.mem S k (σ.gpr .x1).toNat (cOf p D g k)
  msg : ∀ k < 4, bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
    V p pk a (σ.gpr .x1).toNat (cOf p D g k) (D.getD (cOf p D g k) 0)
      (bytesAt σ.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n) t₀ j
  frame : Frame (aW p S σ.sp) tg.mem t.mem

/-! ## The hash addresses -/

/-- The hash addresses' fields. -/
def hW (p : Params) (S : Addr) : List Region :=
  (List.range 4).map fun k => ⟨at' S (Layout.laneA k + p.n + 28), 4⟩

/-- The four lanes' hash addresses set to `x23 = j`. -/
theorem hfields_ok (hz : Sz p) {t : State} {S : Addr} (h19 : t.gpr .x19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    {j : Nat} (hj : j < 2 ^ 32) (h23 : t.gpr .x23 = BitVec.ofNat 64 j) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep [.x9] t t' → Frame (hW p S) t.mem t'.mem →
      (∀ k < 4, bytesAt t'.mem (at' S (Layout.laneA k + p.n + 28)) 4 = toByte j 4) → WP isa (.block is) t' Q) :
    WP isa (.block ((List.range 4).flatMap (fun k => Impl.SlhDsa.AArch64.setFieldR .x19
      (Layout.laneA k + p.n + 28) .x23) ++ is)) t Q := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have eA : ∀ i, Layout.laneA i = 3136 + 128 * i := fun _ => rfl
  refine wp_rangeFlatMap (P := fun i u => Keep [.x9] t u ∧ Frame (hW p S) t.mem u.mem ∧
      ∀ k < i, bytesAt u.mem (at' S (Layout.laneA k + p.n + 28)) 4 = toByte j 4) 4
    ⟨Keep.refl _ _, Frame.refl _ _, fun k hk => absurd hk (by omega)⟩ (fun i hi u is' ⟨ku, fu, bu⟩ k' => ?_)
    fun u ⟨ku, fu, bu⟩ => K u ku fu bu
  have hjv : (u.gpr .x23).toNat = j := by rw [ku.get .x23, h23, BitVec.toNat_ofNat]; omega_using [hj]
  refine setFieldR_ok (b := .x19) (r := .x23) (by decide) (by rw [hjv]; exact hj)
    ⟨by rw [eA]; omega, by rw [eA]; omega⟩ (by rw [ku.get .x19, h19, ku.wr]; exact in_scr hw (by rw [eA]; omega))
    fun u' fp => k' u' ⟨(ku.trans fp.keep).mono (by simp), ?_, fun k hk => ?_⟩
  · rw [ku.get .x19, h19] at fp
    exact fu.trans (fp.frame.mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · have fb := fp.bytes
    have fr := fp.frame
    rw [ku.get .x19, h19, hjv] at fb
    rw [ku.get .x19, h19] at fr
    by_cases e : k = i
    · subst e; exact fb
    · rw [TreeBase.bytesAt_frame fr (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (by rw [eA, eA]; omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by decide)]
      exact bu k (by omega)

/-! ## The call of `thash4` on the lanes `A` -/

/-- `thashCall` on the lanes `A`, with messages of `len` bytes. -/
theorem thA_ok (hz : Sz p) {n : Nat} (hn : n = p.n) {code : Prog isa} {count len : Nat}
    (hv : Verified AArch64.target code (thashAt (Thash4Fam.of p.family) n count len)) (hd : code.aarch64Depth ≤ 3) (name : String) {t : State} {S : Addr}
    (h19 : t.gpr .x19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hl : len = 2 * p.n + 32 ∨ len = 3 * p.n + 32)
    (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩) {Q : State → Prop}
    (K : ∀ t', t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp → (∀ r ∈ preserved, r ≠ .x30 → t'.gpr r = t.gpr r) →
      (∀ r ∈ preservedV, (t'.v r).extractLsb' 0 64 = (t.v r).extractLsb' 0 64) →
      ((famOf p).Tab (bytesAt t.mem (at' S Layout.oA) p.n) t.mem S → ∀ k < count,
        bytesAt t'.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
          (famOf p).th (bytesAt t.mem (at' S (Layout.laneA 0)) p.n) (bytesAt t.mem (at' S (Layout.laneA k)) len) p.n) →
      Frame (Wots4.t4ch p.n S Layout.oA Layout.strideA t.sp) t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.AArch64.thashCall ⟨p.n, p.len⟩ name code Layout.oA Layout.strideA len) t Q := by
  subst hn
  have hlo : (famOf p).LenOk p.n len := by rcases hl with rfl | rfl; exacts [hz.fok.lenF, hz.fok.lenH]
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hn16 := hz.n16
  have hlen : len < 65536 := by omega_using [hl, hn32]
  refine WP.seq (WP.mono (Q := fun (u : State) => u.gpr .x0 = at' S Layout.oA ∧ u.gpr .x1 = BitVec.ofNat 64 Layout.strideA ∧
      u.gpr .x2 = BitVec.ofNat 64 len ∧ u.gpr .x3 = at' S (Layout.oA + p.n + 32) ∧ u.gpr .x4 = S ∧
      Only [.x0, .x1, .x2, .x3, .x4] t u) ?_ ?_)
  · simp only [Impl.SlhDsa.AArch64.thashArgs, Impl.SlhDsa.AArch64.lea, show Layout.oA < 4096 by decide, ↓reduceIte,
      List.cons_append, List.nil_append]
    refine MlKem.AArch64.wp_addImm (by decide) fun u₁ o₁ e₁ => MlKem.AArch64.wp_movz fun u₂ o₂ e₂ =>
      MlKem.AArch64.wp_movz fun u₃ o₃ e₃ => MlKem.AArch64.wp_addImm (by simp only [Layout.msgOff]; omega)
      fun u₄ o₄ e₄ => MlKem.AArch64.wp_addImm (by decide) fun u₅ o₅ e₅ => MlKem.AArch64.wp_nil ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ((((o₁.trans o₂).trans o₃).trans o₄).trans o₅).mono (by simp)⟩
    · rw [o₅.get .x0, o₄.get .x0, o₃.get .x0, o₂.get .x0, e₁, h19]
    · rw [o₅.get .x1, o₄.get .x1, o₃.get .x1, e₂, imm16 (by decide)]
    · rw [o₅.get .x2, o₄.get .x2, e₃, imm16 hlen]
    · rw [o₅.get .x3, e₄, o₃.get .x0, o₂.get .x0, e₁, h19, addr_add]; rfl
    · rw [e₅, BitVec.add_zero, o₄.get .x19, o₃.get .x19, o₂.get .x19, o₁.get .x19, h19]
  · intro u ⟨u0, u1, u2, u3, u4, ou⟩
    refine Wots4.thashCallN_ok hv hd name (S := S) (o := Layout.oA) (st := Layout.strideA) (len := len)
      (by rw [ou.wr]; exact hw) hfit (by decide) (by decide) u0 u1 u2 u3 u4 (by omega_using [hl])
      (by omega_using [hl, hn8]) (by simp only [Layout.strideA]; omega_using [hl, hn32])
      (by simp only [Layout.strideA]; omega_using [hn32]) hlo (by rw [ou.sp]; exact hsp) (by rw [ou.sp]; exact hstk)
      fun t' r' w' sp' g' v' b' f' => K t' (by rw [r', ou.rd])
      (by rw [w', ou.wr]) (by rw [sp', ou.sp]) (fun r hr h30 => by
        rw [g' r hr h30, ou.gpr r (by revert r; decide)]) (fun r hr => by rw [v' r hr, ou.vcs r hr])
      (fun ht k hk => ?_) (by rw [ou.mem, ou.sp] at f'; exact f')
    have := b' (by rw [ou.mem]; exact ht) k hk
    rw [ou.mem, show Layout.oA + k * Layout.strideA = Layout.laneA k by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega,
      show Layout.oA = Layout.laneA 0 from rfl] at this
    exact this

/-- `thashCall` of `thash1` on the lanes `A`, with messages of `len` bytes: lane 0's output. -/
theorem thA1_ok (hz : Sz p) {n : Nat} (hn : n = p.n) (T : Thash4Impl p.family n) (name : String) {t : State} {S : Addr}
    (h19 : t.gpr .x19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    {len : Nat} (hl : len = 2 * p.n + 32 ∨ len = 3 * p.n + 32)
    (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩) {Q : State → Prop}
    (K : ∀ t', t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp → (∀ r ∈ preserved, r ≠ .x30 → t'.gpr r = t.gpr r) →
      (∀ r ∈ preservedV, (t'.v r).extractLsb' 0 64 = (t.v r).extractLsb' 0 64) →
      ((famOf p).Tab (bytesAt t.mem (at' S Layout.oA) p.n) t.mem S →
        bytesAt t'.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
          (famOf p).th (bytesAt t.mem (at' S (Layout.laneA 0)) p.n) (bytesAt t.mem (at' S (Layout.laneA 0)) len) p.n) →
      Frame (Wots4.t4ch p.n S Layout.oA Layout.strideA t.sp) t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.AArch64.thashCall ⟨p.n, p.len⟩ name T.t1 Layout.oA Layout.strideA len) t Q := by
  subst hn
  have hlo : (famOf p).LenOk p.n len := by rcases hl with rfl | rfl; exacts [hz.fok.lenF, hz.fok.lenH]
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hn16 := hz.n16
  have hlen : len < 65536 := by omega_using [hl, hn32]
  refine WP.seq (WP.mono (Q := fun (u : State) => u.gpr .x0 = at' S Layout.oA ∧ u.gpr .x1 = BitVec.ofNat 64 Layout.strideA ∧
      u.gpr .x2 = BitVec.ofNat 64 len ∧ u.gpr .x3 = at' S (Layout.oA + p.n + 32) ∧ u.gpr .x4 = S ∧
      Only [.x0, .x1, .x2, .x3, .x4] t u) ?_ ?_)
  · simp only [Impl.SlhDsa.AArch64.thashArgs, Impl.SlhDsa.AArch64.lea, show Layout.oA < 4096 by decide, ↓reduceIte,
      List.cons_append, List.nil_append]
    refine MlKem.AArch64.wp_addImm (by decide) fun u₁ o₁ e₁ => MlKem.AArch64.wp_movz fun u₂ o₂ e₂ =>
      MlKem.AArch64.wp_movz fun u₃ o₃ e₃ => MlKem.AArch64.wp_addImm (by simp only [Layout.msgOff]; omega)
      fun u₄ o₄ e₄ => MlKem.AArch64.wp_addImm (by decide) fun u₅ o₅ e₅ => MlKem.AArch64.wp_nil ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ((((o₁.trans o₂).trans o₃).trans o₄).trans o₅).mono (by simp)⟩
    · rw [o₅.get .x0, o₄.get .x0, o₃.get .x0, o₂.get .x0, e₁, h19]
    · rw [o₅.get .x1, o₄.get .x1, o₃.get .x1, e₂, imm16 (by decide)]
    · rw [o₅.get .x2, o₄.get .x2, e₃, imm16 hlen]
    · rw [o₅.get .x3, e₄, o₃.get .x0, o₂.get .x0, e₁, h19, addr_add]; rfl
    · rw [e₅, BitVec.add_zero, o₄.get .x19, o₃.get .x19, o₂.get .x19, o₁.get .x19, h19]
  · intro u ⟨u0, u1, u2, u3, u4, ou⟩
    refine Wots4.t1call_ok' T name (S := S) (o := Layout.oA) (st := Layout.strideA) (len := len)
      (by rw [ou.wr]; exact hw) hfit (by decide) (by decide) u0 u1 u2 u3 u4 (by omega_using [hl])
      (by omega_using [hl, hn8]) (by simp only [Layout.strideA]; omega_using [hl, hn32])
      (by simp only [Layout.strideA]; omega_using [hn32]) hlo (by rw [ou.sp]; exact hsp) (by rw [ou.sp]; exact hstk)
      fun t' r' w' sp' g' v' b' f' => K t' (by rw [r', ou.rd])
      (by rw [w', ou.wr]) (by rw [sp', ou.sp]) (fun r hr h30 => by
        rw [g' r hr h30, ou.gpr r (by revert r; decide)]) (fun r hr => by rw [v' r hr, ou.vcs r hr])
      (fun ht => ?_) (by rw [ou.mem, ou.sp] at f'; exact f')
    have := b' (by rw [ou.mem]; exact ht)
    rw [ou.mem, show Layout.oA = Layout.laneA 0 from rfl] at this
    exact this

/-! ## A lane's signature value back -/

/-- `chainSig` and the copy of chain `c`'s signature value to lane `k`'s message. -/
theorem sigCopy_ok (hz : Sz p) {k c : Nat} (hk : k < 4) (hc : c < p.len) {t : State} {S sig : Addr}
    (hI : LaneIn p S sig t) (h24 : t.gpr .x24 = at' S (128 * k)) (h10 : t.gpr .x10 = BitVec.ofNat 64 c) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep [.x12, .x13, .x14] t t' → Frame [⟨at' S (Layout.laneA k + p.n + 32), p.n⟩] t.mem t'.mem →
      bytesAt t'.mem (at' S (Layout.laneA k + p.n + 32)) p.n = bytesAt t.mem (sig + BitVec.ofNat 64 (c * p.n)) p.n →
      WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.chainSig p ++
      Impl.SlhDsa.AArch64.copyWords .x24 (Layout.laneA 0 + (p.n + 32)) .x12 0 (p.n / 8) ++ is)) t Q := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hl := hz.len
  have eA : Layout.laneA k = 3136 + 128 * k := rfl
  have e0 : Layout.laneA 0 = 3136 := rfl
  simp only [Impl.SlhDsa.AArch64.Verify.chainSig, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_mov fun t₅ u₅ => mulN_ok hz.nv (r := .x12) (tmp := .x13) (by decide) fun t₆ o₆ e₆ =>
    TreeBase.wp_addr fun t₇ u₇ => ?_
  have e12 : t₇.gpr .x12 = sig + BitVec.ofNat 64 (c * p.n) := by
    rw [u₇.gpr, e₆, u₅.gpr, h10, o₆.get .x21, u₅.other _ (by decide), hI.x21, ← BitVec.ofNat_mul, BitVec.add_comm]
  have hcn : c * p.n + p.n ≤ p.xmssSigLen := by
    rw [xmssSigLen_eq', ← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show c + 1 ≤ p.len by omega_using [hc])) (Nat.le_add_right _ _)
  have hcn64 : c * p.n < 2 ^ 64 := by
    have : c * p.n ≤ 67 * 32 := Nat.mul_le_mul (by omega_using [hc, hl, hn32]) hn32
    omega_using [this]
  have g7 : t₇.gpr .x24 = at' S (128 * k) := by rw [u₇.other _ (by decide), o₆.get .x24, u₅.other _ (by decide), h24]
  have w7 : t₇.wr = t.wr := by rw [u₇.wr, o₆.wr, u₅.wr]
  have r7 : t₇.rd = t.rd := by rw [u₇.rd, o₆.rd, u₅.rd]
  have m7 : t₇.mem = t.mem := by rw [u₇.mem, o₆.mem, u₅.mem]
  have h8n : 8 * (p.n / 8) = p.n := by omega_using [hn8]
  have dS : Region.Disjoint ⟨at' S (Layout.laneA k + (p.n + 32)), p.n⟩ ⟨sig + BitVec.ofNat 64 (c * p.n), p.n⟩ :=
    (hI.dsig.symm.sub_left (Offset.sub_base S (by rw [eA]; omega))).sub_right (Offset.sub_base sig hcn)
  refine copyWords_ok (t := .x24) (sr := .x12) (d₂ := Layout.laneA 0 + (p.n + 32)) (d₁ := 0) (w := p.n / 8)
    ⟨by decide, by decide, ⟨by decide, by omega⟩, ⟨by rw [e0]; omega, by rw [e0]; omega⟩,
      (by rw [e12, BitVec.add_zero, r7, w7, h8n]
          exact ⟨_, List.mem_append_left _ hI.insig, Offset.contains_base sig hcn hcn64⟩),
      (by rw [g7, lane_base, w7, h8n]; exact in_scr hI.scr (by rw [eA]; omega)),
      (by rw [g7, lane_base, e12, BitVec.add_zero, h8n]; exact dS)⟩ fun t₈ k₈ fr₈ b₈ => ?_
  rw [h8n, g7, lane_base, m7, show Layout.laneA k + (p.n + 32) = Layout.laneA k + p.n + 32 by omega] at fr₈
  rw [e12, BitVec.add_zero, h8n, g7, lane_base, m7, show Layout.laneA k + (p.n + 32) = Layout.laneA k + p.n + 32 by omega] at b₈
  exact K t₈ (((((upOnly u₅).keep.trans o₆.keep).trans (upOnly u₇).keep).trans k₈).mono (by simp)) fr₈ b₈

/-- The head of a test of lane `k = i + k'`'s digit, from `r = 4g + i`: `x13` is 1 if it is above the step `x23`. -/
theorem digitTest_ok' (hz : Sz p) {g i k' k j : Nat} (hg : 4 * g < p.len) (hk : k < 4) (e : i + k' = k) (hj : j < 16)
    {r : Reg} {t : State} {S : Addr} {D : List Nat} (h19 : t.gpr .x19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (hT : TblOk p D S t.mem) (hr : t.gpr r = BitVec.ofNat 64 (4 * g + i)) (h23 : t.gpr .x23 = BitVec.ofNat 64 j) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.digitTest r k')) t fun t' => Only [.x10, .x11, .x13] t t' ∧
      t'.gpr .x10 = BitVec.ofNat 64 (cOf p D g k) ∧
      t'.gpr .x13 = BitVec.ofNat 64 (if j < digitAt t.mem S (cOf p D g k) then 1 else 0) := by
  refine chainOf_ok hz hg hk e h19 hr hw hT fun t₁ o₁ c₁ d₁ => wp_subr fun t₂ u₂ => wp_lsr (sh := 63) (by decide)
    fun t₃ u₃ => MlKem.AArch64.wp_nil ⟨((o₁.trans (upOnly u₂)).trans (upOnly u₃)).mono (by simp), ?_, ?_⟩
  · rw [u₃.other _ (by decide), u₂.other _ (by decide), c₁]
  · have hd16 : digitAt t.mem S (cOf p D g k) < 2 ^ 63 := by
      have := (t.mem (at' S (Layout.oDigits + cOf p D g k))).isLt; simp only [digitAt]; omega_using [this]
    rw [u₃.gpr, u₂.gpr, o₁.get .x23, h23, d₁, lt_bit (by omega_using [hj]) hd16]

/-- `restoreLane` for lane `k` after step `j`: the lane's message is its signature value
back if its digit is above `j`. -/
theorem restoreLane_ok (hz : Sz p) {g k j : Nat} (hg : 4 * g < p.len) (hk : k < 4) (hj : j < 16) {t : State}
    {S sig : Addr} {D : List Nat} (hI : LaneIn p S sig t) (hT : TblOk p D S t.mem) (hr : LaneRegs S (4 * g) k t)
    (h23 : t.gpr .x23 = BitVec.ofNat 64 j) {Q : State → Prop}
    (K : ∀ t', Keep [.x10, .x11, .x12, .x13, .x14] t t' →
      Frame [⟨at' S (Layout.laneA k + p.n + 32), p.n⟩] t.mem t'.mem →
      bytesAt t'.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
        (if j < digitAt t.mem S (cOf p D g k) then bytesAt t.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n
          else bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n) → Q t') :
    WP isa (Impl.SlhDsa.AArch64.Verify.restoreLane p) t Q := by
  have hcl : cOf p D g k < p.len := cOf_lt hz hT.dlt g k
  refine WP.seq (WP.mono (digitTest_ok' hz hg hk rfl hj hI.x19 hI.scr hT hr.x25 h23) fun t₃ ⟨o₃, x10₃, v13⟩ => ?_)
  have m3 : t₃.mem = t.mem := o₃.mem
  have hI3 : LaneIn p S sig t₃ := ⟨by rw [o₃.get .x19, hI.x19], by rw [o₃.get .x21, hI.x21],
    by rw [o₃.get .x20]; exact hI.x20, by rw [o₃.wr]; exact hI.scr, by rw [o₃.rd]; exact hI.insig, hI.dsig, hI.slen⟩
  refine WP.ite (t₃.gpr .x13 == 0) (MlKem.AArch64.eval_zero _ _) (fun hb => ?_) (fun hb => ?_)
  · have hn : ¬ j < digitAt t.mem S (cOf p D g k) := by
      intro h; simp only [v13, h, ↓reduceIte] at hb; exact absurd hb (by decide)
    refine WP.block_nil (K t₃ (o₃.keep.mono (by simp)) (by rw [m3]; exact Frame.refl _ _) ?_)
    simp only [hn, ↓reduceIte, m3]
  · have hy : j < digitAt t.mem S (cOf p D g k) := by
      by_contra h; simp only [v13, h, ↓reduceIte] at hb; exact absurd hb (by decide)
    have := sigCopy_ok hz hk hcl hI3 (by rw [o₃.get .x24, hr.x24]) x10₃ (is := []) fun t' k' f' b' =>
      WP.block_nil (K t' ((o₃.keep.trans k').mono (by simp))
        (by rw [m3] at f'; exact f') (by simp only [b', hy, ↓reduceIte, m3]))
    simp only [List.append_nil] at this; exact this

/-! ## `XK` past a step's pieces -/

section
variable {σ t : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

theorem XK.laneIn (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .x1).toNat < 2 ^ 32)
    (hx : XK p σ S sig pk a D t) : LaneIn p S sig t :=
  ⟨hx.x19, hx.x21, by rw [hx.x20]; exact hidx, by rw [hx.wr]; exact TreeBase.regions_scr hR,
    by rw [hx.rd, hR.rd_eq]; exact List.mem_singleton_self _,
    (hR.rd_scr _ (List.mem_singleton_self _)), by have := hR.rd_fit _ (List.mem_singleton_self _); simp at this; omega⟩

/-- The signature, which is apart from `scratch`, is as on entry. -/
theorem XK.sigB (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hx : XK p σ S sig pk a D t) {o l : Nat}
    (h : o + l ≤ p.xmssSigLen) : bytesAt t.mem (sig + BitVec.ofNat 64 o) l = bytesAt σ.mem (sig + BitVec.ofNat 64 o) l := by
  have hn32 := hz.n32
  have hd := hR.rd_scr _ (List.mem_singleton_self _)
  have hf := hR.rd_fit _ (List.mem_singleton_self _)
  simp only at hf
  refine TreeBase.bytesAt_frame hx.frame (fun r hr => ?_) (by omega)
  have hs : ∀ {o' l' : Nat}, o' + l' ≤ 65536 → Region.Disjoint ⟨sig + BitVec.ofNat 64 o, l⟩ ⟨at' S o', l'⟩ :=
    fun h' => (hd.sub_left (Offset.sub_base sig h)).sub_right (Offset.sub_base S h')
  simp only [changes, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl) | rfl
  rotate_right
  · exact ((hR.stk_rd _ (List.mem_singleton_self _)).sub_right (Offset.sub_base sig h)).symm
  · exact (hd.sub_left (Offset.sub_base sig h)).sub_right (Region.sub_prefix (by simp [workUsed, scratchLen]))
  all_goals first
    | exact hs (by simp only [Layout.oVars, Layout.frameLen]; omega)
    | exact hs (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
    | exact hs (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)
    | exact hs (by simp only [Layout.oDigits, Layout.oN, Layout.nodeSlots, Layout.oRoots, Layout.oMsg, Layout.oFidx]; omega)

/-- `XK` past a call that keeps the callee-saved registers but `x30` and
writes safe ranges only. -/
theorem XK.call (hz : Sz p) (hx : XK p σ S sig pk a D t) {t' : State} (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr)
    (hsp : t'.sp = t.sp) (hg : ∀ r ∈ preserved, r ≠ .x30 → t'.gpr r = t.gpr r)
    (hv : ∀ r ∈ preservedV, (t'.v r).extractLsb' 0 64 = (t.v r).extractLsb' 0 64) {W : List Region}
    (hf : Frame W t.mem t'.mem) (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below t.sp t4Stack) :
    XK p σ S sig pk a D t' := by
  have hp : ∀ r : Reg, r ∉ ([.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
      .x16, .x17, .x22, .x23, .x24, .x25, .x26, .x29, .x30] : List Reg) → r ∈ preserved ∧ r ≠ .x30 := by
    intro r hr; cases r <;> simp_all [preserved]
  have hk : Keep [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
      .x22, .x23, .x24, .x25, .x26, .x29, .x30] t t' :=
    ⟨fun r hr => hg r (hp r hr).1 (hp r hr).2, hrd, hwr, hsp, hv⟩
  exact XK.stepS hz hx (by decide) hk hf fun r hr => by rw [← hx.sp]; exact hW r hr

/-- The `n + 32 + n` bytes of lane `k`. -/
theorem lane_bytes {m : Mem} {k : Nat} (hk : k < 4) (he : Env p m S pk a) {idx c j : Nat}
    (hF : LaneF p m S k idx c) (hh : bytesAt m (at' S (Layout.laneA k + p.n + 28)) 4 = toByte j 4) :
    bytesAt m (at' S (Layout.laneA k)) (2 * p.n + 32) =
      pk ++ adrsOf a 0 idx c j ++ bytesAt m (at' S (Layout.laneA k + p.n + 32)) p.n := by
  rw [show 2 * p.n + 32 = p.n + (16 + (4 + (4 + (4 + (4 + p.n))))) by omega]
  simp only [bytesAt_add, addr_add]
  have ty := hF.ty; have kp := hF.kp; have ch := hF.ch
  simp only [at'] at ty kp ch hh ⊢
  rw [he.seedA k hk, he.adrsA k hk, ty,
    show Layout.laneA k + p.n + 16 + 4 = Layout.laneA k + p.n + 20 by omega, kp,
    show Layout.laneA k + p.n + 16 + 4 + 4 = Layout.laneA k + p.n + 24 by omega, ch,
    show Layout.laneA k + p.n + 16 + 4 + 4 + 4 = Layout.laneA k + p.n + 28 by omega, hh,
    show Layout.laneA k + p.n + 16 + 4 + 4 + 4 + 4 = Layout.laneA k + p.n + 32 by omega]
  simp only [adrsOf, List.append_assoc]
theorem F_th (hz : Sz p) {pk : List Byte} {ad : Adrs} (v : List Byte) (hpk : pk.length = p.n) (ha : ad.length = 32) :
    F p pk ad v = (famOf p).th pk (pk ++ ad ++ v) p.n :=
  (hz.fok.tw.F _ _ _ hpk ha).symm

/-- What a step keeps but the messages, from the step's start `t`. -/
structure Mid (p : Params) (σ tg t : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (g t₀ j : Nat)
    (u : State) : Prop where
  xk : XK p σ S sig pk a D u
  x22 : u.gpr .x22 = BitVec.ofNat 64 (4 * g)
  x23 : u.gpr .x23 = BitVec.ofNat 64 j
  fields : ∀ k < 4, LaneF p u.mem S k (σ.gpr .x1).toNat (cOf p D g k)
  frame : Frame (aW p S σ.sp) tg.mem u.mem

theorem Mid.stable (hz : Sz p) {tg prev : State} {g t₀ j : Nat} {u u' : State} {R : List Reg}
    (hR : ∀ r ∈ [Reg.x19, .x20, .x21, .x27, .x28, .x22, .x23], r ∉ R)
    (h : Mid p σ tg prev S sig pk a D g t₀ j u) (o : Only R u u') : Mid p σ tg prev S sig pk a D g t₀ j u' :=
  ⟨XK.step hz h.xk (fun r hr => hR r (List.mem_append_left [Reg.x22, .x23] hr)) o.keep
      (by rw [o.mem]; exact Frame.refl _ _) (fun r hr => absurd hr List.not_mem_nil),
    by rw [o.gpr .x22 (hR _ (by simp)), h.x22], by rw [o.gpr .x23 (hR _ (by simp)), h.x23],
    by rw [o.mem]; exact h.fields, by rw [o.mem]; exact h.frame⟩

/-- Lane `k`'s restore within a step. -/
theorem restore_step (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .x1).toNat < 2 ^ 32)
    {tg t : State} {g t₀ j k : Nat} (hg : 4 * g < p.len) (hk : k < 4) (hj : j < 16)
    {prev : State} (hM : Mid p σ tg prev S sig pk a D g t₀ j t) (hr : LaneRegs S (4 * g) k t) {Q : State → Prop}
    (K : ∀ t', Mid p σ tg prev S sig pk a D g t₀ j t' → Keep [.x10, .x11, .x12, .x13, .x14] t t' →
      bytesAt t'.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
        (if j < D.getD (cOf p D g k) 0 then bytesAt σ.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n
          else bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n) →
      (∀ k' < 4, k' ≠ k → bytesAt t'.mem (at' S (Layout.laneA k' + p.n + 32)) p.n =
        bytesAt t.mem (at' S (Layout.laneA k' + p.n + 32)) p.n) → Q t') :
    WP isa (Impl.SlhDsa.AArch64.Verify.restoreLane p) t Q := by
  have hn32 := hz.n32
  have hl := hz.len
  have hcl : cOf p D g k < p.len := cOf_lt hz hM.xk.dlt g k
  have eA : ∀ i, Layout.laneA i = 3136 + 128 * i := fun _ => rfl
  refine restoreLane_ok hz hg hk hj (hM.xk.laneIn hR hidx) hM.xk.tb hr hM.x23 fun t' k' f' b' => ?_
  have hW : ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + 32), p.n⟩ : Region)], ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l :=
    fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, _, rfl, .inr (.inr ⟨k, hk, .inl ⟨by omega, by simp only [Layout.strideA]; omega⟩⟩)⟩
  have dj : ∀ {o l : Nat}, (o + l ≤ Layout.laneA k + p.n + 32 ∨ Layout.laneA k + p.n + 32 + p.n ≤ o) →
      o + l ≤ 65536 → bytesAt t'.mem (at' S o) l = bytesAt t.mem (at' S o) l := fun h₁ h₂ =>
    TreeBase.bytesAt_frame f' (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S h₁ (by omega) (by rw [eA]; omega)) (by omega)
  have dig : digitAt t.mem S (cOf p D g k) = D.getD (cOf p D g k) 0 := hM.xk.dig _ hcl
  refine K t' ⟨XK.step hz hM.xk (by decide) k' f' hW, by rw [k'.get .x22, hM.x22], by rw [k'.get .x23, hM.x23],
    fun i hi => ?_, hM.frame.trans (f'.sub fun r hr => ?_)⟩ k' ?_ ?_
  · have F := hM.fields i hi
    exact ⟨by rw [dj (by rw [eA, eA]; omega) (by rw [eA]; omega)]; exact F.ty,
      by rw [dj (by rw [eA, eA]; omega) (by rw [eA]; omega)]; exact F.kp,
      by rw [dj (by rw [eA, eA]; omega) (by rw [eA]; omega)]; exact F.ch⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact aW_sub hz hk (by omega) (by simp only [Layout.strideA]; omega)
  · rw [b', dig, hM.xk.sigB hz hR (by
      rw [xmssSigLen_eq', ← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show cOf p D g k + 1 ≤ p.len by omega_using [hcl])) (Nat.le_add_right _ _))]
  · intro k₂ hk₂ hne
    exact dj (by rw [eA, eA]; omega) (by rw [eA]; omega)

/-- After the restores of the lanes below `K`, from the messages `M`. -/
def RI (p : Params) (σ tg : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (g t₀ j : Nat)
    (M : Nat → List Byte) (K : Nat) (u : State) : Prop :=
  Mid p σ tg u S sig pk a D g t₀ j u ∧ ∀ k < 4, bytesAt u.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
    if k < K ∧ j < D.getD (cOf p D g k) 0 then bytesAt σ.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n else M k

theorem RI.stable (hz : Sz p) {tg : State} {g t₀ j : Nat} {M : Nat → List Byte} :
    Stable (RI p σ tg S sig pk a D g t₀ j M) := fun _ _ _ o ⟨h, m⟩ => by
  obtain ⟨x, h22, h23, fl, fr⟩ := h.stable hz (by decide) o
  exact ⟨⟨x, h22, h23, fl, fr⟩, by rw [o.mem]; exact m⟩

theorem restoreStep (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .x1).toNat < 2 ^ 32)
    {tg : State} {g t₀ j : Nat} (hg : 4 * g < p.len) (hj : j < 16) {M : Nat → List Byte} (K : Nat) (hK : K < 4)
    (u : State) (h : RI p σ tg S sig pk a D g t₀ j M K u) (hr : LaneRegs S (4 * g) K u) :
    WP isa (Impl.SlhDsa.AArch64.Verify.restoreLane p) u fun u' =>
      RI p σ tg S sig pk a D g t₀ j M (K + 1) u' ∧ LaneRegs S (4 * g) K u' ∧ u'.gpr .x22 = u.gpr .x22 := by
  obtain ⟨h, m⟩ := h
  refine restore_step hz hR hidx hg hK hj h hr fun u' ⟨x, h22, h23, fl, fr⟩ k' b o => ⟨⟨⟨x, h22, h23, fl, fr⟩, fun k hk => ?_⟩,
    ⟨by rw [k'.get .x24, hr.x24], by rw [k'.get .x25, hr.x25]⟩, k'.get .x22⟩
  by_cases e : k = K
  · subst e
    rw [b, m k hk]
    simp only [Nat.lt_irrefl, false_and, ↓reduceIte, Nat.lt_succ_self, true_and]
  · rw [o k hk e, m k hk]
    simp only [show (k < K + 1) = (k < K) from propext (by omega)]

/-- The restores of the four lanes. -/
theorem restores_ok (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .x1).toNat < 2 ^ 32)
    {tg u : State} {g t₀ j : Nat} (hg : 4 * g < p.len) (hj : j < 16) (h : Mid p σ tg u S sig pk a D g t₀ j u) :
    WP isa (Impl.SlhDsa.AArch64.Verify.overLanes (Impl.SlhDsa.AArch64.Verify.restoreLane p)) u
      (RI p σ tg S sig pk a D g t₀ j (fun k => bytesAt u.mem (at' S (Layout.laneA k + p.n + 32)) p.n) 4) :=
  overLanes_ok (g4_lt hz hg) (RI.stable hz) (restoreStep hz hR hidx hg hj) h.xk.x19 h.x22
    ⟨h, fun k _ => by simp only [Nat.not_lt_zero, false_and, ↓reduceIte]⟩

theorem hW_safe (hz : Sz p) : ∀ r ∈ hW p S, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l := by
  have hn32 := hz.n32
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  exact ⟨_, _, rfl, .inr (.inr ⟨k, List.mem_range.mp hk, .inl ⟨by omega, by simp only [Layout.strideA]; omega⟩⟩)⟩

theorem t4ch_safe (hz : Sz p) {sp : Addr} : ∀ r ∈ Wots4.t4ch p.n S Layout.oA Layout.strideA sp,
    (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below sp t4Stack := by
  have hn32 := hz.n32
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    have hk' := List.mem_range.mp hk
    exact .inl ⟨_, _, rfl, .inr (.inr ⟨k, hk', .inl ⟨by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega,
      by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega⟩⟩)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl ⟨0, workUsed, by simp [at'], .inl (by omega)⟩
    · exact .inr rfl

theorem aW_of_safeA (hz : Sz p) {sp : Addr} {W : List Region}
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ ((o + l ≤ workUsed) ∨
      ∃ k < 4, Layout.laneA k + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneA k + Layout.strideA)) ∨ r = below sp t4Stack) :
    ∀ r ∈ W, ∃ R ∈ aW p S sp, Region.Sub r R := by
  intro r hr
  rcases hW r hr with ⟨o, l, rfl, h | ⟨k, hk, h₁, h₂⟩⟩ | rfl
  · exact ⟨_, List.mem_cons_self, Offset.sub_base S h⟩
  · exact aW_sub hz hk h₁ h₂
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), fun _ h => h⟩

/-- The public permutation orders the starting digits. -/
theorem digit_le (hz : Sz p) (hd : ∀ i < p.len, D.getD i 0 < 16) (g : Nat) {i k : Nat} (hk : i ≤ k) :
    D.getD (cOf p D g i) 0 ≤ D.getD (cOf p D g k) 0 := by
  have h : (permL p D).Pairwise (fun x y => D.getD x 0 ≤ D.getD y 0) := by
    have dig : ∀ {d x}, x ∈ VG.Proof.SlhDsa.chainsOf p.len (fun i => D.getD i 0) d → D.getD x 0 = d := by
      intro d x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    refine List.pairwise_flatMap.mpr ⟨fun d _ => List.pairwise_of_forall_mem_list ?_,
      List.pairwise_lt_range.imp ?_⟩
    · intro x hx y hy
      rw [dig hx, dig hy]
    · intro a b hab x hx y hy
      rw [dig hx, dig hy]; exact Nat.le_of_lt hab
  rw [cOf_eq hz hd, cOf_eq hz hd]
  have hl : iOf p g i ≤ iOf p g k := by unfold iOf; omega_using [hk]
  by_cases e : iOf p g i = iOf p g k
  · simp only [e, Nat.le_refl]
  · exact List.pairwise_iff_getElem.mp h _ _ _ _ (by omega_using [e, hl])

/-- The comparison uses only the selected chain's digit and the public step. -/
theorem digitTest_ok (hz : Sz p) {i : Nat} (hi : i < 4) {g j : Nat} (hg : 4 * g < p.len) (hj : j < 16)
    {t : State} (hx : XK p σ S sig pk a D t) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (h22 : t.gpr .x22 = BitVec.ofNat 64 (4 * g)) (h23 : t.gpr .x23 = BitVec.ofNat 64 j) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.digitTest .x22 i)) t fun t' =>
      Only [.x10, .x11, .x13] t t' ∧
      t'.gpr .x13 = BitVec.ofNat 64 (if j < D.getD (cOf p D g i) 0 then 1 else 0) :=
  WP.mono (digitTest_ok' hz hg hi (Nat.zero_add i) hj hx.x19 hw hx.tb h22 h23) fun _ ⟨o, _, e⟩ =>
    ⟨o, by rw [e, hx.dig _ (cOf_lt hz hx.dlt g i)]⟩

theorem stepHash_ok (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.AArch64.Shake.Fns}
    (ht : f.t4 = T.code) (ht1 : f.t1 = T.t1) {g j : Nat} (hg : 4 * g < p.len) (hj : j < 16)
    {t : State} (hx : XK p σ S sig pk a D t) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (h22 : t.gpr .x22 = BitVec.ofNat 64 (4 * g)) (h23 : t.gpr .x23 = BitVec.ofNat 64 j) {Q : State → Prop}
    (K : ∀ t', t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp → (∀ r ∈ preserved, r ≠ .x30 → t'.gpr r = t.gpr r) →
      (∀ r ∈ preservedV, (t'.v r).extractLsb' 0 64 = (t.v r).extractLsb' 0 64) →
      ((famOf p).Tab (bytesAt t.mem (at' S Layout.oA) p.n) t.mem S → ∀ k < 4, ¬ j < D.getD (cOf p D g k) 0 →
        bytesAt t'.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
          (famOf p).th (bytesAt t.mem (at' S (Layout.laneA 0)) p.n)
            (bytesAt t.mem (at' S (Layout.laneA k)) (2 * p.n + 32)) p.n) →
      Frame (Wots4.t4ch p.n S Layout.oA Layout.strideA t.sp) t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.AArch64.Verify.stepHash p f) t Q := by
  have run {u : State} (o : Only [.x10, .x11, .x13] t u) {code : Prog isa} {count : Nat}
      (hv : Verified AArch64.target code (thashAt (Thash4Fam.of p.family) p.n count (2 * p.n + 32)))
      (hd : code.aarch64Depth ≤ 3) (name : String)
      (use : ∀ k < 4, ¬ j < D.getD (cOf p D g k) 0 → k < count) :
      WP isa (Impl.SlhDsa.AArch64.thashCall ⟨p.n, p.len⟩ name code Layout.oA Layout.strideA (2 * p.n + 32)) u Q := by
    refine thA_ok hz rfl hv hd name (by rw [o.get .x19, hx.x19]) (by rw [o.wr]; exact hw) hfit (.inl rfl)
      (by rw [o.sp]; exact hx.spLe) (by rw [o.sp]; exact hx.stkS) fun v r w sp cs vs b fr =>
      K v (r.trans o.rd) (w.trans o.wr) (sp.trans o.sp) (fun x h h30 => by rw [cs _ h h30, o.gpr _ (by revert x; decide)])
        (fun x h => by rw [vs _ h, o.vcs _ h]) ?_ (by rw [o.sp, o.mem] at fr; exact fr)
    rw [o.mem] at b
    exact fun tab k hk hu => b tab k (use k hk hu)
  simp only [Impl.SlhDsa.AArch64.Verify.stepHash, ht, ht1]
  refine WP.seq (WP.mono (digitTest_ok hz (i := 2) (by decide) hg hj hx hw h22 h23) fun u ⟨o, e⟩ => ?_)
  refine WP.ite (u.gpr .x13 == 0) (MlKem.AArch64.eval_zero _ _) (fun _ => run o (verifiedAt T.verified _) T.depth _ (fun _ h _ => h))
    fun hb => run o T.pair_verified T.t1_depth _ ?_
  have hlt : j < D.getD (cOf p D g 2) 0 := by
    by_contra h
    simp only [e, h, ↓reduceIte] at hb
    exact absurd hb (by decide)
  exact fun k _ h => Nat.lt_of_not_ge fun hge => h (Nat.lt_of_lt_of_le hlt (digit_le hz hx.dlt g hge))

theorem finishStep (hz : Sz p) {tg t prev : State} {g t₀ j : Nat}
    (h : Mid p σ tg prev S sig pk a D g t₀ j t)
    (msg : ∀ k < 4, bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
      V p pk a (σ.gpr .x1).toNat (cOf p D g k) (D.getD (cOf p D g k) 0)
        (bytesAt σ.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n) t₀ (j+1)) :
    WP isa (.block [.addImm .x .x23 .x23 1, .subImm .x .x9 .x23 15]) t fun t' =>
      SI p σ tg S sig pk a D g t₀ (j + 1) t' ∧ t'.gpr .x9 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 15 := by
  refine wp_addi (by decide) fun t₇ u₇ => wp_subi (by decide) fun t₈ u₈ => MlKem.AArch64.wp_nil ⟨⟨?_, ?_, ?_,
    fun k hk => ?_, fun k hk => ?_, ?_⟩, ?_⟩
  · exact XK.step hz h.xk (by decide) ((upOnly u₇).keep.trans (upOnly u₈).keep) (by rw [u₈.mem, u₇.mem]; exact Frame.refl _ _)
      (fun r hr => absurd hr List.not_mem_nil)
  · rw [u₈.other _ (by decide), u₇.other _ (by decide), h.x22]
  · rw [u₈.other _ (by decide), u₇.gpr, h.x23, BitVec.ofNat_add]
  · rw [u₈.mem, u₇.mem]; exact h.fields k hk
  · rw [u₈.mem, u₇.mem]; exact msg k hk
  · rw [u₈.mem, u₇.mem]; exact h.frame
  · rw [u₈.gpr, u₇.gpr, h.x23, BitVec.ofNat_add]

/-- Step `j` of a group. -/
theorem step_ok (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.AArch64.Shake.Fns} (ht : f.t4 = T.code)
    (ht1 : f.t1 = T.t1)
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .x1).toNat < 2 ^ 32)
    {tg t : State} {g t₀ j : Nat} (hg : 4 * g < p.len) (h0 : t₀ ≤ j) (hj : j < 15)
    (hS : SI p σ tg S sig pk a D g t₀ j t) :
    WP isa (Impl.SlhDsa.AArch64.Verify.stepBody p f) t fun t' =>
      SI p σ tg S sig pk a D g t₀ (j + 1) t' ∧ t'.gpr .x9 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 15 := by
  have hn32 := hz.n32
  have hl := hz.len
  have eA : ∀ i, Layout.laneA i = 3136 + 128 * i := fun _ => rfl
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hR.scr_fit; simpa [scratchLen] using this
  have hwS : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hS.xk.wr]; exact TreeBase.regions_scr hR
  unfold Impl.SlhDsa.AArch64.Verify.stepBody
  refine WP.seq ?_
  rw [← List.append_nil (List.flatMap _ _)]
  refine hfields_ok hz hS.xk.x19 hwS (by omega) hS.x23 fun t₁ k₁ f₁ b₁ => MlKem.AArch64.wp_nil ?_
  have X₁ : XK p σ S sig pk a D t₁ := XK.step hz hS.xk (by decide) k₁ f₁ (hW_safe hz)
  have F₁ : ∀ k < 4, LaneF p t₁.mem S k (σ.gpr .x1).toNat (cOf p D g k) := fun k hk => by
    have F := hS.fields k hk
    have dj : ∀ {o l : Nat}, (o + l ≤ Layout.laneA k + p.n + 28) → Layout.laneA k ≤ o →
        bytesAt t₁.mem (at' S o) l = bytesAt t.mem (at' S o) l := fun h₁ h₂ =>
      TreeBase.bytesAt_frame f₁ (fun r hr => by
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
        have := List.mem_range.mp hk'
        exact Offset.disjoint S (by simp only [Layout.laneA, Layout.oA, Layout.strideA] at h₁ h₂ ⊢; omega)
          (by rw [eA] at h₁; omega) (by rw [eA]; omega)) (by rw [eA] at h₁; omega)
    exact ⟨by rw [dj (by omega) (by omega)]; exact F.ty, by rw [dj (by omega) (by omega)]; exact F.kp,
      by rw [dj (by omega) (by omega)]; exact F.ch⟩
  have M₁ : ∀ k < 4, bytesAt t₁.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
      bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n := fun k hk =>
    TreeBase.bytesAt_frame f₁ (fun r hr => by
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
      have := List.mem_range.mp hk'
      exact Offset.disjoint S (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
        (by rw [eA]; omega) (by rw [eA]; omega)) (by omega)
  refine WP.seq ?_
  refine stepHash_ok hz T ht ht1 hg (by omega : j < 16) X₁ (by rw [X₁.wr]; exact TreeBase.regions_scr hR) hfit
    (by rw [k₁.get .x22, hS.x22]) (by rw [k₁.get .x23, hS.x23]) fun t₂ r₂ w₂ sp₂ g₂ v₂ b₂ fr₂ => ?_
  have X₂ : XK p σ S sig pk a D t₂ := XK.call hz X₁ r₂ w₂ sp₂ g₂ v₂ fr₂ (t4ch_safe hz)
  have keep2 : ∀ {o l : Nat}, o + l ≤ 65536 → (∀ k < 4, o + l ≤ Layout.laneA k + p.n + 32 ∨
      Layout.laneA k + p.n + 32 + p.n ≤ o) → workUsed ≤ o →
      bytesAt t₂.mem (at' S o) l = bytesAt t₁.mem (at' S o) l := fun hb hk hw =>
    TreeBase.bytesAt_frame fr₂ (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hr
        have hk'' := List.mem_range.mp hk'
        have := hk k hk''
        exact Offset.disjoint S (by simp only [Layout.laneA, Layout.oA, Layout.strideA] at this ⊢; omega)
          (by omega) (by simp only [Layout.oA, Layout.strideA]; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Offset.disjoint_base S hw (by omega)
        · exact (X₁.stkS.sub_right (TreeBase.sub_scr S hb)).symm) (by omega)
  have F₂ : ∀ k < 4, LaneF p t₂.mem S k (σ.gpr .x1).toNat (cOf p D g k) := fun k hk => by
    have F := F₁ k hk
    have h' : ∀ {o : Nat}, Layout.laneA k + p.n + 16 ≤ o → o + 4 ≤ Layout.laneA k + p.n + 32 →
        bytesAt t₂.mem (at' S o) 4 = bytesAt t₁.mem (at' S o) 4 := fun h₁ h₂ =>
      keep2 (by rw [eA] at h₂; omega) (fun k' hk' => by simp only [Layout.laneA, Layout.oA, Layout.strideA] at h₁ h₂ ⊢; omega)
        (by simp only [workUsed]; rw [eA] at h₁; omega)
    exact ⟨by rw [h' (by omega) (by omega)]; exact F.ty, by rw [h' (by omega) (by omega)]; exact F.kp,
      by rw [h' (by omega) (by omega)]; exact F.ch⟩
  have Fv : ∀ k < 4, ¬ j < D.getD (cOf p D g k) 0 → bytesAt t₂.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
      F p pk (adrsOf a 0 (σ.gpr .x1).toNat (cOf p D g k) j)
        (V p pk a (σ.gpr .x1).toNat (cOf p D g k) (D.getD (cOf p D g k) 0)
          (bytesAt σ.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n) t₀ j) := fun k hk hu => by
    rw [b₂ (X₁.env.tabAt (o := Layout.oA) (.inl rfl)) k hk hu, X₁.env.seedA 0 (by decide),
      lane_bytes hk X₁.env (F₁ k hk) (b₁ k hk), M₁ k hk, hS.msg k hk,
      F_th hz _ X₁.env.pk_len (VG.Proof.SlhDsa.adrsOf_length X₁.env.a16_len _ _ _ _)]
  have hgx : ∀ r ∈ [Reg.x22, .x23], t₂.gpr r = t.gpr r := fun r hr => by
    rw [g₂ r (by simp at hr; rcases hr with rfl | rfl <;> decide) (by simp at hr; rcases hr with rfl | rfl <;> decide),
      k₁.get r (by simp at hr; rcases hr with rfl | rfl <;> decide)]
  have Fr₂ : Frame (aW p S σ.sp) tg.mem t₂.mem := (hS.frame.trans (f₁.sub (aW_of_safeA hz fun r hr => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      exact .inl ⟨_, _, rfl, .inr ⟨k, List.mem_range.mp hk, by omega, by simp only [Layout.strideA]; omega⟩⟩))).trans
    (fr₂.sub (aW_of_safeA hz fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        have hk' := List.mem_range.mp hk
        exact .inl ⟨_, _, rfl, .inr ⟨k, hk', by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega,
          by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact .inl ⟨0, workUsed, by simp [at'], .inl (by omega)⟩
        · exact .inr (by rw [X₁.sp])))
  have M₂ : Mid p σ tg t₂ S sig pk a D g t₀ j t₂ :=
    ⟨X₂, by rw [hgx .x22 (by simp), hS.x22], by rw [hgx .x23 (by simp), hS.x23],
      F₂, Fr₂⟩
  refine WP.seq (WP.mono (digitTest_ok hz (i := 3) (by decide) hg (by omega : j < 16) X₂
    (by rw [X₂.wr]; exact TreeBase.regions_scr hR) M₂.x22 M₂.x23) fun u ⟨o, e⟩ => ?_)
  have mid : Mid p σ tg u S sig pk a D g t₀ j u := by
    obtain ⟨x, h22, h23, fl, fr⟩ := M₂.stable hz (by decide) o
    exact ⟨x, h22, h23, fl, fr⟩
  refine WP.seq (WP.mono (Q := RI p σ tg S sig pk a D g t₀ j (fun k => bytesAt t₂.mem (at' S (Layout.laneA k + p.n + 32)) p.n) 4)
    (WP.ite (u.gpr .x13 == 0) (MlKem.AArch64.eval_zero _ _) (fun done => ?_) fun _ => ?_) fun t₆ ⟨M₆, r₆⟩ => ?_)
  · have active : ¬ j < D.getD (cOf p D g 3) 0 := by
      intro h
      rw [e, ite_eq_left h] at done
      exact absurd done (by decide)
    refine WP.block_nil ⟨mid, fun k hk => ?_⟩
    have live : ¬ j < D.getD (cOf p D g k) 0 := fun hjk =>
      active (Nat.lt_of_lt_of_le hjk (digit_le hz X₂.dlt g (by omega : k ≤ 3)))
    rw [o.mem, ite_eq_right fun h => live h.2]
  · rw [← o.mem]
    exact restores_ok hz hR hidx hg (by omega) mid
  · refine finishStep hz M₆ fun k hk => ?_
    rw [V_succ p pk a _ _ _ _ h0, r₆ k hk]
    by_cases hd : j < D.getD (cOf p D g k) 0
    · rw [ite_eq_left ⟨hk, hd⟩, ite_eq_left hd]
    · rw [ite_eq_right fun h => hd h.2, ite_eq_right hd]
      exact Fv k hk hd


end

end VG.Proof.SlhDsa.AArch64.XmssPk
