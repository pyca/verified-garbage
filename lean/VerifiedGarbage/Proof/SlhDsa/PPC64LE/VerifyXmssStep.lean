module

-- separate module: a step of a group, which the groups' proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyXmssGroup
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `xmssPk`: a step of a group of chains

As AArch64's (`Proof/SlhDsa/AArch64/VerifyXmssStep.lean`). Step `j` of a
group (`stepBody`): each lane's hash address set to `j`, the four `F`s, and
each lane whose digit is above `j` given its signature value back
(`step_ok`): each lane's value runs as `restoreRun` does
(`Proof/SlhDsa/VerifySpec.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.XmssPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest)
open VG.Proof.SlhDsa (adrsOf)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame regions_scr)
open VG.Proof.SlhDsa.PPC64LE.ForsPk (wo_add wo_sub wo_and wo_xor wo_li wo_addi wo_subi wo_lsl wo_lsr wo_mov wo_mulN
  copyW wp_flatRange bytesAt_cat lt_bit FieldPost.keep ACall acall_ok)

variable {p : Params}

/-- The value of a lane after the steps from `t₀` up to `j`. -/
def V (p : Params) (pk a : List Byte) (idx c d : Nat) (X : List Byte) (t₀ j : Nat) : List Byte :=
  (List.range (j - t₀)).foldl (fun v j' => if t₀ + j' < d then X else F p pk (adrsOf a 0 idx c (t₀ + j')) v) X

theorem V_succ (p : Params) (pk a : List Byte) (idx c d : Nat) (X : List Byte) {t₀ j : Nat} (h : t₀ ≤ j) :
    V p pk a idx c d X t₀ (j + 1) = if j < d then X else F p pk (adrsOf a 0 idx c j) (V p pk a idx c d X t₀ j) := by
  simp only [V]
  rw [show j + 1 - t₀ = (j - t₀) + 1 by omega, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil, show t₀ + (j - t₀) = j by omega]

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
  r22 : t.gpr .r22 = BitVec.ofNat 64 (4 * g)
  r23 : t.gpr .r23 = BitVec.ofNat 64 j
  r24 : t.gpr .r24 = BitVec.ofNat 64 t₀
  fields : ∀ k < 4, LaneF p t.mem S k (σ.gpr .r4).toNat (cOf p D g k)
  msg : ∀ k < 4, bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
    V p pk a (σ.gpr .r4).toNat (cOf p D g k) (D.getD (cOf p D g k) 0)
      (bytesAt σ.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n) t₀ j
  frame : Frame (aW p S σ.sp) tg.mem t.mem

/-! ## The hash addresses -/

/-- The hash addresses' fields. -/
def hW (p : Params) (S : Addr) : List Region :=
  (List.range 4).map fun k => ⟨at' S (Layout.laneA k + p.n + 28), 4⟩

/-- The four lanes' hash addresses set to `r23 = j`. -/
theorem hfields_ok (hz : Sz p) {t : State} {S : Addr} (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    {j : Nat} (hj : j < 2 ^ 32) (h23 : t.gpr .r23 = BitVec.ofNat 64 j) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep [.r9] t t' → Frame (hW p S) t.mem t'.mem →
      (∀ k < 4, bytesAt t'.mem (at' S (Layout.laneA k + p.n + 28)) 4 = toByte j 4) → WP isa (.block is) t' Q) :
    WP isa (.block ((List.range 4).flatMap (fun k => Impl.SlhDsa.PPC64LE.setFieldR .r19
      (Layout.laneA k + p.n + 28) .r23) ++ is)) t Q := by
  have hn32 := hz.n32
  have eA : ∀ i, Layout.laneA i = 3216 + 128 * i := fun _ => rfl
  refine wp_flatRange (P := fun i u => Keep [.r9] t u ∧ Frame (hW p S) t.mem u.mem ∧
      ∀ k < i, bytesAt u.mem (at' S (Layout.laneA k + p.n + 28)) 4 = toByte j 4) 4
    ⟨Rest.refl _ _, Frame.refl _ _, fun k hk => absurd hk (by omega)⟩ (fun i hi u is' ⟨ku, fu, bu⟩ k' => ?_)
    fun u ⟨ku, fu, bu⟩ => K u ku fu bu
  have hjv : (u.gpr .r23).toNat = j := by rw [ku.vg .r23, h23, BitVec.toNat_ofNat]; omega
  have hu19 : u.gpr .r19 = S := by rw [ku.vg .r19, h19]
  refine Blocks.setFieldR_ok (b := .r19) (r := .r23) ⟨by decide, by decide⟩ (by decide) (by rw [eA]; omega)
    (by rw [hjv]; exact hj) (by rw [hu19, ku.wr]; exact in_scr hw (by rw [eA]; omega))
    fun u' fp => k' u' ⟨ku.trans (FieldPost.keep fp), ?_, fun k hk => ?_⟩
  · have fr := fp.frame
    rw [hu19] at fr
    exact fu.trans (fr.mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · have fb := fp.bytes
    have fr := fp.frame
    rw [hu19, hjv] at fb
    rw [hu19] at fr
    by_cases e : k = i
    · subst e; exact fb
    · rw [bytesAt_frame fr (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (by rw [eA, eA]; omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by decide)]
      exact bu k (by omega)

/-! ## A lane's signature value back -/

/-- `restoreLane k` after step `j`: lane `k`'s message is its signature value
back if its digit is above `j`. -/
theorem restoreLane_ok (hz : Sz p) {g k j : Nat} (hg : 4 * g < p.len) (hk : k < 4) (hj : j < 16) {t : State}
    {S sig : Addr} {D : List Nat} (hI : LaneIn p S sig t) (hT : TblOk p D S t.mem)
    (h22 : t.gpr .r22 = BitVec.ofNat 64 (4 * g)) (h23 : t.gpr .r23 = BitVec.ofNat 64 j) {Q : State → Prop}
    (K : ∀ t', Keep [.r6, .r7, .r8, .r10, .r11, .r12] t t' →
      Frame [⟨at' S (Layout.laneA k + p.n + 32), p.n⟩] t.mem t'.mem →
      bytesAt t'.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
        (if j < digitAt t.mem S (cOf p D g k) then bytesAt t.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n
          else bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n) → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.restoreLane p k) t Q := by
  have hcl := cOf_lt hz hT.dlt g k
  simp only [Impl.SlhDsa.PPC64LE.Verify.restoreLane, Impl.SlhDsa.PPC64LE.Shake.layout, Layout.msgOff]
  refine WP.seq ?_
  refine chainOf_ok hz hg hk hI.r19 h22 hI.scr hT fun t₁ o₁ c₁ d₁ => wo_sub fun t₂ o₂ e₂ =>
    wo_lsr (by decide) fun t₃ o₃ e₃ => WP.block_nil ?_
  have hd16 : digitAt t.mem S (cOf p D g k) < 2 ^ 63 := by
    have := (t.mem (at' S (Layout.oDigits + cOf p D g k))).isLt; simp only [digitAt]; omega
  have v8 : t₃.gpr .r8 = BitVec.ofNat 64 (if j < digitAt t.mem S (cOf p D g k) then 1 else 0) := by
    rw [e₃, e₂, o₁.vg .r23, h23, d₁, lt_bit (by omega) hd16]
  have O3 : Only [.r10, .r8, .r7, .r6, .r11] t t₃ := (o₁.vcat (o₂.vcat o₃)).mono (by decide)
  have m3 : t₃.mem = t.mem := O3.mem
  have hI3 : LaneIn p S sig t₃ := hI.keep (by decide) O3.keep
  have x10₃ : t₃.gpr .r10 = BitVec.ofNat 64 (cOf p D g k) := by rw [o₃.vg .r10, o₂.vg .r10, c₁]
  have hb : isa.eval (.zero .d .r8) t₃ = some (decide ((if j < digitAt t.mem S (cOf p D g k) then 1 else 0) = 0)) :=
    eval_zero_ofNat _ _ (by split <;> decide) v8
  refine WP.ite _ hb (fun hb₁ => ?_) (fun hb₀ => ?_)
  · have hn : ¬ j < digitAt t.mem S (cOf p D g k) := by
      intro h; have := of_decide_eq_true hb₁; simp only [h, ↓reduceIte] at this; exact absurd this (by decide)
    refine WP.block_nil (K t₃ (O3.keep.mono (by decide)) (by rw [m3]; exact Frame.refl _ _) ?_)
    simp only [hn, ↓reduceIte, m3]
  · have hy : j < digitAt t.mem S (cOf p D g k) := by
      by_contra h; have := of_decide_eq_false hb₀; simp [h] at this
    have := sigCopy_ok hz hk hcl hI3 x10₃ (is := []) fun t' k' f' b' => WP.block_nil (K t' ((O3.keep.vcat k').mono
      (by decide)) (by rw [m3] at f'; exact f') (by simp only [b', hy, ↓reduceIte, m3]))
    simp only [List.append_nil] at this; exact this

/-! ## `XK` past a step's pieces -/

section
variable {σ t : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

theorem XK.laneIn (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32)
    (hx : XK p σ S sig pk a D t) : LaneIn p S sig t :=
  ⟨hx.r19, hx.r21, by rw [hx.r20]; exact hidx, by rw [hx.wr]; exact regions_scr hR,
    by rw [hx.rd, hR.rd_eq]; exact List.mem_singleton_self _,
    (hR.rd_scr _ (List.mem_singleton_self _)), by have := hR.rd_fit _ (List.mem_singleton_self _); simp at this; omega⟩

/-- The signature, which is apart from `scratch`, is as on entry. -/
theorem XK.sigB (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hx : XK p σ S sig pk a D t) {o l : Nat}
    (h : o + l ≤ p.xmssSigLen) : bytesAt t.mem (sig + BitVec.ofNat 64 o) l = bytesAt σ.mem (sig + BitVec.ofNat 64 o) l := by
  have hn32 := hz.n32
  have hd := hR.rd_scr _ (List.mem_singleton_self _)
  have hf := hR.rd_fit _ (List.mem_singleton_self _)
  simp only at hf
  refine bytesAt_frame hx.frame (fun r hr => ?_) (by omega)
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

/-- `XK` past a call that keeps the callee-saved registers and writes safe
ranges only. -/
theorem XK.call (hz : Sz p) (hx : XK p σ S sig pk a D t) {t' : State} (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr)
    (hsp : t'.sp = t.sp) (hg : ∀ r ∈ preserved, t'.gpr r = t.gpr r) {W : List Region}
    (hf : Frame W t.mem t'.mem) (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below t.sp t4Stack) :
    XK p σ S sig pk a D t' := by
  have hp : ∀ r : Reg, r ∉ ([.r0, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12] : List Reg) →
      r ∈ preserved := by
    intro r hr; cases r <;> simp_all [preserved]
  have hk : Keep [.r0, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12] t t' :=
    ⟨fun r hr => hg r (hp r hr), hrd, hwr, hsp⟩
  exact XK.stepS hz hx (by decide) hk hf fun r hr => by rw [← hx.sp]; exact hW r hr

/-- The `n + 32 + n` bytes of lane `k`. -/
theorem lane_bytes {m : Mem} {k : Nat} (hk : k < 4) (he : Env p m S pk a) {idx c j : Nat}
    (hF : LaneF p m S k idx c) (hh : bytesAt m (at' S (Layout.laneA k + p.n + 28)) 4 = toByte j 4) :
    bytesAt m (at' S (Layout.laneA k)) (2 * p.n + 32) =
      pk ++ adrsOf a 0 idx c j ++ bytesAt m (at' S (Layout.laneA k + p.n + 32)) p.n := by
  rw [show 2 * p.n + 32 = p.n + (16 + (4 + (4 + (4 + (4 + p.n))))) by omega]
  simp only [bytesAt_cat]
  rw [← he.seedA k hk, he.adrsA k hk, hF.ty,
    show Layout.laneA k + p.n + 16 + 4 = Layout.laneA k + p.n + 20 by omega, hF.kp,
    show Layout.laneA k + p.n + 20 + 4 = Layout.laneA k + p.n + 24 by omega, hF.ch,
    show Layout.laneA k + p.n + 24 + 4 = Layout.laneA k + p.n + 28 by omega, hh,
    show Layout.laneA k + p.n + 28 + 4 = Layout.laneA k + p.n + 32 by omega]
  simp only [adrsOf, List.append_assoc]

theorem F_th (hz : Sz p) {pk : List Byte} {ad : Adrs} (v : List Byte) (hpk : pk.length = p.n) (ha : ad.length = 32) :
    F p pk ad v = (famOf p).th pk (pk ++ ad ++ v) p.n :=
  (hz.fok.tw.F _ _ _ hpk ha).symm

/-- What a step keeps but the messages, from the step's start `t`. -/
structure Mid (p : Params) (σ tg : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (g t₀ j : Nat)
    (u : State) : Prop where
  xk : XK p σ S sig pk a D u
  r22 : u.gpr .r22 = BitVec.ofNat 64 (4 * g)
  r23 : u.gpr .r23 = BitVec.ofNat 64 j
  r24 : u.gpr .r24 = BitVec.ofNat 64 t₀
  fields : ∀ k < 4, LaneF p u.mem S k (σ.gpr .r4).toNat (cOf p D g k)
  frame : Frame (aW p S σ.sp) tg.mem u.mem

/-- Lane `k`'s restore within a step, then `rest`. -/
theorem restore_step (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32)
    {tg t : State} {g t₀ j k : Nat} (hg : 4 * g < p.len) (hk : k < 4) (hj : j < 16)
    (hM : Mid p σ tg S sig pk a D g t₀ j t) {rest : Prog isa} {Q : State → Prop}
    (K : ∀ t', Mid p σ tg S sig pk a D g t₀ j t' →
      bytesAt t'.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
        (if j < D.getD (cOf p D g k) 0 then bytesAt σ.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n
          else bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n) →
      (∀ k' < 4, k' ≠ k → bytesAt t'.mem (at' S (Layout.laneA k' + p.n + 32)) p.n =
        bytesAt t.mem (at' S (Layout.laneA k' + p.n + 32)) p.n) → WP isa rest t' Q) :
    WP isa (.seq (Impl.SlhDsa.PPC64LE.Verify.restoreLane p k) rest) t Q := by
  have hn32 := hz.n32
  have hcl := cOf_lt hz hM.xk.dlt g k
  have eA : ∀ i, Layout.laneA i = 3216 + 128 * i := fun _ => rfl
  refine WP.seq (restoreLane_ok hz hg hk hj (hM.xk.laneIn hR hidx) hM.xk.tb hM.r22 hM.r23 fun t' k' f' b' => ?_)
  have hW : ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + 32), p.n⟩ : Region)], ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l :=
    fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, _, rfl, .inr (.inr ⟨k, hk, .inl ⟨by omega, by simp only [Layout.strideA]; omega⟩⟩)⟩
  have dj : ∀ {o l : Nat}, (o + l ≤ Layout.laneA k + p.n + 32 ∨ Layout.laneA k + p.n + 32 + p.n ≤ o) →
      o + l ≤ 65536 → bytesAt t'.mem (at' S o) l = bytesAt t.mem (at' S o) l := fun h₁ h₂ =>
    bytesAt_frame f' (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S h₁ (by omega) (by rw [eA]; omega)) (by omega)
  have dig : digitAt t.mem S (cOf p D g k) = D.getD (cOf p D g k) 0 := hM.xk.dig _ hcl
  refine K t' ⟨XK.step hz hM.xk (by decide) k' f' hW, by rw [k'.vg .r22, hM.r22], by rw [k'.vg .r23, hM.r23],
    by rw [k'.vg .r24, hM.r24], fun i hi => ?_, hM.frame.trans (f'.sub fun r hr => ?_)⟩ ?_ ?_
  · have F := hM.fields i hi
    exact ⟨by rw [dj (by rw [eA, eA]; omega) (by rw [eA]; omega)]; exact F.ty,
      by rw [dj (by rw [eA, eA]; omega) (by rw [eA]; omega)]; exact F.kp,
      by rw [dj (by rw [eA, eA]; omega) (by rw [eA]; omega)]; exact F.ch⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact aW_sub hz hk (by omega) (by simp only [Layout.strideA]; omega)
  · rw [b', dig, hM.xk.sigB hz hR (cn_le hcl)]
  · intro k₂ hk₂ hne
    exact dj (by rw [eA, eA]; omega) (by rw [eA]; omega)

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

/-- Step `j` of a group. -/
theorem step_ok (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code)
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32)
    {tg t : State} {g t₀ j : Nat} (hg : 4 * g < p.len) (h0 : t₀ ≤ j) (hj : j < 15)
    (hS : SI p σ tg S sig pk a D g t₀ j t) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.stepBody p f) t fun t' =>
      SI p σ tg S sig pk a D g t₀ (j + 1) t' ∧ t'.gpr .r9 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 15 := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have eA : ∀ i, Layout.laneA i = 3216 + 128 * i := fun _ => rfl
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hR.scr_fit; simpa [scratchLen] using this
  have hwS : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hS.xk.wr]; exact regions_scr hR
  unfold Impl.SlhDsa.PPC64LE.Verify.stepBody
  simp only [Impl.SlhDsa.PPC64LE.Shake.layout, Layout.adrsOff]
  refine WP.seq ?_
  rw [← List.append_nil (List.flatMap _ _)]
  refine hfields_ok hz hS.xk.r19 hwS (by omega) hS.r23 fun t₁ k₁ f₁ b₁ => WP.block_nil ?_
  have X₁ : XK p σ S sig pk a D t₁ := XK.step hz hS.xk (by decide) k₁ f₁ (hW_safe hz)
  have F₁ : ∀ k < 4, LaneF p t₁.mem S k (σ.gpr .r4).toNat (cOf p D g k) := fun k hk => by
    have F := hS.fields k hk
    have dj : ∀ {o l : Nat}, (o + l ≤ Layout.laneA k + p.n + 28) → Layout.laneA k ≤ o →
        bytesAt t₁.mem (at' S o) l = bytesAt t.mem (at' S o) l := fun h₁ h₂ =>
      bytesAt_frame f₁ (fun r hr => by
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
        have := List.mem_range.mp hk'
        exact Offset.disjoint S (by simp only [Layout.laneA, Layout.oA, Layout.strideA] at h₁ h₂ ⊢; omega)
          (by rw [eA] at h₁; omega) (by rw [eA]; omega)) (by rw [eA] at h₁; omega)
    exact ⟨by rw [dj (by omega) (by omega)]; exact F.ty, by rw [dj (by omega) (by omega)]; exact F.kp,
      by rw [dj (by omega) (by omega)]; exact F.ch⟩
  have M₁ : ∀ k < 4, bytesAt t₁.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
      bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n := fun k hk =>
    bytesAt_frame f₁ (fun r hr => by
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
      have := List.mem_range.mp hk'
      exact Offset.disjoint S (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
        (by rw [eA]; omega) (by rw [eA]; omega)) (by omega)
  refine WP.seq ?_
  rw [ht]
  refine acall_ok hz T f.t4name (len := 2 * p.n + 32) (by omega) (by omega) (by omega) hz.fok.lenF X₁.r19
    (by rw [X₁.wr]; exact regions_scr hR) hfit X₁.spLe X₁.stkS fun t₂ hc => ?_
  have X₂ : XK p σ S sig pk a D t₂ := XK.call hz X₁ hc.rd hc.wr hc.sp hc.cs hc.frame (t4ch_safe hz)
  have keep2 : ∀ {o l : Nat}, o + l ≤ 65536 → (∀ k < 4, o + l ≤ Layout.laneA k + p.n + 32 ∨
      Layout.laneA k + p.n + 32 + p.n ≤ o) → workUsed ≤ o →
      bytesAt t₂.mem (at' S o) l = bytesAt t₁.mem (at' S o) l := fun hb hk hw =>
    bytesAt_frame hc.frame (fun r hr => by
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
  have F₂ : ∀ k < 4, LaneF p t₂.mem S k (σ.gpr .r4).toNat (cOf p D g k) := fun k hk => by
    have F := F₁ k hk
    have h' : ∀ {o : Nat}, Layout.laneA k + p.n + 16 ≤ o → o + 4 ≤ Layout.laneA k + p.n + 32 →
        bytesAt t₂.mem (at' S o) 4 = bytesAt t₁.mem (at' S o) 4 := fun h₁ h₂ =>
      keep2 (by rw [eA] at h₂; omega) (fun k' hk' => by simp only [Layout.laneA, Layout.oA, Layout.strideA] at h₁ h₂ ⊢; omega)
        (by simp only [workUsed]; rw [eA] at h₁; omega)
    exact ⟨by rw [h' (by omega) (by omega)]; exact F.ty, by rw [h' (by omega) (by omega)]; exact F.kp,
      by rw [h' (by omega) (by omega)]; exact F.ch⟩
  have Fv : ∀ k < 4, bytesAt t₂.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
      F p pk (adrsOf a 0 (σ.gpr .r4).toNat (cOf p D g k) j)
        (V p pk a (σ.gpr .r4).toNat (cOf p D g k) (D.getD (cOf p D g k) 0)
          (bytesAt σ.mem (sig + BitVec.ofNat 64 (cOf p D g k * p.n)) p.n) t₀ j) := fun k hk => by
    rw [ForsPk.ACall.outA hc (X₁.env.tabAt (o := Layout.oA) (.inl rfl)) hk, X₁.env.seedA 0 (by decide), lane_bytes hk X₁.env (F₁ k hk) (b₁ k hk), M₁ k hk,
      hS.msg k hk, F_th hz _ (TreeBase.env_pk X₁.env) (VG.Proof.SlhDsa.adrsOf_length (TreeBase.env_a16 X₁.env) _ _ _ _)]
  have hgx : ∀ r ∈ [Reg.r22, .r23, .r24], t₂.gpr r = t.gpr r := fun r hr => by
    rw [hc.cs r (by simp at hr; rcases hr with rfl | rfl | rfl <;> decide),
      k₁.gpr r (by simp at hr; rcases hr with rfl | rfl | rfl <;> decide)]
  have Fr₂ : Frame (aW p S σ.sp) tg.mem t₂.mem := (hS.frame.trans (f₁.sub (aW_of_safeA hz fun r hr => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      exact .inl ⟨_, _, rfl, .inr ⟨k, List.mem_range.mp hk, by omega, by simp only [Layout.strideA]; omega⟩⟩))).trans
    (hc.frame.sub (aW_of_safeA hz fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        have hk' := List.mem_range.mp hk
        exact .inl ⟨_, _, rfl, .inr ⟨k, hk', by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega,
          by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact .inl ⟨0, workUsed, by simp [at'], .inl (by omega)⟩
        · exact .inr (by rw [X₁.sp])))
  have M₂ : Mid p σ tg S sig pk a D g t₀ j t₂ :=
    ⟨X₂, by rw [hgx .r22 (by simp), hS.r22], by rw [hgx .r23 (by simp), hS.r23], by rw [hgx .r24 (by simp), hS.r24],
      F₂, Fr₂⟩
  refine restore_step hz hR hidx hg (k := 0) (by decide) (by omega) M₂ fun t₃ M₃ r₃ o₃ => ?_
  refine restore_step hz hR hidx hg (k := 1) (by decide) (by omega) M₃ fun t₄ M₄ r₄ o₄ => ?_
  refine restore_step hz hR hidx hg (k := 2) (by decide) (by omega) M₄ fun t₅ M₅ r₅ o₅ => ?_
  refine restore_step (rest := .block _) hz hR hidx hg (k := 3) (by decide) (by omega) M₅ fun t₆ M₆ r₆ o₆ => ?_
  refine wo_addi (by decide) (by decide) fun t₇ o₇ e₇ => wo_subi (by decide) (by decide) fun t₈ o₈ e₈ =>
    WP.block_nil ⟨⟨?_, ?_, ?_, ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩, ?_⟩
  · exact XK.regs hz M₆.xk (by decide) ((o₇.vcat o₈).keep) (by rw [o₈.mem, o₇.mem])
  · rw [o₈.vg .r22, o₇.vg .r22, M₆.r22]
  · rw [o₈.vg .r23, e₇, M₆.r23, BitVec.ofNat_add]
  · rw [o₈.vg .r24, o₇.vg .r24, M₆.r24]
  · rw [o₈.mem, o₇.mem]; exact M₆.fields k hk
  · rw [o₈.mem, o₇.mem, V_succ p pk a _ _ _ _ h0]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [o₆ 0 (by decide) (by decide), o₅ 0 (by decide) (by decide), o₄ 0 (by decide) (by decide), r₃, Fv 0 (by decide)]
    · rw [o₆ 1 (by decide) (by decide), o₅ 1 (by decide) (by decide), r₄, o₃ 1 (by decide) (by decide), Fv 1 (by decide)]
    · rw [o₆ 2 (by decide) (by decide), r₅, o₄ 2 (by decide) (by decide), o₃ 2 (by decide) (by decide), Fv 2 (by decide)]
    · rw [r₆, o₅ 3 (by decide) (by decide), o₄ 3 (by decide) (by decide), o₃ 3 (by decide) (by decide), Fv 3 (by decide)]
  · rw [o₈.mem, o₇.mem]; exact M₆.frame
  · rw [e₈, e₇, M₆.r23, BitVec.ofNat_add]

end

end VG.Proof.SlhDsa.PPC64LE.XmssPk
