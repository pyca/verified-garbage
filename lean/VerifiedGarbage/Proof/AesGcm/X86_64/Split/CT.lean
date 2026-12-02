module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Run
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.SealCT
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.FinTagCT
import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Run
meta import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.SealCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.FinTagCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.CT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Impl.AesGcm.X86_64.SealSplit
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Body
meta import VerifiedGarbage.Impl.AesGcm.X86_64.SealSplit
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Short.CT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Body

/-! ### `AesGcm.X86_64.Split.FinCT`, which this module and modules that import it used -/

section

/-!
# AES-GCM `seal_split` on x86-64: the end, in two runs

Untrusted: everything here is checked by Lean. `FinRel` states what
constant time needs of the end of `seal_split`: two runs from states that
hold the same public slots of `W`, the total length `N` in its slot, leak the
same trace. `Short.finish_rel` proves it of `Short.finishWith`
(`finRel_finishWith`), `oneCrypt_rel` and `oneTag_rel` of
`SealSplit.finCalls` (`finRel_calls`). Before it, `oneBlocks` keeps the
total length kept at `auxO` (`oneBlocks_aux`), and `fixTlen` puts it back
(`fixTlen_oneS`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.Short (ShortFacts KsOk KsRel FinI finish_rel)

/-- What constant time needs of the end `fin` of `seal_split`. -/
def FinRel (M : CtxMode) (fin : Prog isa) : Prop :=
  ∀ {Ctx W SP A D : Addr} {R al n N : Nat}, Lay Ctx (W + BitVec.ofNat 64 16) W SP → (R = 10 ∨ R = 12 ∨ R = 14) →
    n < 2 ^ 64 → (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩ →
    RelCT isa (OneS₂ M Ctx W SP R A al D n (some N)) fin fun _ _ => True

section
variable {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP) {M : CtxMode}
include L

/-- The total length put back, from `auxO`. -/
theorem fixTlen_oneS {R : Nat} {A : Addr} {al : Nat} {D : Addr} {n N : Nat} {T : Option Nat} {s : State}
    (h : OneS M Ctx W SP R A al D n T s) (haux : s.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N) :
    WP isa (.block SealSplit.fixTlen) s (OneS M Ctx W SP R A al D n (some N)) := by
  refine WP.mono (fixTlen_ok h.env haux) fun s' ⟨m, g, rd, wr⟩ => ?_
  have sep : ∀ d, (d + 8 ≤ 192 ∨ 200 ≤ d) → d + 8 ≤ 2560 →
      s'.mem.readW (W + BitVec.ofNat 64 d) 64 = s.mem.readW (W + BitVec.ofNat 64 d) 64 := by
    intro d hd hd'
    rw [m]
    exact Mem.readW_writeW_sep (Offset.sep W (by omega_using [hd]) (by have := L.ww; omega_using [hd']) (by have := L.ww; omega_using []))
      (by decide)
  have fW : Frame [⟨W + BitVec.ofNat 64 192, 8⟩] s.mem s'.mem := by
    rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  exact ⟨h.env.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact g _ (by decide)) rd wr,
    ⟨by rw [sep 176 (.inl (by decide)) (by decide)]; exact h.rounds.1, h.rounds.2⟩,
    by rw [sep 232 (.inr (by decide)) (by decide)]; exact h.aad,
    by rw [sep 184 (.inl (by decide)) (by decide)]; exact h.alen,
    by rw [sep 200 (.inr (by decide)) (by decide)]; exact h.dat,
    by rw [sep 208 (.inr (by decide)) (by decide)]; exact h.len,
    h.dA.of_eq rd wr, h.dD.of_eq rd wr, fun _ e => by cases e; rw [m, Mem.readW_writeW_self64],
    h.ext.keep rd wr fW fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact h.ext.cw.sub_right (Lay.wSub (by decide))⟩

/-- `oneBlocks`, keeping what is at `auxO`. -/
theorem oneBlocks_aux (B : BlkFn M) {R : Nat} {A : Addr} {al : Nat} {D : Addr} {n N : Nat} {T : Option Nat}
    (t_c : (below SP 24).Disjoint ⟨Ctx, 256⟩) (t_w : (below SP 24).Disjoint ⟨W, 2560⟩)
    (t_d : (below SP 24).Disjoint ⟨D, n⟩) (sp24 : 24 ≤ SP.toNat) {s : State}
    (h : OneS M Ctx W SP R A al D n T s) (haux : s.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N) :
    WP isa (oneBlocks B.enc) s fun s' =>
      OneS M Ctx W SP R A al (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) (some n) s' ∧
      s'.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N := by
  have hD := h.dD.ok.w
  refine WP.mono (oneBlocks_core L B.enc (Out := fun _ _ => True) ⟨h.env, h.rounds, h.dat, h.len, h.dD, t_c, t_w, t_d, sp24,
    h.ext⟩ (fun s₂ hi => WP.mono (obFrameE_ok L B hi) fun _ o => ⟨o.1, o.2.1, o.2.2.1, o.2.2.2.1, trivial⟩)
    (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)) fun s' ⟨P, _⟩ => ⟨ObPost.oneS L t_w h P, ?_⟩
  have d216 : ∀ r ∈ (⟨W + BitVec.ofNat 64 192, 24⟩ :: obFrame (W + BitVec.ofNat 64 16) W SP D (n / 16)),
      (⟨W + BitVec.ofNat 64 216, 8⟩ : Region).Disjoint r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Offset.disjoint W (.inr (by decide)) (by have := L.ww; omega_using []) (by have := L.ww; omega_using [])
    · exact ob_slots L hD (by have := h.dD.ok.lt; omega_using []) t_w (by decide) (by decide) r hr
  rw [P.frame.readW (Region.contains_self _ _) d216 (by decide), haux]

end

end VG.Proof.AesGcm.X86_64.Split

end

end

/-!
# AES-GCM `seal_split` on x86-64: constant time

Untrusted: everything here is checked by Lean. Two runs from states with the
same public arguments go through the same pieces: `prefix`'s blocks are
checked by the taint analysis from `W` (and the pointers they address), its
branches are on the number of whole blocks and of bytes left of `src_len`,
which is public, and its call gets the same public arguments in both runs
(`prefix_ct`); `body` runs `oneBlocks` and the end as `seal` does, a word
lower (`body_ct`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.StreamTo (BlkToFn step skip_rel copy_check)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

theorem preTest_check : ∃ hc, (taint.check (Taint.ofRegs [.r15]) (.block SealSplit.preTest) hc).isSome = true :=
  ⟨_, by taint_decide⟩
theorem preArgs_check :
    ∃ hc, (taint.check (Taint.ofRegs [.r13, .r14, .r15]) (.block SealSplit.preArgs) hc).isSome = true :=
  ⟨_, by taint_decide⟩
theorem copyArgs_check : ∃ hc, (taint.check (Taint.ofRegs [.r15]) (.block SealSplit.copyArgs) hc).isSome = true :=
  ⟨_, by taint_decide⟩
theorem rest_check : ∃ hc, (taint.check (Taint.ofRegs [.r15]) (.block SealSplit.rest) hc).isSome = true :=
  ⟨_, by taint_decide⟩
theorem fixTlen_check : ∃ hc, (taint.check (Taint.ofRegs [.r15]) (.block SealSplit.fixTlen) hc).isSome = true :=
  ⟨_, by taint_decide⟩

/-! ## `prefix`, in each run -/

section
variable {M : CtxMode} {Ctx W SP D S : Addr} {R n sl : Nat} {σ : State} (h : PP M Ctx W SP D S R n sl σ)
include h

/-- After `preTest`. -/
def G₁ (Ctx W SP : Addr) (sl : Nat) (σ s : State) : Prop :=
  Env Ctx (W + BitVec.ofNat 64 16) W SP s ∧ s.gpr .rax = BitVec.ofNat 64 (sl / 16) ∧
    s.zf = some (decide (sl / 16 = 0)) ∧ s.mem = σ.mem ∧ s.rd = σ.rd ∧ s.wr = σ.wr

/-- `G₁` but for the flags: what the call needs. -/
def G₀ (Ctx W SP : Addr) (sl : Nat) (σ s : State) : Prop :=
  Env Ctx (W + BitVec.ofNat 64 16) W SP s ∧ s.gpr .rax = BitVec.ofNat 64 (sl / 16) ∧
    s.mem = σ.mem ∧ s.rd = σ.rd ∧ s.wr = σ.wr

/-- After `preArgs`. -/
def G₂ (Ctx W SP D S : Addr) (R sl : Nat) (σ s : State) : Prop :=
  Env Ctx (W + BitVec.ofNat 64 16) W SP s ∧ s.gpr .rdi = Ctx ∧ s.gpr .rsi = BitVec.ofNat 64 R ∧
    s.gpr .rdx = W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48 ∧
    s.gpr .rcx = W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 ∧ s.gpr .r8 = S ∧
    s.gpr .r9 = BitVec.ofNat 64 (sl / 16) ∧ s.gpr .r10 = BitVec.ofNat 64 (sl / 16) ∧ s.gpr .r11 = D ∧
    s.gpr .rax = W + BitVec.ofNat 64 448 ∧ s.mem = σ.mem ∧ s.rd = σ.rd ∧ s.wr = σ.wr

/-- After `copyArgs`. -/
def G₃ (Ctx W SP D S : Addr) (R sl : Nat) (σ s : State) : Prop :=
  Mid2 Ctx W SP D S R sl σ s ∧ s.gpr .rcx = BitVec.ofNat 64 (sl % 16) ∧
    s.gpr .rsi = S + BitVec.ofNat 64 (16 * (sl / 16)) ∧ s.gpr .rdi = D + BitVec.ofNat 64 (16 * (sl / 16)) ∧
    s.zf = some (decide (sl % 16 = 0))

/-- After the bytes left copied: what the end needs. -/
def G₄ (Ctx W SP : Addr) (σ s : State) : Prop :=
  Env Ctx (W + BitVec.ofNat 64 16) W SP s ∧ s.rd = σ.rd ∧ s.wr = σ.wr

theorem g₁_wp : WP isa (.block SealSplit.preTest) σ (G₁ Ctx W SP sl σ) := by
  have := h.sl_le; have := h.data.ok.lt
  refine WP.mono (pre1_ok (sl := sl) (by omega_arith) h.env h.slen) fun s₁ ⟨ax₁, zf₁, g₁, m₁, rd₁, wr₁⟩ => ?_
  exact ⟨h.env.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact g₁ _ (by decide)) rd₁ wr₁, ax₁, zf₁, m₁, rd₁, wr₁⟩

omit h in
theorem g₂_wp (h : CallInputs M Ctx W SP D S R n sl σ) {s : State} (g : G₀ Ctx W SP sl σ s) : WP isa (.block SealSplit.preArgs) s (G₂ Ctx W SP D S R sl σ) := by
  obtain ⟨he, ax, m, rd, wr⟩ := g
  refine WP.mono (pre2_ok (R := R) (D := D) (S := S) he (by rw [m]; exact h.rounds) (by rw [m]; exact h.dat)
    (by rw [m]; exact h.src)) fun s₂ ⟨di, si, dx, cx, r8, r9, r10, r11, a, g₂, m₂, rd₂, wr₂⟩ => ?_
  exact ⟨he.keep g₂ rd₂ wr₂, di, si, dx, cx, r8, by rw [r9, ax], by rw [r10, ax], r11, a, m₂.trans m, rd₂.trans rd,
    wr₂.trans wr⟩

omit h in
theorem mid2_zero {s : State} (g : G₁ Ctx W SP sl σ s) (h0 : sl / 16 = 0) : Mid2 Ctx W SP D S R sl σ s := by
  obtain ⟨he, -, -, m, rd, wr⟩ := g
  refine ⟨he, rd, wr, by rw [m]; exact Frame.refl _ _, ?_, ?_, ?_⟩
  · rw [h0, m]; rfl
  · rw [h0, m]; rfl
  · rw [h0, m]; rfl

theorem g₃_wp {s : State} (H : Mid2 Ctx W SP D S R sl σ s) :
    WP isa (.block SealSplit.copyArgs) s (G₃ Ctx W SP D S R sl σ) := by
  have hn := h.data.ok.lt
  have hsl := h.sl_le
  have kp : ∀ d, 128 ≤ d → d + 8 ≤ 448 → s.mem.readW (W + BitVec.ofNat 64 d) 64 = σ.mem.readW (W + BitVec.ofNat 64 d) 64 :=
    fun d h₁ h₂ => H.frame.readW (Region.contains_self _ _) (slot_disj h (q := sl / 16) (by omega_arith) h₁ h₂) (by decide)
  refine WP.mono (pre3_ok (D := D) (S := S) (sl := sl) (by omega_arith) H.env (by rw [kp 200 (by decide) (by decide)]; exact h.dat)
    (by rw [kp 224 (by decide) (by decide)]; exact h.src) (by rw [kp 192 (by decide) (by decide)]; exact h.slen))
    fun s₃ ⟨cx₃, si₃, di₃, zf₃, g₃, m₃, rd₃, wr₃⟩ => ?_
  exact ⟨⟨H.env.keep g₃ rd₃ wr₃, rd₃.trans H.rd, wr₃.trans H.wr, by rw [m₃]; exact H.frame, by rw [m₃]; exact H.blocks,
    by rw [m₃]; exact H.ctr, by rw [m₃]; exact H.y⟩, cx₃, si₃, di₃, zf₃⟩

theorem g₄_copy_wp (h0 : sl % 16 ≠ 0) {s : State} (g : G₃ Ctx W SP D S R sl σ s) :
    WP isa copyLoop s (G₄ Ctx W SP σ) := by
  obtain ⟨H, cx₃, si₃, di₃, -⟩ := g
  have hn := h.data.ok.lt
  have hsl := h.sl_le
  have e1 : 16 * (sl / 16) + sl % 16 ≤ sl := by omega_arith
  have e2 : 16 * (sl / 16) + sl % 16 ≤ n := by omega_arith
  have sl64 : sl < 2 ^ 64 := by omega_arith
  have c1 : Covers [⟨S + BitVec.ofNat 64 (16 * (sl / 16)), sl % 16⟩] (s.rd ++ s.wr) := by
    rw [H.rd, H.wr]; exact covers_off' h.srcCov e1 sl64
  have c2 : Covers [⟨D + BitVec.ofNat 64 (16 * (sl / 16)), sl % 16⟩] s.wr := by
    rw [H.wr]; exact covers_off' h.data.wr e2 hn
  have hlp : LoopPre s (S + BitVec.ofNat 64 (16 * (sl / 16))) (D + BitVec.ofNat 64 (16 * (sl / 16))) (sl % 16) :=
    ⟨si₃, di₃, cx₃, by omega_arith, by omega_arith, c1, c2,
      (h.sD.sub_left (Offset.sub_base S (by omega_arith))).sub_right (Offset.sub_base D (by omega_arith))⟩
  refine WP.mono (copyLoop_ok s hlp) fun s₄ ⟨_, g₄, rd₄, wr₄⟩ => ⟨H.env.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact g₄ _ (by decide) (by decide)) rd₄ wr₄,
    rd₄.trans H.rd, wr₄.trans H.wr⟩

omit h in
/-- `rest` runs from any state with the environment. -/
theorem rest_runs {s : State} (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) :
    WP isa (.block SealSplit.rest) s fun _ => True := by
  have r192 := he.perm.wR (show 192 + 8 ≤ 2560 by decide)
  have r208 := he.perm.wR (show 208 + 8 ≤ 2560 by decide)
  have r200 := he.perm.wR (show 200 + 8 ≤ 2560 by decide)
  have w216 := he.perm.wW (show 216 + 8 ≤ 2560 by decide)
  have w208 := he.perm.wW (show 208 + 8 ≤ 2560 by decide)
  have w200 := he.perm.wW (show 200 + 8 ≤ 2560 by decide)
  unfold SealSplit.rest
  exact WP.of_runBlock ⟨_, by xrun [he.r15, r192, r208, r200, w216, w208, w200], trivial⟩

end

/-! ## `prefix`, in two runs -/

section
variable {M : CtxMode} {Ctx W SP D S : Addr} {R n sl : Nat} {σ σ' : State}
  (h : PP M Ctx W SP D S R n sl σ) (h' : PP M Ctx W SP D S R n sl σ')
include h h'

/-- After `prefix`'s call (or none): the bytes left copied, and `rest`. -/
theorem tail_rel :
    RelCT isa (fun a b => Mid2 Ctx W SP D S R sl σ a ∧ Mid2 Ctx W SP D S R sl σ' b)
      (.seq (.block SealSplit.copyArgs) (.seq (.ite .e (.block []) copyLoop) (.block SealSplit.rest)))
      fun _ _ => True := by
  have r15 : ∀ {s₁ s₂ : State}, Env Ctx (W + BitVec.ofNat 64 16) W SP s₁ → Env Ctx (W + BitVec.ofNat 64 16) W SP s₂ →
      ∀ r ∈ [Reg.r15], s₁.gpr r = s₂.gpr r := fun e₁ e₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [e₁.r15, e₂.r15]
  refine RelCT.seq (step [.r15] copyArgs_check (F₁ := Mid2 Ctx W SP D S R sl σ) (F₂ := Mid2 Ctx W SP D S R sl σ')
    (fun _ _ g => r15 g.1.env g.2.env) (fun _ _ g => g) (fun _ g => g₃_wp h g) (fun _ g => g₃_wp h' g)) ?_
  refine RelCT.seq (R := fun a b => G₄ Ctx W SP σ a ∧ G₄ Ctx W SP σ' b)
    (RelCT.ite (fun _ _ g => by simp only [eval, g.1.2.2.2.2, g.2.2.2.2.2]) ?_ ?_) ?_
  · exact skip_rel fun _ _ g => ⟨⟨g.1.1.1.env, g.1.1.1.rd, g.1.1.1.wr⟩, ⟨g.1.2.1.env, g.1.2.1.rd, g.1.2.1.wr⟩⟩
  · refine StreamTo.RelCT.of_imp (sl % 16 ≠ 0) (fun _ _ g => by
      have e := g.2; simp only [eval, g.1.1.2.2.2.2] at e; simpa using e) fun h0 => ?_
    refine step [.rsi, .rdi, .rcx] copy_check (F₁ := G₃ Ctx W SP D S R sl σ) (F₂ := G₃ Ctx W SP D S R sl σ')
      (fun _ _ g r hr => ?_) (fun _ _ g => g.1) (fun _ g => g₄_copy_wp h h0 g) (fun _ g => g₄_copy_wp h' h0 g)
    obtain ⟨⟨-, cx₁, si₁, di₁, -⟩, ⟨-, cx₂, si₂, di₂, -⟩⟩ := g.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [si₁, si₂]
    · rw [di₁, di₂]
    · rw [cx₁, cx₂]
  exact (step [.r15] rest_check (F₁ := G₄ Ctx W SP σ) (F₂ := G₄ Ctx W SP σ') (fun _ _ g => r15 g.1.1 g.2.1)
    (fun _ _ g => g) (fun _ g => rest_runs g.1) (fun _ g => rest_runs g.1)).mono (fun _ _ g => g) fun _ _ _ => trivial

end

/-! ## `body`, in two runs -/

section
variable {M : CtxMode} {Ctx W SP A D : Addr} {R al n : Nat} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
  (kw : (below SP 56).Disjoint ⟨W, 2560⟩) (kd : (below SP 56).Disjoint ⟨D, n⟩)
  (kM : (below SP 56).Disjoint ⟨Ctx, M.len⟩) (ka : (below SP 56).Disjoint ⟨A, al⟩) (sp : 56 ≤ SP.toNat)
include L kw kd kM ka sp

omit L in
/-- What `oneBlocks` needs, a word lower. -/
theorem oneS_pushed {T : Option Nat} {s : State} (h : OneS M Ctx W SP R A al D n T s) :
    OneS M Ctx W (SP - BitVec.ofNat 64 8) R A al D n T (pushed [Reg.rax] s) := by
  obtain ⟨f₀, -⟩ := push_frame h.env (by omega_arith)
  have b8 : Region.Sub (below SP 8) (below SP 56) := below_sub (by decide) (by decide)
  have one : ∀ {r : Region}, (below SP 56).Disjoint r → ∀ r' ∈ [below SP 8], r.Disjoint r' := fun hd r' hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (hd.sub_left b8).symm
  have rW : ∀ d, d + 8 ≤ 2560 →
      (pushed [Reg.rax] s).mem.readW (W + BitVec.ofNat 64 d) 64 = s.mem.readW (W + BitVec.ofNat 64 d) 64 :=
    fun d hd => f₀.readW (r := ⟨W + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _)
      (one (kw.sub_right (Lay.wSub hd))) (by decide)
  have b := below8_sub (SP := SP) (k := 8) (by decide)
  exact ⟨env_pushed h.env, ⟨by rw [rW 176 (by decide)]; exact h.rounds.1, h.rounds.2⟩,
    by rw [rW 232 (by decide)]; exact h.aad, by rw [rW 184 (by decide)]; exact h.alen,
    by rw [rW 200 (by decide)]; exact h.dat, by rw [rW 208 (by decide)]; exact h.len,
    ⟨by rw [pushed_rd, pushed_wr]; exact covers_ins h.dA.rd, h.dA.lt, h.dA.wrap, h.dA.st, h.dA.w, ka.sub_left b⟩,
    ⟨⟨by rw [pushed_rd, pushed_wr]; exact covers_ins h.dD.ok.rd, h.dD.ok.lt, h.dD.ok.wrap, h.dD.ok.st, h.dD.ok.w,
      kd.sub_left b⟩, by rw [pushed_wr]; exact covers_tail h.dD.wr, h.dD.ctx⟩,
    fun N hN => by rw [rW 192 (by decide)]; exact h.tlen N hN,
    ⟨h.ext.w, h.ext.cs, h.ext.cw, h.ext.cd, kM.sub_left (below8_sub (by decide)),
      by rw [pushed_rd, pushed_wr]; exact covers_ins h.ext.cov, M.frame f₀ (one kM) h.ext.w h.ext.ok⟩⟩

omit L kd kM ka sp in
/-- What is at `auxO`, after the push. -/
theorem aux_pushed {N : Nat} {s : State} (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (sp8 : 8 ≤ SP.toNat)
    (h : s.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N) :
    (pushed [Reg.rax] s).mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N := by
  obtain ⟨f₀, -⟩ := push_frame he sp8
  have b8 : Region.Sub (below SP 8) (below SP 56) := below_sub (by decide) (by decide)
  rw [f₀.readW (r := ⟨W + BitVec.ofNat 64 216, 8⟩) (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ((kw.sub_left b8).sub_right (Lay.wSub (by decide))).symm) (by decide), h]

/-- `body`, in two runs, from states holding the total length `N` at `auxO`. -/
theorem body_ct (B : BlkFn M) {fin : Prog isa} (hfin : FinRel M fin) {N : Nat} :
    RelCT isa (fun s₁ s₂ =>
        (OneS M Ctx W SP R A al D n none s₁ ∧ s₁.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N) ∧
        (OneS M Ctx W SP R A al D n none s₂ ∧ s₂.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N))
      (.frame (.push [.rax]) (.seq (oneBlocks B.enc) (.seq (.block SealSplit.fixTlen) fin)) (.pop .rax 1))
      fun _ _ => True := by
  have kc : (below SP 56).Disjoint ⟨Ctx, 256⟩ := kM.sub_right (Region.sub_prefix M.ge)
  have L' := lay_pushed L kc kw
  have sub : ∀ {k : Nat}, k + 8 ≤ 56 → Region.Sub (below (SP - BitVec.ofNat 64 8) k) (below SP 56) :=
    fun hk => below8_sub hk
  have t_c := kc.sub_left (sub (k := 24) (by decide))
  have t_w := kw.sub_left (sub (k := 24) (by decide))
  have t_d := kd.sub_left (sub (k := 24) (by decide))
  have sp24 : 24 ≤ (SP - BitVec.ofNat 64 8).toNat := by rw [toNat_sub_ofNat (by omega_arith)]; omega_arith
  have bl := oneBlocksE_rel B L' (R := R) (A := A) (al := al) (D := D) (n := n) (T := none) t_c t_w t_d sp24
  have hw : ∀ s, OneS M Ctx W (SP - BitVec.ofNat 64 8) R A al D n none s ∧
      s.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N →
      WP isa (oneBlocks B.enc) s fun s' =>
        OneS M Ctx W (SP - BitVec.ofNat 64 8) R A al (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16))
          (some n) s' ∧ s'.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N :=
    fun s g => oneBlocks_aux L' B t_c t_w t_d sp24 g.1 g.2
  refine StreamTo.RelCT.of_imp ((R = 10 ∨ R = 12 ∨ R = 14) ∧ (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩ ∧ n < 2 ^ 64)
    (fun _ _ g => ⟨g.1.1.rounds.2, g.1.1.dD.ok.w, g.1.1.dD.ok.lt⟩) fun ⟨hR, hDW, hn⟩ => ?_
  have pre : ∀ s, OneS M Ctx W SP R A al D n none s ∧ s.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N →
      OneS M Ctx W (SP - BitVec.ofNat 64 8) R A al D n none (pushed [Reg.rax] s) ∧
        (pushed [Reg.rax] s).mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N :=
    fun s g => ⟨oneS_pushed kw kd kM ka sp g.1, aux_pushed kw g.1.env (by omega_arith) g.2⟩
  refine RelCT.frame (R := fun _ _ => True) (fun _ _ g => by rw [g.1.1.env.rsp, g.2.1.env.rsp]) ?_
  refine RelCT.seq (rel_wp (bl.mono (fun _ _ g => by
      obtain ⟨s₁, s₂, ⟨g₁, g₂⟩, rfl, rfl⟩ := g
      exact ⟨(pre _ g₁).1, (pre _ g₂).1⟩) fun _ _ g => g) (fun _ _ g => by
      obtain ⟨s₁, s₂, ⟨g₁, g₂⟩, rfl, rfl⟩ := g
      exact ⟨pre _ g₁, pre _ g₂⟩) hw hw) ?_
  refine RelCT.seq (step [.r15] fixTlen_check
    (fun _ _ g r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [g.2.1.1.env.r15, g.2.2.1.env.r15])
    (fun _ _ g => g.2) (fun _ g => fixTlen_oneS L' g.1 g.2) (fun _ g => fixTlen_oneS L' g.1 g.2)) ?_
  exact hfin L' hR (by omega_arith) (hDW.sub_left (Offset.sub_base D (by omega_arith)))

end

/-- What constant time needs of `seal_split`'s code after `prefix`: what
`body_ct` says of `SealSplit.body`. -/
def BodyRel (M : CtxMode) (body : Prog isa) : Prop :=
  ∀ {Ctx W SP A D : Addr} {R al n : Nat}, Lay Ctx (W + BitVec.ofNat 64 16) W SP →
    (below SP 56).Disjoint ⟨W, 2560⟩ → (below SP 56).Disjoint ⟨D, n⟩ → (below SP 56).Disjoint ⟨Ctx, M.len⟩ →
    (below SP 56).Disjoint ⟨A, al⟩ → 56 ≤ SP.toNat → ∀ {N : Nat},
    RelCT isa (fun s₁ s₂ =>
        (OneS M Ctx W SP R A al D n none s₁ ∧ s₁.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N) ∧
        (OneS M Ctx W SP R A al D n none s₂ ∧ s₂.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N))
      body fun _ _ => True

/-! ## After the entry, in two runs -/

/-- Related pairs of states, one pair at a time. -/
theorem rel_each {P Q : State → State → Prop} {c : Prog isa}
    (h : ∀ a b, P a b → RelCT isa (fun x y => x = a ∧ y = b) c Q) : RelCT isa P c Q :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂ => h s₁ s₂ hp s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂

end VG.Proof.AesGcm.X86_64.Split
