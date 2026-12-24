module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaLow
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaBuild
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaSteps
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaComm
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvBatch
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ESym

/-!
# The IFMA inversion on x86-64: a batch

A batch's update and divsteps (`iter`), the next batch's low words and matrix.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma VG.Impl.Mont.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.X86_64.GV (gOk vOk gOnly vOnly weave_ok)

theorem st256_sc {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat} (hd : d + 32 ≤ size)
    (v : BitVec 256) : s.store256 (s.ea (sc d)) v = some { s with mem := s.mem.writeW (off base d) v } := by
  rw [ea_sc, hs.rdi, State.store256, ite_eq_left ⟨_, hs.wr, hs.contains hd (by decide)⟩]

theorem word_w256_in (m : Mem) (base : Addr) (d : Nat) (v : BitVec 256) {k : Nat} (hk : k < 4) :
    word (m.writeW (off base d) v) base (d + 8 * k) = qword256 v k := by
  simp only [Mont.word, off]
  rw [show base + BitVec.ofNat 64 (d + 8 * k) = base + BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * k) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add],
    readW_writeW_inside _ _ _ (k := 8 * k) (n := 8) (by omega) (by decide), qword256,
    show 64 * k = 8 * (8 * k) by omega]

theorem word_w256_out (m : Mem) (base : Addr) {d e : Nat} (v : BitVec 256) (h : d + 8 ≤ e ∨ e + 32 ≤ d)
    (hd : d + 8 ≤ 2 ^ 64) (he : e + 32 ≤ 2 ^ 64) : word (m.writeW (off base e) v) base d = word m base d :=
  Mem.readW_writeW_sep (Offset.sep base h hd he) (by decide)

theorem writeW256_outside' (m : Mem) (base : Addr) {d : Nat} (v : BitVec 256) (h : d + 32 ≤ 2 ^ 64) :
    Outside base d 32 m (m.writeW (off base d) v) :=
  VG.Proof.Bignum.X86_64.AmmSym.writeW256_outside m base v h

theorem vy_mem (s : State) (m : Mem) (r : VReg) : ({ s with mem := m } : State).vy r = s.vy r := by
  cases r <;> rfl

theorem evst_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (r : VReg) {d : Nat}
    (hd : d + 32 ≤ size) :
    WP isa (.block [.evStore (sc d) r]) s fun t => t = { s with mem := s.mem.writeW (off base d) (s.vy r) } := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, st256_sc hs hd, Option.some.injEq, exists_eq_left']

/-- `cwStores`: limbs `0 … 2` of the four numbers into `CW`. -/
theorem cwStores_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (D : Nat)
    (hD : oCW D + 96 ≤ size) :
    WP isa (.block (cwStores D)) s fun t => t = { s with mem := t.mem } ∧
      (∀ j < 3, ∀ k < 4, word t.mem base (oCW D + 32 * j + 8 * k) = qword256 (s.vy (X j)) k) ∧
      Outside base (oCW D) 96 s.mem t.mem := by
  have nw := hs.nowrap
  rw [show cwStores D = [.evStore (sc (oCW D + 32 * 0)) (X 0)] ++ ([.evStore (sc (oCW D + 32 * 1)) (X 1)] ++
      [.evStore (sc (oCW D + 32 * 2)) (X 2)]) from rfl, WP.block_append_iff]
  refine WP.mono (evst_ok hs (X 0) (by omega)) fun s₁ e1 => ?_
  have hs₁ : Scr s₁ base size := by subst e1; exact ⟨hs.rdi, hs.wr, hs.nowrap⟩
  rw [WP.block_append_iff]
  refine WP.mono (evst_ok hs₁ (X 1) (by omega)) fun s₂ e2 => ?_
  have hs₂ : Scr s₂ base size := by subst e2; exact ⟨hs₁.rdi, hs₁.wr, hs₁.nowrap⟩
  refine WP.mono (evst_ok hs₂ (X 2) (by omega)) fun t e3 => ?_
  subst e1; subst e2; subst e3
  refine ⟨rfl, fun j hj k hk => ?_, fun x hx => ?_⟩
  · simp only [vy_mem]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [word_w256_out _ _ _ (by omega) (by omega) (by omega), word_w256_out _ _ _ (by omega) (by omega) (by omega),
        word_w256_in _ _ _ _ hk]
    · rw [word_w256_out _ _ _ (by omega) (by omega) (by omega), word_w256_in _ _ _ _ hk]
    · rw [word_w256_in _ _ _ _ hk]
  · dsimp only
    rw [writeW256_outside' _ _ _ (by omega) x (by omega), writeW256_outside' _ _ _ (by omega) x (by omega),
      writeW256_outside' _ _ _ (by omega) x (by omega)]

theorem stepsFull_g : stepsFull.all gOk = true := by lit_decide
theorem stepsLast_g : stepsLast.all gOk = true := by lit_decide

theorem limb_v (D j : Nat) (o on : VReg) : (limb D j o on).all vOk = true := by
  unfold limb; split <;> split <;> (try split) <;> rfl

theorem upd_v (D : Nat) : (update D ++ cwStores D).all vOk = true := by
  simp only [update, List.all_append, List.all_flatMap, limb_v]
  rfl

open VG.X86_64.GV (GOnly withG gp withG_withG withG_gp) in
/-- Scalar code keeps all but the registers and flags. -/
theorem gonly_keep : ∀ (b : List Instr), (∀ y ∈ b, GOnly y) → ∀ {s : State} {Q : State → Prop},
    WP isa (.block b) s Q → WP isa (.block b) s fun t => Q t ∧ t = withG s (gp t)
  | [], _, s, _, h => WP.block_nil ⟨WP.block_nil_iff.mp h, (withG_gp s).symm⟩
  | i :: is, hb, s, Q, h => by
    obtain ⟨s', e, h'⟩ := WP.block_cons_iff.mp h
    have hs' := ((hb i (List.mem_cons_self ..)).only s s' e).1
    refine WP.block_cons_iff.mpr ⟨s', e, WP.mono (gonly_keep is (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h')
      fun t ⟨q, ht⟩ => ⟨q, ?_⟩⟩
    calc t = withG s' (gp t) := ht
      _ = withG s (gp t) := by rw [hs', withG_withG]

theorem in32 {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat} (hd : d + 32 ≤ size) :
    InRegions (s.rd ++ s.wr) (s.ea (sc d)) 32 := by
  rw [ea_sc, hs.rdi]; exact ⟨_, List.mem_append_right _ hs.wr, hs.contains hd (by decide)⟩

open VG.X86_64.GV (GOnly withG gp vy_withG gp_withG) in
/-- A batch's update, `CW`'s stores and divsteps: `steps` from the state with `rbx` negated. -/
theorem iter_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (D : Nat) (hD : oCnt D + 8 ≤ size)
    {steps : List Instr} (hst : steps.all gOk = true) {N : Nat} {T0 : Divstep.MSt}
    (hS : ∀ u : State, (∀ r, r ≠ .rbx → u.gpr r = s.gpr r) → u.gpr .rbx = ~~~s.gpr .rbx →
      WP isa (.block steps) u (StepsOut N T0 u)) :
    WP isa (.block (iter D steps)) s fun t => ∃ s₁ u : State,
      (∀ r, s₁.vy r = s.vy r) ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr ∧ s₁.gpr .rdi = s.gpr .rdi ∧
      UOut s₁ D u ∧ (∀ r, t.vy r = u.vy r) ∧
      (∀ j < 3, ∀ k < 4, word t.mem base (oCW D + 32 * j + 8 * k) = qword256 (u.vy (X j)) k) ∧
      Outside base (oCW D) 96 s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .rbx = BitVec.ofInt 64 (Divstep.msteps N T0).d ∧
      t.gpr .r9 = BitVec.ofInt 64 (Divstep.msteps N T0).u ∧ t.gpr .r10 = BitVec.ofInt 64 (Divstep.msteps N T0).v ∧
      t.gpr .r11 = BitVec.ofInt 64 (Divstep.msteps N T0).q ∧ t.gpr .r12 = BitVec.ofInt 64 (Divstep.msteps N T0).r ∧
      ∀ r, r ∉ chunkRegsR → t.gpr r = s.gpr r := by
  have nw := hs.nowrap
  have xg : ∀ y ∈ [Instr.alu .xor .rbx (.imm (-1))], GOnly y := fun y hy => by
    simp only [List.mem_singleton] at hy; subst hy; exact gOnly (by decide)
  rw [iter, List.append_assoc, WP.block_append_iff]
  refine WP.mono (gonly_keep _ xg (notRbx_ok s)) fun s₁ ⟨⟨n1, k1⟩, e1⟩ => ?_
  have hs₁ := hs.of_keeps k1 (by decide)
  rw [WP.block_append_iff]
  refine weave_ok (fun x hx => vOnly (List.all_eq_true.mp (upd_v D) x hx))
    (fun y hy => gOnly (List.all_eq_true.mp hst y hy)) ?_
  rw [WP.block_append_iff]
  refine WP.mono (update_ok s₁ D (fun i hi => in32 hs₁ (by simp only [oMT, oCnt] at hD ⊢; omega))
    (in32 hs₁ (by simp only [oMI, oCnt] at hD ⊢; omega))) fun u hu => ?_
  have hsu : Scr u base size := ⟨by rw [show u.gpr = s₁.gpr from congrArg GV.GP.gpr hu.gp]; exact hs₁.rdi,
    hu.wr ▸ hs₁.wr, nw⟩
  refine WP.mono (cwStores_ok hsu D (by simp only [oCW, oCnt] at hD ⊢; omega)) fun u₂ ⟨e2, w2, o2⟩ => ?_
  have g2 : u₂.gpr = s₁.gpr := by rw [e2]; exact congrArg GV.GP.gpr hu.gp
  refine WP.mono (gonly_keep _ (fun y hy => gOnly (List.all_eq_true.mp hst y hy)) (hS u₂ (fun r hr => by
    rw [g2, k1.1 r (by simp only [List.mem_singleton]; exact hr)]) (by rw [g2, n1])))
    fun t₃ ⟨⟨d3, u3, v3, q3, r3, k3⟩, e3⟩ => ?_
  refine WP.mono (gonly_keep _ xg (notRbx_ok t₃)) fun t ⟨⟨n4, k4⟩, e4⟩ => ?_
  have vt : ∀ r, t.vy r = u.vy r := fun r => by
    rw [e4, vy_withG, e3, vy_withG, e2]; cases r <;> rfl
  have mt : t.mem = u₂.mem := by rw [k4.2.1, k3.2.1]
  refine ⟨s₁, u, fun r => by rw [e1, vy_withG], by rw [e1]; rfl, by rw [e1]; rfl, by rw [e1]; rfl,
    k1.1 .rdi (by decide), hu, vt, fun j hj k hk => by rw [mt]; exact w2 j hj k hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [mt, o2 x hx, hu.mem, show s₁.mem = s.mem by rw [e1]; rfl]
  · rw [k4.2.2.1, k3.2.2.1, e2]; exact hu.rd.trans (by rw [e1]; rfl)
  · rw [k4.2.2.2, k3.2.2.2, e2]; exact hu.wr.trans (by rw [e1]; rfl)
  · rw [n4, d3, BitVec.not_not]
  · rw [k4.1 .r9 (by decide), u3]
  · rw [k4.1 .r10 (by decide), v3]
  · rw [k4.1 .r11 (by decide), q3]
  · rw [k4.1 .r12 (by decide), r3]
  · intro r hr
    have hb : r ≠ .rbx := fun h => hr (by subst h; decide)
    rw [k4.1 r (by simp only [List.mem_singleton]; exact hb), k3.1 r hr, g2, k1.1 r (by simp only [List.mem_singleton]; exact hb)]

end VG.Proof.Weierstrass.X86_64.IV
