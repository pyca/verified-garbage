module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaLow
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaBuild
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaSteps
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaComm
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaRun
public import VerifiedGarbage.Impl.X86_64Scal
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import VerifiedGarbage.Proof.Divstep.Batch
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

/-! ## What a batch keeps -/

open VG.Proof.Divstep

/-- `f`, `g`, `a`, `b` by lane. -/
def w4 (f g a b : Int) : Nat → Int
  | 0 => f | 1 => g | 2 => a | _ => b

/-- The matrix a batch's update applies: `N` steps from `d`, `f`, `g`. -/
abbrev pend (N : Nat) (d f g : Int) : MSt := msteps N (MSt.init d f g)

/-- What holds of the inversion throughout, for the modulus `m` and `m' = -m⁻¹ mod 2^52`. -/
structure IGlob (base : Addr) (size D m mi : Nat) (x : Int) : Prop where
  lay : oCnt D + 8 ≤ size
  wrap : base.toNat + size ≤ 2 ^ 64
  m2 : m % 2 = 1
  m1 : 1 < m
  m384 : m < @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 384
  hmi : (m * mi + 1) % 2 ^ 52 = 0
  hmi64 : mi < 2 ^ 64
  x0 : 0 ≤ x
  xm : x < m

/-- The state at the top of a batch: `f`, `g`, `a`, `b` in `X`, the matrix of
`N` steps from `d`, `f`, `g` times `2^(51 - N)` in lanes, the steps' `d` in
`rbx` and their `f`, `g` (negated) modulo `2^64` in `r14`, `r15`. -/
structure BInv (base : Addr) (size D m mi : Nat) (x c : Int) (j n N : Nat) (d f g a b : Int) (s : State) : Prop where
  scr : Scr s base size
  xr : XRep s (w4 f g a b)
  bo : BuildOk s (2 ^ (51 - N) * (pend N d f g).u) (2 ^ (51 - N) * (pend N d f g).v)
    (2 ^ (51 - N) * (pend N d f g).q) (2 ^ (51 - N) * (pend N d f g).r)
  tb : TblOk s D m mi
  bs : word s.mem base (oBS D) = 2 ^ 51
  run : RunOk m x c j n d f g a b
  hN : N ≤ 51
  hn : n + N ≤ 885
  rbx : s.gpr .rbx = BitVec.ofInt 64 (pend N d f g).d
  r14 : ((s.gpr .r14).toNat : Int) % 2 ^ 64 = -(pend N d f g).f % 2 ^ 64
  r15 : ((s.gpr .r15).toNat : Int) % 2 ^ 64 = -(pend N d f g).g % 2 ^ 64

theorem XRep.congr {s t : State} {w w' : Nat → Int} (h : XRep s w) (hv : ∀ j < 8, t.vy (X j) = s.vy (X j))
    (hw : ∀ k < 4, w k = w' k) : XRep t w' :=
  ⟨fun j hj k hk => by rw [hv j hj]; exact h.lt j hj k hk, fun k hk => by
    rw [← hw k hk, ← h.val k hk, V8_congr (f := fun j => ((qword256 (t.vy (X j)) k).toNat : Int))
      (g := fun j => ((qword256 (s.vy (X j)) k).toNat : Int)) fun j hj => by simp only [hv j hj]]⟩

theorem BuildOk.congr {s t : State} {u v q r : Int} (h : BuildOk s u v q r) (hv : ∀ x, t.vy x = s.vy x) :
    BuildOk t u v q r :=
  ⟨fun k hk => by rw [hv]; exact h.d k hk, fun k hk => by rw [hv]; exact h.a k hk,
    fun k hk => by rw [hv, hv]; exact h.md k hk, fun k hk => by rw [hv, hv]; exact h.ma k hk,
    fun k hk => by rw [hv]; exact h.unb k hk, fun k hk => by rw [hv]; exact h.unb6 k hk,
    fun k hk => by rw [hv]; exact h.mask k hk⟩

theorem outside_w256 {base : Addr} {o n : Nat} {m m' : Mem} (h : Outside base o n m m') {d : Nat}
    (hd : d + 32 ≤ o ∨ o + n ≤ d) (hd' : d + 32 < 2 ^ 64) : m'.readW (off base d) 256 = m.readW (off base d) 256 :=
  (Mem.readW_congr fun i hi => (h _ (by
    rw [ofs_off base (by omega_using [hd', hi])]; omega_using [hd, hi])).symm).symm

theorem TblOk.of_outside {s t : State} {base : Addr} {D m mi o n : Nat} (h : TblOk s D m mi)
    (hO : Outside base o n s.mem t.mem) (ho : oMI D + 32 ≤ o) (hw : o < 2 ^ 64)
    (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) : TblOk t D m mi := by
  refine ⟨fun j hj k hk => ?_, fun k hk => ?_⟩
  · rw [ea_sc, ht, outside_w256 hO (Or.inl (by simp only [oMT, oMI] at ho ⊢; omega)) (by simp only [oMT, oMI] at ho ⊢; omega),
      ← hs, ← ea_sc]
    exact h.mt j hj k hk
  · rw [ea_sc, ht, outside_w256 hO (Or.inl ho) (by omega), ← hs, ← ea_sc]
    exact h.mi k hk

theorem TblOk.congr {s t : State} {D m mi : Nat} (h : TblOk s D m mi) (hm : t.mem = s.mem)
    (hr : t.gpr .rdi = s.gpr .rdi) : TblOk t D m mi :=
  ⟨fun j hj k hk => by rw [ea_sc, hr, hm, ← ea_sc]; exact h.mt j hj k hk,
    fun k hk => by rw [ea_sc, hr, hm, ← ea_sc]; exact h.mi k hk⟩

/-- Instructions of general-purpose registers, flags and memory alone. -/
def vkI : Instr → Bool
  | .neg _ | .shld .. => true
  | i => scalarI i

theorem exec_vk {i : Instr} (hi : vkI i = true) {s t : State} (h : exec i s = some t) : ∀ r, t.vy r = s.vy r := by
  have sc : scalarI i = true → ∀ r, t.vy r = s.vy r := fun hs r => by
    obtain ⟨x, y, -⟩ := exec_zvec hs h
    have z := exec_hvec hs h
    cases r <;> simp only [State.vy, State.ymm, x, y, z]
  cases i
  case neg d =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; intro r; cases r <;> rfl
  case shld a b n =>
    simp only [reduceExec] at h; unfold execShld at h
    split at h
    · cases h; intro r; cases r <;> rfl
    · cases h
  all_goals (revert hi; simp only [vkI]; intro hi; exact sc hi)

theorem vk_keep : ∀ (b : List Instr), b.all vkI = true → ∀ {s : State} {Q : State → Prop},
    WP isa (.block b) s Q → WP isa (.block b) s fun t => Q t ∧ ∀ r, t.vy r = s.vy r
  | [], _, s, _, h => WP.block_nil ⟨WP.block_nil_iff.mp h, fun _ => rfl⟩
  | i :: is, hb, s, Q, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hb
    obtain ⟨s', e, h'⟩ := WP.block_cons_iff.mp h
    have hs' := exec_vk hb.1 e
    exact WP.block_cons_iff.mpr ⟨s', e, WP.mono (vk_keep is hb.2 h') fun t ⟨q, ht⟩ => ⟨q, fun r => by
      rw [ht, hs']⟩⟩

theorem lowWords_vk (D : Nat) : (lowWords D).all vkI = true := rfl

theorem shl33_vk : shl33.all vkI = true := rfl

theorem cntDec_vk (D : Nat) : (cntDec D).all vkI = true := rfl

/-- `f` modulo `2^128` from its first three limbs. -/
theorem l3_mod (z : Nat → Int) :
    (V8 z - 2 ^ 51 * (2 ^ 52) ^ 7) % 2 ^ 128 = (z 0 + 2 ^ 52 * z 1 + 2 ^ 104 * z 2) % 2 ^ 128 := by
  have hB : (2 : Int) ^ 52 = 2 ^ 24 * 2 ^ 28 := by norm_num
  have h104 : (2 : Int) ^ 104 = (2 ^ 24 * 2 ^ 28) ^ 2 := by norm_num
  have h128 : (2 : Int) ^ 128 = (2 ^ 24) ^ 3 * (2 ^ 28) ^ 2 := by norm_num
  have h51 : (2 : Int) ^ 51 = 2 ^ 24 * 2 ^ 27 := by norm_num
  simp only [V8]
  rw [h128, h104, hB, h51]
  generalize (2 : Int) ^ 24 = P
  generalize (2 : Int) ^ 28 = Q
  rw [show z 0 + P * Q * z 1 + (P * Q) ^ 2 * z 2 + (P * Q) ^ 3 * z 3 + (P * Q) ^ 4 * z 4 + (P * Q) ^ 5 * z 5 +
      (P * Q) ^ 6 * z 6 + (P * Q) ^ 7 * z 7 - P * 2 ^ 27 * (P * Q) ^ 7 =
      (z 0 + P * Q * z 1 + (P * Q) ^ 2 * z 2) + P ^ 3 * Q ^ 2 * (Q * z 3 + P * Q ^ 2 * z 4 + P ^ 2 * Q ^ 3 * z 5 +
        P ^ 3 * Q ^ 4 * z 6 + P ^ 4 * Q ^ 5 * z 7 - 2 ^ 27 * P ^ 5 * Q ^ 5) by ring,
    Int.add_mul_emod_self_left]

theorem cntDec_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D k : Nat} (hd : oCnt D + 8 ≤ size)
    (hk : 1 ≤ k) (hk' : k < 2 ^ 64) (hv : word s.mem base (oCnt D) = BitVec.ofNat 64 k) :
    WP isa (.block (cntDec D)) s fun t => t.mem = s.mem.writeW (off base (oCnt D)) (BitVec.ofNat 64 (k - 1)) ∧
      isa.eval .ne t = some (decide (k - 1 ≠ 0)) ∧ (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧
      (∀ r, t.vy r = s.vy r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have e : BitVec.ofNat 64 k - 1 = BitVec.ofNat 64 (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  refine WP.mono (vk_keep _ (cntDec_vk D) (Q := fun t =>
    t.mem = s.mem.writeW (off base (oCnt D)) (BitVec.ofNat 64 (k - 1)) ∧ isa.eval .ne t = some (decide (k - 1 ≠ 0)) ∧
      (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr) ?_)
    fun t ⟨h, v⟩ => ⟨h.1, h.2.1, h.2.2.1, v, h.2.2.2⟩
  rw [cntDec, show [Instr.mov .rax (.mem (sc (oCnt D))), .alu .sub .rax (.imm 1), .store (sc (oCnt D)) .rax] =
    [.mov .rax (.mem (sc (oCnt D))), .alu .sub .rax (.imm 1)] ++ [.store (sc (oCnt D)) .rax] from rfl,
    WP.block_append_iff]
  have h1 : WP isa (.block [.mov .rax (.mem (sc (oCnt D))), .alu .sub .rax (.imm 1)]) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (k - 1) ∧ isa.eval .ne t = some (decide (k - 1 ≠ 0)) ∧
        (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
    irun [load_sc hs hd]
    refine ⟨by rw [hv, e], ?_, fun r hr => by simp only [hr, ↓reduceIte]⟩
    rw [hv, e]
    show (some (BitVec.ofNat 64 (k - 1) == 0)).map (!·) = _
    simp only [Option.map_some, Option.some.injEq]
    by_cases h : k - 1 = 0
    · simp [h]
    · have : BitVec.ofNat 64 (k - 1) ≠ 0 := fun e => by
        have h2 := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at h2
        omega
      rw [show (BitVec.ofNat 64 (k - 1) == 0) = false from beq_eq_false_iff_ne.mpr this]
      simp [h]
  refine WP.mono h1 fun t₁ ⟨r1, ev1, g1, m1, rd1, wr1⟩ => ?_
  have hs₁ : Scr t₁ base size := ⟨by rw [g1 .rdi (by decide)]; exact hs.rdi, wr1 ▸ hs.wr, hs.nowrap⟩
  refine WP.block_cons_iff.mpr ⟨{ t₁ with mem := t₁.mem.writeW (off base (oCnt D)) (t₁.gpr .rax) },
    by simp only [reduceExec]; exact store_sc hs₁ hd _, WP.block_nil
    ⟨by rw [r1, m1], ev1, fun r hr => g1 r (by simpa using hr), rd1, wr1⟩⟩

/-- A batch's update and steps on the numbers: the update gives `-M (f, g)` of
the pending matrix `M` and a run one update on, its limbs in `CW`. -/
theorem iter_num {base : Addr} {size D m mi : Nat} {x c : Int} {j n N : Nat} {d f g a b : Int} {s : State}
    (G : IGlob base size D m mi x) (B : BInv base size D m mi x c j n N d f g a b s)
    {steps : List Instr} (hst : steps.all gOk = true) {N' : Nat}
    (hS : ∀ u : State, (∀ r, r ≠ .rbx → u.gpr r = s.gpr r) → u.gpr .rbx = ~~~s.gpr .rbx →
      WP isa (.block steps) u
        (StepsOut N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g)) u)) :
    WP isa (.block (iter D steps)) s fun t => ∃ a' b' : Int,
      XRep t (w4 (-(pend N d f g).f) (-(pend N d f g).g) a' b') ∧
      RunOk m x c (j + 1) (n + N) (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g) a' b' ∧
      (∀ j < 3, ∀ k < 4, word t.mem base (oCW D + 32 * j + 8 * k) = qword256 (t.vy (X j)) k) ∧
      Outside base (oCW D) 96 s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .rbx = BitVec.ofInt 64 (msteps N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g))).d ∧
      t.gpr .r9 = BitVec.ofInt 64 (msteps N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g))).u ∧
      t.gpr .r10 = BitVec.ofInt 64 (msteps N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g))).v ∧
      t.gpr .r11 = BitVec.ofInt 64 (msteps N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g))).q ∧
      t.gpr .r12 = BitVec.ofInt 64 (msteps N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g))).r ∧
      (∀ r, r ∉ chunkRegsR → t.gpr r = s.gpr r) ∧ (∀ r ∈ keptRegs, t.vy r = s.vy r) := by
  refine WP.mono (iter_ok B.scr D G.lay hst hS)
    fun t ⟨s₁, u, v1, m1, rd1, wr1, di1, hu, vt, cw, o, rdt, wrt, rb, r9, r10, r11, r12, kp⟩ => ?_
  have hm2 : (m : Int) % 2 = 1 := by have := G.m2; omega
  have hm0 : (0 : Int) < m := by have := G.m1; omega
  have hf := B.run.f_odd hm2
  obtain ⟨⟨f0, f1⟩, ⟨g0, g1⟩⟩ := B.run.fg_le hm2 hm0 G.x0 (by have := G.xm; omega)
  obtain ⟨e0, e1⟩ := rows_dvd (d := d) (g := g) hf B.hN
  have m384 := pow_int G.m384
  obtain ⟨xu, n0, n1, ⟨ka, ka0, ka1, hka⟩, ⟨kb, kb0, kb1, hkb⟩⟩ :=
    update_num (w := w4 f g a b) (m := m) (mi := mi) (D := D) (B.xr.congr (fun j _ => v1 _) fun _ _ => rfl) (B.bo.congr v1)
      (B.tb.congr m1 di1) (matOk_of d f g B.hN) G.hmi G.hmi64 G.m384 ⟨le_trans (neg_le_neg m384) f0, le_trans f1 m384⟩
      ⟨le_trans (neg_le_neg m384) g0, le_trans g1 m384⟩ ⟨B.run.a0, B.run.a1⟩ ⟨B.run.b0, B.run.b1⟩
      (by simp only [w4]; rw [e0]; omega) (by simp only [w4]; rw [e1]; omega) hu
  simp only [w4] at n0 n1 hka hkb
  obtain ⟨ef, eg⟩ := fg_next hf B.hN n0 n1
  have R := upd_run hm2 hm0 B.run B.hN n0 n1 ⟨ka, ka0, ka1, hka⟩ ⟨kb, kb0, kb1, hkb⟩
  rw [ef, eg] at R
  refine ⟨wOf u 2, wOf u 3, xu.congr (fun j _ => vt _) fun k hk => ?_, R, fun j hj k hk => by rw [vt]; exact cw j hj k hk,
    o, rdt, wrt, rb, r9, r10, r11, r12, kp, fun r hr => by rw [vt, hu.kept r hr, v1]⟩
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact ef
    · exact eg
    · rfl
    · rfl

theorem toInt_u {d f g : Int} {N : Nat} (hN : N ≤ 51) :
    (BitVec.ofInt 64 (msteps N (MSt.init d f g)).u).toInt = (msteps N (MSt.init d f g)).u ∧
    (BitVec.ofInt 64 (msteps N (MSt.init d f g)).v).toInt = (msteps N (MSt.init d f g)).v ∧
    (BitVec.ofInt 64 (msteps N (MSt.init d f g)).q).toInt = (msteps N (MSt.init d f g)).q ∧
    (BitVec.ofInt 64 (msteps N (MSt.init d f g)).r).toInt = (msteps N (MSt.init d f g)).r := by
  obtain ⟨b1, b2⟩ := msteps_bnd d f g N
  set M := msteps N (MSt.init d f g)
  have hp : (2 : Int) ^ N ≤ 2 ^ 51 := pow_le_pow_right₀ (by decide) hN
  have au := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg M.v)) b1)
  have av := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg M.u)) b1)
  have aq := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg M.r)) b2)
  have ar := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg M.q)) b2)
  exact ⟨toInt_ofInt64 (by omega) (by omega), toInt_ofInt64 (by omega) (by omega),
    toInt_ofInt64 (by omega) (by omega), toInt_ofInt64 (by omega) (by omega)⟩

/-- `f` modulo `2^128` from the first three limbs of its lane in `CW`. -/
theorem l3_of {t : State} {base : Addr} {D : Nat} {w : Nat → Int} (hX : XRep t w)
    (hcw : ∀ j < 3, ∀ k < 2, cwL t.mem base D (8 * k) j = qword256 (t.vy (X j)) k) {k : Nat} (hk : k < 2) :
    w k % 2 ^ 128 = L3 t.mem base D (8 * k) % 2 ^ 128 := by
  have := l3_mod (fun j => ((qword256 (t.vy (X j)) k).toNat : Int))
  rw [← hX.val k (by omega), this, L3, hcw 0 (by decide) k hk, hcw 1 (by decide) k hk, hcw 2 (by decide) k hk]

/-- A full batch: `51` steps, the next batch's low words and matrix, the count. -/
theorem batchFull_ok {base : Addr} {size D m mi : Nat} {x c : Int} {j n N : Nat} {d f g a b : Int} {s : State}
    (G : IGlob base size D m mi x) (B : BInv base size D m mi x c j n N d f g a b s)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k < 2 ^ 64) (hc : word s.mem base (oCnt D) = BitVec.ofNat 64 k)
    (hn : n + N + 51 ≤ 885) :
    WP isa (.block (batchFull D)) s fun t => ∃ a' b' : Int,
      BInv base size D m mi x c (j + 1) (n + N) 51 (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g) a' b' t ∧
      word t.mem base (oCnt D) = BitVec.ofNat 64 (k - 1) ∧ isa.eval .ne t = some (decide (k - 1 ≠ 0)) ∧
      (∀ r, r ∉ chunkRegsR → t.gpr r = s.gpr r) ∧ Outside base (oCW D) 152 s.mem t.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have lay := G.lay
  have nw := B.scr.nowrap
  simp only [oCnt] at lay
  set M := pend N d f g with hM
  have hm2 : (m : Int) % 2 = 1 := by have := G.m2; omega
  have hf := B.run.f_odd hm2
  have hMf : M.f % 2 = 1 := msteps_f_odd (t := MSt.init d f g) hf N
  have hF : (-M.f) % 2 = 1 := by omega
  obtain ⟨d0, d1⟩ := B.run.d_le
  have hMd : |M.d| ≤ |d| + 2 * (N : Int) := msteps_d (MSt.init d f g) N
  have hdd : |d| ≤ 1 + 2 * (n : Int) := abs_le.mpr ⟨by omega, by omega⟩
  have hd30 : |M.d| ≤ 2 ^ 30 := by have := B.hn; omega
  set M2 := msteps 51 (MSt.init M.d (-M.f) (-M.g)) with hM2
  rw [batchFull]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (iter_num G B stepsFull_g (N' := 51) fun u hu hb => stepsFull_ok u hd30 hF
      (by rw [hb, B.rbx]) (by rw [hu .r14 (by decide)]; exact B.r14) (by rw [hu .r15 (by decide)]; exact B.r15))
    fun t ⟨a', b', xt, R, cw, o1, rd1, wr1, rb, r9, r10, r11, r12, kp, kv⟩ => ?_
  have hs₁ : Scr t base size := ⟨by rw [kp .rdi (by decide)]; exact B.scr.rdi, wr1 ▸ B.scr.wr, nw⟩
  have hcw : ∀ j < 3, ∀ k < 2, cwL t.mem base D (8 * k) j = qword256 (t.vy (X j)) k :=
    fun j hj k hk => cw j hj k (by omega)
  have c00 := hcw 0 (by decide) 0 (by decide)
  have c10 := hcw 1 (by decide) 0 (by decide)
  have c01 := hcw 0 (by decide) 1 (by decide)
  have c11 := hcw 1 (by decide) 1 (by decide)
  simp only [Nat.mul_zero, Nat.mul_one] at c00 c10 c01 c11
  rw [WP.block_append_iff]
  refine WP.mono (vk_keep _ (lowWords_vk D) (lowWords_ok hs₁ D (by simp only [oST]; omega)
      (by rw [c00]; exact xt.lt 0 (by decide) 0 (by decide)) (by rw [c10]; exact xt.lt 1 (by decide) 0 (by decide))
      (by rw [c01]; exact xt.lt 0 (by decide) 1 (by decide)) (by rw [c11]; exact xt.lt 1 (by decide) 1 (by decide))))
    fun t₂ ⟨⟨lw, kg2, o2, rd2, wr2⟩, v2⟩ => ?_
  obtain ⟨q1, q2⟩ := msteps_mat (d := M.d) (g := -M.g) hF 51
  obtain ⟨tu, tv, tq, tr⟩ := toInt_u (d := M.d) (f := -M.f) (g := -M.g) (N := 51) le_rfl
  have l0 := l3_of (D := D) xt hcw (k := 0) (by decide)
  have l1 := l3_of (D := D) xt hcw (k := 1) (by decide)
  simp only [w4, Nat.mul_zero, Nat.mul_one] at l0 l1
  obtain ⟨e14, e15⟩ := lw (-M.f) (-M.g) l0 l1 (by rw [r9, r10, tu, tv, ← hM2, ← q1]; simp)
    (by rw [r11, r12, tq, tr, ← hM2, ← q2]; simp)
  rw [r9, r10, tu, tv, ← hM2, ← q1, Int.mul_ediv_cancel_left _ (by decide)] at e14
  rw [r11, r12, tq, tr, ← hM2, ← q2, Int.mul_ediv_cancel_left _ (by decide)] at e15
  have hs₂ : Scr t₂ base size := ⟨by rw [kg2 .rdi (by decide)]; exact hs₁.rdi, wr2 ▸ hs₁.wr, nw⟩
  rw [WP.block_append_iff]
  refine WP.mono (negs_ok t₂) fun t₃ ⟨n9, n10, n11, n12, k3, v3⟩ => ?_
  have hs₃ := hs₂.of_keeps k3 (by decide)
  have e51 : ∀ z : Int, (2 : Int) ^ (51 - 51) * z = z := fun z => by simp
  rw [WP.block_append_iff]
  refine WP.mono (build_ok t₃ D (matOk_of M.d (-M.f) (-M.g) (N := 51) le_rfl)
      (by rw [n9, kg2 .r9 (by decide), r9, e51, BitVec.ofInt_neg])
      (by rw [n10, kg2 .r10 (by decide), r10, e51, BitVec.ofInt_neg])
      (by rw [n11, kg2 .r11 (by decide), r11, e51, BitVec.ofInt_neg])
      (by rw [n12, kg2 .r12 (by decide), r12, e51, BitVec.ofInt_neg])
      (fun k hk => by rw [v3, v2, kv rMask (by decide)]; exact B.bo.mask k hk)
      (by rw [ea_sc, hs₃.rdi]; exact ld_sc hs₃ (by simp only [oBS]; omega))
      (by
        rw [ea_sc, hs₃.rdi]
        show word t₃.mem base (oBS D) = _
        rw [k3.2.1, o2.word (Or.inr (by simp only [oST, oBS]; omega)) (by simp only [oBS]; omega),
          o1.word (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega)]
        exact B.bs))
    fun t₄ ⟨bo4, x4, gp4, m4, rd4, wr4⟩ => ?_
  have g4 : t₄.gpr = t₃.gpr := congrArg GV.GP.gpr gp4
  have hs₄ : Scr t₄ base size := ⟨by rw [g4]; exact hs₃.rdi, wr4 ▸ hs₃.wr, nw⟩
  have hc4 : word t₄.mem base (oCnt D) = BitVec.ofNat 64 k := by
    rw [m4, k3.2.1, o2.word (Or.inr (by simp only [oST, oCnt]; omega)) (by simp only [oCnt]; omega),
      o1.word (Or.inr (by simp only [oCW, oCnt]; omega)) (by simp only [oCnt]; omega)]
    exact hc
  refine WP.mono (cntDec_ok hs₄ (D := D) (by simp only [oCnt]; omega) hk1 hk hc4)
    fun t₅ ⟨m5, ev5, g5, v5, rd5, wr5⟩ => ?_
  have hs₅ : Scr t₅ base size := ⟨by rw [g5 .rdi (by decide)]; exact hs₄.rdi, wr5 ▸ hs₄.wr, nw⟩
  have gr : ∀ r, r ≠ .rax → t₅.gpr r = t₃.gpr r := fun r hr => by rw [g5 r hr, g4]
  have O5 : Outside base (oCnt D) 8 t₄.mem t₅.mem := by
    rw [m5]; exact writeW_outside _ _ _ (by simp only [oCnt]; omega)
  have vx : ∀ j < 8, t₅.vy (X j) = t.vy (X j) := fun j hj => by rw [v5, x4 j hj, v3, v2]
  have O5' : Outside base (oCnt D) 8 t₂.mem t₅.mem := by rw [← k3.2.1, ← m4]; exact O5
  have s9 : ∀ r, r ∉ chunkRegsR → r ∉ [Reg.r9, .r10, .r11, .r12] := by
    intro r hr h; apply hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have slw : ∀ r, r ∉ chunkRegsR → r ∉ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r14, .r15] := by
    intro r hr h; apply hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨a', b', ⟨hs₅, xt.congr vx fun _ _ => rfl, bo4.congr v5, ?_, ?_, R, le_rfl, by omega, ?_, ?_, ?_⟩,
    by rw [m5, word_writeW_self], ev5, fun r hr => ?_, ?_, by rw [rd5, rd4, k3.2.2.1, rd2, rd1],
    by rw [wr5, wr4, k3.2.2.2, wr2, wr1]⟩
  · exact TblOk.of_outside (TblOk.of_outside (TblOk.of_outside B.tb o1 (by simp only [oMI, oCW]; omega)
      (by simp only [oCW]; omega) B.scr.rdi hs₁.rdi) o2 (by simp only [oMI, oST]; omega) (by simp only [oST]; omega)
      hs₁.rdi hs₂.rdi) O5' (by simp only [oMI, oCnt]; omega) (by simp only [oCnt]; omega) hs₂.rdi hs₅.rdi
  · rw [m5, word_wr_ne _ _ _ (Or.inl (by simp only [oBS, oCnt]; omega)) (by simp only [oCnt]; omega)
      (by simp only [oBS]; omega), m4, k3.2.1, o2.word (Or.inr (by simp only [oST, oBS]; omega))
      (by simp only [oBS]; omega), o1.word (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega)]
    exact B.bs
  · rw [gr _ (by decide), k3.1 .rbx (by decide), kg2 .rbx (by decide), rb]
  · rw [gr _ (by decide), k3.1 .r14 (by decide), e14, Int.emod_emod_of_dvd _ (dvd_refl _)]
  · rw [gr _ (by decide), k3.1 .r15 (by decide), e15, Int.emod_emod_of_dvd _ (dvd_refl _)]
  · rw [gr r (by rintro rfl; exact hr (by decide)), k3.1 r (s9 r hr), kg2 r (slw r hr), kp r hr]
  · exact (o1.mono le_rfl (by omega)).trans ((o2.mono (by simp only [oCW, oST]; omega)
      (by simp only [oCW, oST]; omega)).trans (O5'.mono (by simp only [oCW, oCnt]; omega)
      (by simp only [oCW, oCnt]; omega)))

theorem shl_ofInt (z : Int) : BitVec.ofInt 64 z <<< 33 = BitVec.ofInt 64 (2 ^ 33 * z) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, Nat.shiftLeft_eq]
  omega

theorem shl33_ok (s : State) :
    WP isa (.block shl33) s fun t => t.gpr .r9 = s.gpr .r9 <<< 33 ∧ t.gpr .r10 = s.gpr .r10 <<< 33 ∧
      t.gpr .r11 = s.gpr .r11 <<< 33 ∧ t.gpr .r12 = s.gpr .r12 <<< 33 ∧ X25519.X86_64.Keeps [.r9, .r10, .r11, .r12] s t := by
  irun [shl33, execShift]
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h9, h10, h11, h12⟩ := hr
  simp only [RegUpd.gpr_setReg_of_ne (h := h12), RegUpd.gpr_setReg_of_ne (h := h11),
    RegUpd.gpr_setReg_of_ne (h := h10), RegUpd.gpr_setReg_of_ne (h := h9), State.setFlags]

/-- The state before an update, as `BInv` without the steps' registers. -/
structure PInv (base : Addr) (size D m mi : Nat) (x c : Int) (j n N : Nat) (d f g a b : Int) (s : State) : Prop where
  scr : Scr s base size
  xr : XRep s (w4 f g a b)
  bo : BuildOk s (2 ^ (51 - N) * (pend N d f g).u) (2 ^ (51 - N) * (pend N d f g).v)
    (2 ^ (51 - N) * (pend N d f g).q) (2 ^ (51 - N) * (pend N d f g).r)
  tb : TblOk s D m mi
  bs : word s.mem base (oBS D) = 2 ^ 51
  run : RunOk m x c j n d f g a b
  hN : N ≤ 51
  hn : n + N ≤ 885

/-- The last batch: `18` steps, their matrix times `2^33` in lanes. -/
theorem batchLast_ok {base : Addr} {size D m mi : Nat} {x c : Int} {j n N : Nat} {d f g a b : Int} {s : State}
    (G : IGlob base size D m mi x) (B : BInv base size D m mi x c j n N d f g a b s) (hn : n + N + 18 ≤ 885) :
    WP isa (.block (batchLast D)) s fun t => ∃ a' b' : Int,
      PInv base size D m mi x c (j + 1) (n + N) 18 (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g) a' b' t ∧
      (∀ r, r ∉ chunkRegsR → t.gpr r = s.gpr r) ∧ Outside base (oCW D) 96 s.mem t.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have lay := G.lay
  have nw := B.scr.nowrap
  simp only [oCnt] at lay
  set M := pend N d f g with hM
  have hm2 : (m : Int) % 2 = 1 := by have := G.m2; omega
  have hf := B.run.f_odd hm2
  have hMf : M.f % 2 = 1 := msteps_f_odd (t := MSt.init d f g) hf N
  have hF : (-M.f) % 2 = 1 := by omega
  obtain ⟨d0, d1⟩ := B.run.d_le
  have hMd : |M.d| ≤ |d| + 2 * (N : Int) := msteps_d (MSt.init d f g) N
  have hdd : |d| ≤ 1 + 2 * (n : Int) := abs_le.mpr ⟨by omega, by omega⟩
  have hd30 : |M.d| ≤ 2 ^ 30 := by have := B.hn; omega
  rw [batchLast]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (iter_num G B stepsLast_g (N' := 18) fun u hu hb => stepsLast_ok u hd30 hF
      (by rw [hb, B.rbx]) (by rw [hu .r14 (by decide)]; exact B.r14) (by rw [hu .r15 (by decide)]; exact B.r15))
    fun t ⟨a', b', xt, R, _, o1, rd1, wr1, _, r9, r10, r11, r12, kp, kv⟩ => ?_
  have hs₁ : Scr t base size := ⟨by rw [kp .rdi (by decide)]; exact B.scr.rdi, wr1 ▸ B.scr.wr, nw⟩
  rw [WP.block_append_iff]
  refine WP.mono (vk_keep _ shl33_vk (shl33_ok t)) fun t₂ ⟨⟨s9, s10, s11, s12, k2⟩, v2⟩ => ?_
  have hs₂ := hs₁.of_keeps k2 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (negs_ok t₂) fun t₃ ⟨n9, n10, n11, n12, k3, v3⟩ => ?_
  have hs₃ := hs₂.of_keeps k3 (by decide)
  have e33 : ∀ z : Int, (2 : Int) ^ (51 - 18) * z = 2 ^ 33 * z := fun z => by norm_num
  refine WP.mono (build_ok t₃ D (matOk_of M.d (-M.f) (-M.g) (N := 18) (by decide))
      (by rw [n9, s9, r9, e33, shl_ofInt, BitVec.ofInt_neg])
      (by rw [n10, s10, r10, e33, shl_ofInt, BitVec.ofInt_neg])
      (by rw [n11, s11, r11, e33, shl_ofInt, BitVec.ofInt_neg])
      (by rw [n12, s12, r12, e33, shl_ofInt, BitVec.ofInt_neg])
      (fun k hk => by rw [v3, v2, kv rMask (by decide)]; exact B.bo.mask k hk)
      (by rw [ea_sc, hs₃.rdi]; exact ld_sc hs₃ (by simp only [oBS]; omega))
      (by
        rw [ea_sc, hs₃.rdi]
        show word t₃.mem base (oBS D) = _
        rw [k3.2.1, k2.2.1, o1.word (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega)]
        exact B.bs))
    fun t₄ ⟨bo4, x4, gp4, m4, rd4, wr4⟩ => ?_
  have g4 : t₄.gpr = t₃.gpr := congrArg GV.GP.gpr gp4
  have hs₄ : Scr t₄ base size := ⟨by rw [g4]; exact hs₃.rdi, wr4 ▸ hs₃.wr, nw⟩
  have mt : t₄.mem = t.mem := by rw [m4, k3.2.1, k2.2.1]
  have s9 : ∀ r, r ∉ chunkRegsR → r ∉ [Reg.r9, .r10, .r11, .r12] := by
    intro r hr h; apply hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  refine ⟨a', b', ⟨hs₄, xt.congr (fun j hj => by rw [x4 j hj, v3, v2]) fun _ _ => rfl, bo4, ?_, ?_, R, by decide,
    by omega⟩, fun r hr => by rw [g4, k3.1 r (s9 r hr), k2.1 r (s9 r hr), kp r hr], by rw [mt]; exact o1,
    by rw [rd4, k3.2.2.1, k2.2.2.1, rd1], by rw [wr4, k3.2.2.2, k2.2.2.2, wr1]⟩
  · exact TblOk.of_outside B.tb (by rw [mt]; exact o1) (by simp only [oMI, oCW]; omega) (by simp only [oCW]; omega)
      B.scr.rdi hs₄.rdi
  · rw [mt, o1.word (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega)]
    exact B.bs

/-- The top of the batch with `k` full batches left, from `s₀`. -/
def LInv (base : Addr) (size D m mi : Nat) (x c : Int) (s₀ : State) (k : Nat) (t : State) : Prop :=
  ∃ (j n N : Nat) (d f g a b : Int), BInv base size D m mi x c j n N d f g a b t ∧ j + k = 17 ∧
    n + N + 51 * k = 867 ∧ word t.mem base (oCnt D) = BitVec.ofNat 64 k ∧
    (∀ r, r ∉ chunkRegsR → t.gpr r = s₀.gpr r) ∧ Outside base (oCW D) 152 s₀.mem t.mem ∧
    t.rd = s₀.rd ∧ t.wr = s₀.wr

/-- The full batches, counted down in memory. -/
theorem loop_ok {base : Addr} {size D m mi : Nat} {x c : Int} {s₀ s : State} (G : IGlob base size D m mi x)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 17) (h : LInv base size D m mi x c s₀ k s) :
    WP isa (.loop (.block (batchFull D)) .ne) s (LInv base size D m mi x c s₀ 0) := by
  refine WP.loop (M := isa) (fun k t => 1 ≤ k ∧ k ≤ 17 ∧ LInv base size D m mi x c s₀ k t) ?_ k s ⟨hk1, hk, h⟩
  intro k t ⟨h1, h17, j, n, N, d, f, g, a, b, B, hj, hn, hc, kg, ko, krd, kwr⟩
  refine WP.mono (batchFull_ok G B h1 (by omega) hc (by omega))
    fun t' ⟨a', b', B', hc', ev, kg', ko', rd', wr'⟩ => ?_
  have L : ∀ k', k' = k - 1 → LInv base size D m mi x c s₀ k' t' := fun k' hk' => by
    subst hk'
    exact ⟨j + 1, n + N, 51, _, _, _, a', b', B', by omega, by omega, hc', fun r hr => by rw [kg' r hr, kg r hr],
      ko.trans ko', by rw [rd', krd], by rw [wr', kwr]⟩
  by_cases hz : k - 1 = 0
  · exact Or.inl ⟨by rw [ev]; simp [hz], L 0 hz.symm⟩
  · exact Or.inr ⟨by rw [ev]; simp [hz], k - 1, by omega, by omega, by omega, L _ rfl⟩

end VG.Proof.Weierstrass.X86_64.IV
