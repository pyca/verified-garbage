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

A batch's update S and divsteps (`iter`), the next batch's low words and matrix.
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
theorem cwStores_ok (S : Shape) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (D : Nat)
    (hD : oCW S D + 96 ≤ size) :
    WP isa (.block (cwStores S D)) s fun t => t = { s with mem := t.mem } ∧
      (∀ j < 3, ∀ k < 4, word t.mem base (oCW S D + 32 * j + 8 * k) = qword256 (s.vy (X j)) k) ∧
      Outside base (oCW S D) 96 s.mem t.mem := by
  have nw := hs.nowrap
  rw [show cwStores S D = [.evStore (sc (oCW S D + 32 * 0)) (X 0)] ++ ([.evStore (sc (oCW S D + 32 * 1)) (X 1)] ++
      [.evStore (sc (oCW S D + 32 * 2)) (X 2)]) from rfl, WP.block_append_iff]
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

theorem limb_v (S : Shape) (D j : Nat) (o on : VReg) : (limb S D j o on).all vOk = true := by
  unfold limb; split <;> split <;> (try split) <;> rfl

theorem upd_v (S : Shape) (D : Nat) : (update S D ++ cwStores S D).all vOk = true := by
  simp only [update, List.all_append, List.all_flatMap, limb_v]
  rw [show (List.range S.L).all (fun _ => true) = true from List.all_eq_true.mpr fun _ _ => rfl]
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

theorem inW32 {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat} (hd : d + 32 ≤ size) :
    InRegions s.wr (s.ea (sc d)) 32 := by
  rw [ea_sc, hs.rdi]; exact ⟨_, hs.wr, hs.contains hd (by decide)⟩

theorem in32 {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat} (hd : d + 32 ≤ size) :
    InRegions (s.rd ++ s.wr) (s.ea (sc d)) 32 := by
  rw [ea_sc, hs.rdi]; exact ⟨_, List.mem_append_right _ hs.wr, hs.contains hd (by decide)⟩

open VG.X86_64.GV (GOnly withG gp vy_withG gp_withG) in
/-- A batch's update, `CW`'s stores and divsteps: `steps` from the state with `rbx` negated. -/
theorem iter_ok (S : Shape) (hL : LOk S) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (D : Nat)
    (hD : oCnt S D + 8 ≤ size)
    {steps : List Instr} (hst : steps.all gOk = true) {N : Nat} {T0 : Divstep.MSt}
    (hS : ∀ u : State, (∀ r, r ≠ .rbx → u.gpr r = s.gpr r) → u.gpr .rbx = ~~~s.gpr .rbx →
      WP isa (.block steps) u (StepsOut N T0 u)) :
    WP isa (.block (iter S D steps)) s fun t => ∃ s₁ u : State,
      (∀ r, s₁.vy r = s.vy r) ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr ∧ s₁.gpr .rdi = s.gpr .rdi ∧
      UOut S s₁ D u ∧ (∀ r, t.vy r = u.vy r) ∧
      (∀ j < 3, ∀ k < 4, word t.mem base (oCW S D + 32 * j + 8 * k) = qword256 (u.vy (X j)) k) ∧
      Outside base (oCW S D) 96 s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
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
  refine weave_ok (fun x hx => vOnly (List.all_eq_true.mp (upd_v S D) x hx))
    (fun y hy => gOnly (List.all_eq_true.mp hst y hy)) ?_
  rw [WP.block_append_iff]
  refine WP.mono (update_ok S hL s₁ D (fun i hi => in32 hs₁ (by simp only [oMT, oCnt] at hD ⊢; omega))
    (in32 hs₁ (by simp only [oMI, oCnt] at hD ⊢; omega)) (in32 hs₁ (by simp only [oU6, oST, oCnt] at hD ⊢; omega)))
    fun u hu => ?_
  have hsu : Scr u base size := ⟨by rw [show u.gpr = s₁.gpr from congrArg GV.GP.gpr hu.gp]; exact hs₁.rdi,
    hu.wr ▸ hs₁.wr, nw⟩
  refine WP.mono (cwStores_ok S hsu D (by simp only [oCW, oCnt] at hD ⊢; omega)) fun u₂ ⟨e2, w2, o2⟩ => ?_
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

/-- The matrix a batch's update S applies: `N` steps from `d`, `f`, `g`. -/
abbrev pend (N : Nat) (d f g : Int) : MSt := msteps N (MSt.init d f g)

/-- What holds of the inversion throughout, for the modulus `m` and `m' = -m⁻¹ mod 2^52`. -/
structure IGlob (S : Shape) (base : Addr) (size D m mi : Nat) (x : Int) : Prop where
  sh : LOk S
  last : 16 ≤ S.lastN ∧ S.lastN ≤ 30
  tot : 51 * S.full + S.lastN ≤ 2 ^ 20
  sg : (stepsLast S).all gOk = true
  lay : oCnt S D + 8 ≤ size
  wrap : base.toNat + size ≤ 2 ^ 64
  m2 : m % 2 = 1
  m1 : 1 < m
  mL : (m : Int) ≤ 2 ^ 48 * (2 ^ 52) ^ (S.L - 1)
  hmi : (m * mi + 1) % 2 ^ 52 = 0
  hmi64 : mi < 2 ^ 64
  x0 : 0 ≤ x
  xm : x < m

/-- The state at the top of a batch: `f`, `g`, `a`, `b` in `X`, the matrix of
`N` steps from `d`, `f`, `g` times `2^(51 - N)` in lanes, the steps' `d` in
`rbx` and their `f`, `g` (negated) modulo `2^64` in `r14`, `r15`. -/
structure BInv (S : Shape) (base : Addr) (size D m mi : Nat) (x c : Int) (j n N : Nat) (d f g a b : Int) (s : State) : Prop where
  scr : Scr s base size
  xr : XRep S s (w4 f g a b)
  bo : BuildOk S s D (2 ^ (51 - N) * (pend N d f g).u) (2 ^ (51 - N) * (pend N d f g).v)
    (2 ^ (51 - N) * (pend N d f g).q) (2 ^ (51 - N) * (pend N d f g).r)
  tb : TblOk S s D m mi
  bs : word s.mem base (oBS S D) = 2 ^ 51
  run : RunOk m x c j n d f g a b
  hN : N ≤ 51
  hn : n + N ≤ 51 * S.full + S.lastN
  rbx : s.gpr .rbx = BitVec.ofInt 64 (pend N d f g).d
  r14 : ((s.gpr .r14).toNat : Int) % 2 ^ 64 = -(pend N d f g).f % 2 ^ 64
  r15 : ((s.gpr .r15).toNat : Int) % 2 ^ 64 = -(pend N d f g).g % 2 ^ 64

theorem XRep.congr {S : Shape} {s t : State} {w w' : Nat → Int} (h : XRep S s w)
    (hv : ∀ j < S.L, t.vy (X j) = s.vy (X j)) (hw : ∀ k < 4, w k = w' k) : XRep S t w' :=
  ⟨fun j hj k hk => by rw [hv j hj]; exact h.lt j hj k hk, fun k hk => by
    rw [← hw k hk, ← h.val k hk, V_congr (f := fun j => ((qword256 (t.vy (X j)) k).toNat : Int))
      (g := fun j => ((qword256 (s.vy (X j)) k).toNat : Int)) fun j hj => by simp only [hv j hj]]⟩

theorem BuildOk.congr {S : Shape} {s t : State} {D : Nat} {u v q r : Int} (h : BuildOk S s D u v q r)
    (hv : ∀ x, t.vy x = s.vy x) (hm : t.mem = s.mem) (hr : t.gpr .rdi = s.gpr .rdi) : BuildOk S t D u v q r :=
  ⟨fun k hk => by rw [hv]; exact h.d k hk, fun k hk => by rw [hv]; exact h.a k hk,
    fun k hk => by rw [hv, hv]; exact h.md k hk, fun k hk => by rw [hv, hv]; exact h.ma k hk,
    fun k hk => by rw [hv]; exact h.unb k hk, fun k hk => by rw [ea_sc, hr, hm, ← ea_sc]; exact h.unb6 k hk,
    fun k hk => by rw [hv]; exact h.mask k hk⟩

theorem outside_w256 {base : Addr} {o n : Nat} {m m' : Mem} (h : Outside base o n m m') {d : Nat}
    (hd : d + 32 ≤ o ∨ o + n ≤ d) (hd' : d + 32 < 2 ^ 64) : m'.readW (off base d) 256 = m.readW (off base d) 256 :=
  (Mem.readW_congr fun i hi => (h _ (by
    rw [ofs_off base (by omega_using [hd', hi])]; omega_using [hd, hi])).symm).symm

theorem TblOk.of_outside {S : Shape} {s t : State} {base : Addr} {D m mi o n : Nat} (h : TblOk S s D m mi)
    (hO : Outside base o n s.mem t.mem) (ho : oMI S D + 32 ≤ o) (hw : o < 2 ^ 64)
    (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) : TblOk S t D m mi := by
  refine ⟨fun j hj k hk => ?_, fun k hk => ?_⟩
  · rw [ea_sc, ht, outside_w256 hO (Or.inl (by simp only [oMT, oMI] at ho ⊢; omega)) (by simp only [oMT, oMI] at ho ⊢; omega),
      ← hs, ← ea_sc]
    exact h.mt j hj k hk
  · rw [ea_sc, ht, outside_w256 hO (Or.inl ho) (by omega), ← hs, ← ea_sc]
    exact h.mi k hk

theorem TblOk.congr {S : Shape} {s t : State} {D m mi : Nat} (h : TblOk S s D m mi) (hm : t.mem = s.mem)
    (hr : t.gpr .rdi = s.gpr .rdi) : TblOk S t D m mi :=
  ⟨fun j hj k hk => by rw [ea_sc, hr, hm, ← ea_sc]; exact h.mt j hj k hk,
    fun k hk => by rw [ea_sc, hr, hm, ← ea_sc]; exact h.mi k hk⟩

theorem BuildOk.of_outside {S : Shape} {s t : State} {base : Addr} {D o n : Nat} {u v q r : Int}
    (h : BuildOk S s D u v q r) (hv : ∀ x, x ≠ .lo .xmm0 → t.vy x = s.vy x) (hO : Outside base o n s.mem t.mem)
    (ho : oU6 S D + 32 ≤ o ∨ o + n ≤ oU6 S D) (hw : oU6 S D + 32 < 2 ^ 64)
    (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) : BuildOk S t D u v q r :=
  ⟨fun k hk => by rw [hv _ (by decide)]; exact h.d k hk, fun k hk => by rw [hv _ (by decide)]; exact h.a k hk,
    fun k hk => by rw [hv _ (by decide), hv _ (by decide)]; exact h.md k hk,
    fun k hk => by rw [hv _ (by decide), hv _ (by decide)]; exact h.ma k hk,
    fun k hk => by rw [hv _ (by decide)]; exact h.unb k hk,
    fun k hk => by rw [ea_sc, ht, outside_w256 hO ho hw, ← hs, ← ea_sc]; exact h.unb6 k hk,
    fun k hk => by rw [hv _ (by decide)]; exact h.mask k hk⟩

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

theorem lowWords_vk (S : Shape) (D : Nat) : (lowWords S D).all vkI = true := rfl

theorem shlLast_vk (S : Shape) : (shlLast S).all vkI = true := rfl

theorem V_three (z : Nat → Int) : ∀ n, ∃ c, V (n + 3) z = z 0 + 2 ^ 52 * z 1 + 2 ^ 104 * z 2 + 2 ^ 128 * c
  | 0 => ⟨0, by simp only [V]; ring⟩
  | n + 1 => by
    obtain ⟨c, hc⟩ := V_three z n
    exact ⟨c + 2 ^ 28 * (2 ^ 52) ^ n * z (n + 3), by rw [V_succ, hc]; ring⟩

/-- `f` modulo `2^128` from its first three limbs. -/
theorem l3_mod {L : Nat} (hL : 3 ≤ L) (z : Nat → Int) :
    (V L z - 2 ^ 51 * (2 ^ 52) ^ (L - 1)) % 2 ^ 128 = (z 0 + 2 ^ 52 * z 1 + 2 ^ 104 * z 2) % 2 ^ 128 := by
  obtain ⟨n, rfl⟩ : ∃ k, L = k + 3 := ⟨L - 3, by omega⟩
  obtain ⟨c, hc⟩ := V_three z n
  rw [hc, show n + 3 - 1 = n + 2 by omega,
    show z 0 + 2 ^ 52 * z 1 + 2 ^ 104 * z 2 + 2 ^ 128 * c - 2 ^ 51 * (2 ^ 52) ^ (n + 2) =
      (z 0 + 2 ^ 52 * z 1 + 2 ^ 104 * z 2) + 2 ^ 128 * (c - 2 ^ 27 * (2 ^ 52) ^ n) by ring,
    Int.add_mul_emod_self_left]

/-- `vr n` is never `xmm0`, which holds the count. -/
theorem vr_ne0 (n : Nat) : vr n ≠ .lo .xmm0 := by
  unfold vr; split <;> simp

/-- `movq xmm0, r`'s count, read back. -/
theorem qword_setXmm0 (s : State) (v : BitVec 64) :
    qword256 ((s.setXmm .xmm0 ((0 : BitVec 64) ++ v)).vy (.lo .xmm0)) 0 = v := by
  simp only [qword256, State.vy, State.ymm, State.setXmm, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show i < 128 by omega]

/-- `movq xmm0, r` leaves the other vector registers. -/
theorem vy_setXmm0 (s : State) (v : BitVec 128) (y : VReg) (hy : y ≠ .lo .xmm0) :
    (s.setXmm .xmm0 v).vy y = s.vy y := by
  cases y with
  | lo r =>
    have : r ≠ .xmm0 := fun h => hy (by rw [h])
    simp only [State.vy, State.ymm, State.setXmm, this, ↓reduceIte]
  | hi r => rfl

theorem cntDec_ok (s : State) {k : Nat} (hk : 1 ≤ k) (hk' : k < 2 ^ 64)
    (hv : qword256 (s.vy (.lo .xmm0)) 0 = BitVec.ofNat 64 k) :
    WP isa (.block cntDec) s fun t => t.mem = s.mem ∧ qword256 (t.vy (.lo .xmm0)) 0 = BitVec.ofNat 64 (k - 1) ∧
      isa.eval .ne t = some (decide (k - 1 ≠ 0)) ∧ (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧
      (∀ x, x ≠ .lo .xmm0 → t.vy x = s.vy x) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have e : BitVec.ofNat 64 k - 1 = BitVec.ofNat 64 (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have hx : (s.xmm .xmm0).extractLsb' 0 64 = BitVec.ofNat 64 k := by
    rw [← hv]; simp only [qword256, State.vy, State.ymm]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]; omega
  irun [cntDec, XOp.exec, hx, e]
  refine ⟨rfl, by rw [qword_setXmm0], ?_, fun r hr => ?_, fun y hy => by rw [vy_setXmm0 _ _ y hy]; rfl, rfl, rfl⟩
  · show (some (BitVec.ofNat 64 (k - 1) == 0)).map (!·) = _
    simp only [Option.map_some, Option.some.injEq]
    by_cases h : k - 1 = 0
    · simp [h]
    · have : BitVec.ofNat 64 (k - 1) ≠ 0 := fun e => by
        have h2 := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at h2
        omega
      rw [show (BitVec.ofNat 64 (k - 1) == 0) = false from beq_eq_false_iff_ne.mpr this]
      simp [h]
  · show ((arithFlags _ _ _ _).setReg Reg.rax _).gpr r = s.gpr r
    simp only [RegUpd.gpr_setReg_of_ne (h := hr), arithFlags, State.setFlags]

/-- A batch's update S and steps on the numbers: the update S gives `-M (f, g)` of
the pending matrix `M` and a run one update S on, its limbs in `CW`. -/
theorem iter_num {S : Shape} {base : Addr} {size D m mi : Nat} {x c : Int} {j n N : Nat} {d f g a b : Int} {s : State}
    (G : IGlob S base size D m mi x) (B : BInv S base size D m mi x c j n N d f g a b s)
    {steps : List Instr} (hst : steps.all gOk = true) {N' : Nat}
    (hS : ∀ u : State, (∀ r, r ≠ .rbx → u.gpr r = s.gpr r) → u.gpr .rbx = ~~~s.gpr .rbx →
      WP isa (.block steps) u
        (StepsOut N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g)) u)) :
    WP isa (.block (iter S D steps)) s fun t => ∃ a' b' : Int,
      XRep S t (w4 (-(pend N d f g).f) (-(pend N d f g).g) a' b') ∧
      RunOk m x c (j + 1) (n + N) (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g) a' b' ∧
      (∀ j < 3, ∀ k < 4, word t.mem base (oCW S D + 32 * j + 8 * k) = qword256 (t.vy (X j)) k) ∧
      Outside base (oCW S D) 96 s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .rbx = BitVec.ofInt 64 (msteps N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g))).d ∧
      t.gpr .r9 = BitVec.ofInt 64 (msteps N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g))).u ∧
      t.gpr .r10 = BitVec.ofInt 64 (msteps N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g))).v ∧
      t.gpr .r11 = BitVec.ofInt 64 (msteps N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g))).q ∧
      t.gpr .r12 = BitVec.ofInt 64 (msteps N' (MSt.init (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g))).r ∧
      (∀ r, r ∉ chunkRegsR → t.gpr r = s.gpr r) ∧ (∀ r ∈ keptRegs, t.vy r = s.vy r) := by
  refine WP.mono (iter_ok S G.sh B.scr D G.lay hst hS)
    fun t ⟨s₁, u, v1, m1, rd1, wr1, di1, hu, vt, cw, o, rdt, wrt, rb, r9, r10, r11, r12, kp⟩ => ?_
  have hm2 : (m : Int) % 2 = 1 := by have := G.m2; omega
  have hm0 : (0 : Int) < m := by have := G.m1; omega
  have hf := B.run.f_odd hm2
  obtain ⟨⟨f0, f1⟩, ⟨g0, g1⟩⟩ := B.run.fg_le hm2 hm0 G.x0 (by have := G.xm; omega)
  obtain ⟨e0, e1⟩ := rows_dvd (d := d) (g := g) hf B.hN
  obtain ⟨xu, n0, n1, ⟨ka, ka0, ka1, hka⟩, ⟨kb, kb0, kb1, hkb⟩⟩ :=
    update_num (w := w4 f g a b) (m := m) (mi := mi) (D := D) (F := m) G.sh
      (B.xr.congr (fun j _ => v1 _) fun _ _ => rfl) (B.bo.congr v1 m1 di1)
      (B.tb.congr m1 di1) (matOk_of d f g B.hN) G.hmi G.hmi64 G.mL le_rfl ⟨f0, f1⟩
      ⟨g0, g1⟩ ⟨B.run.a0, B.run.a1⟩ ⟨B.run.b0, B.run.b1⟩
      (by simp only [w4]; rw [e0]; omega) (by simp only [w4]; rw [e1]; omega) hu
  simp only [w4] at n0 n1 hka hkb
  obtain ⟨ef, eg⟩ := fg_next hf B.hN n0 n1
  have R := upd_run hm2 hm0 B.run B.hN n0 n1 ⟨ka, ka0, ka1, hka⟩ ⟨kb, kb0, kb1, hkb⟩
  rw [ef, eg] at R
  refine ⟨wOf S u 2, wOf S u 3, xu.congr (fun j _ => vt _) fun k hk => ?_, R, fun j hj k hk => by rw [vt]; exact cw j hj k hk,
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
theorem l3_of {S : Shape} (hL : 3 ≤ S.L) {t : State} {base : Addr} {D : Nat} {w : Nat → Int} (hX : XRep S t w)
    (hcw : ∀ j < 3, ∀ k < 2, cwL S t.mem base D (8 * k) j = qword256 (t.vy (X j)) k) {k : Nat} (hk : k < 2) :
    w k % 2 ^ 128 = L3 S t.mem base D (8 * k) % 2 ^ 128 := by
  have := l3_mod hL (fun j => ((qword256 (t.vy (X j)) k).toNat : Int))
  rw [← hX.val k (by omega), this, L3, hcw 0 (by decide) k hk, hcw 1 (by decide) k hk, hcw 2 (by decide) k hk]

/-- A full batch: `51` steps, the next batch's low words and matrix, the count. -/
theorem batchFull_ok {S : Shape} {base : Addr} {size D m mi : Nat} {x c : Int} {j n N : Nat} {d f g a b : Int} {s : State}
    (G : IGlob S base size D m mi x) (B : BInv S base size D m mi x c j n N d f g a b s)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k < 2 ^ 64) (hc : qword256 (s.vy (.lo .xmm0)) 0 = BitVec.ofNat 64 k)
    (hn : n + N + 51 ≤ 51 * S.full + S.lastN) :
    WP isa (.block (batchFull S D)) s fun t => ∃ a' b' : Int,
      BInv S base size D m mi x c (j + 1) (n + N) 51 (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g) a' b' t ∧
      qword256 (t.vy (.lo .xmm0)) 0 = BitVec.ofNat 64 (k - 1) ∧ isa.eval .ne t = some (decide (k - 1 ≠ 0)) ∧
      (∀ r, r ∉ chunkRegsR → t.gpr r = s.gpr r) ∧ Outside base (oCW S D) 152 s.mem t.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have lay := G.lay
  have hL3 : 3 ≤ S.L ∧ S.L ≤ 11 := G.sh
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
  have hd30 : |M.d| ≤ 2 ^ 30 := by have := B.hn; have := G.tot; omega
  set M2 := msteps 51 (MSt.init M.d (-M.f) (-M.g)) with hM2
  rw [batchFull]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (iter_num G B stepsFull_g (N' := 51) fun u hu hb => stepsFull_ok u hd30 hF
      (by rw [hb, B.rbx]) (by rw [hu .r14 (by decide)]; exact B.r14) (by rw [hu .r15 (by decide)]; exact B.r15))
    fun t ⟨a', b', xt, R, cw, o1, rd1, wr1, rb, r9, r10, r11, r12, kp, kv⟩ => ?_
  have hs₁ : Scr t base size := ⟨by rw [kp .rdi (by decide)]; exact B.scr.rdi, wr1 ▸ B.scr.wr, nw⟩
  have hcw : ∀ j < 3, ∀ k < 2, cwL S t.mem base D (8 * k) j = qword256 (t.vy (X j)) k :=
    fun j hj k hk => cw j hj k (by omega)
  have c00 := hcw 0 (by decide) 0 (by decide)
  have c10 := hcw 1 (by decide) 0 (by decide)
  have c01 := hcw 0 (by decide) 1 (by decide)
  have c11 := hcw 1 (by decide) 1 (by decide)
  simp only [Nat.mul_zero, Nat.mul_one] at c00 c10 c01 c11
  rw [WP.block_append_iff]
  refine WP.mono (vk_keep _ (lowWords_vk S D) (lowWords_ok S hs₁ D (by simp only [oST]; omega)
      (by rw [c00]; exact xt.lt 0 (by omega) 0 (by decide)) (by rw [c10]; exact xt.lt 1 (by omega) 0 (by decide))
      (by rw [c01]; exact xt.lt 0 (by omega) 1 (by decide)) (by rw [c11]; exact xt.lt 1 (by omega) 1 (by decide))))
    fun t₂ ⟨⟨lw, kg2, o2, rd2, wr2⟩, v2⟩ => ?_
  obtain ⟨q1, q2⟩ := msteps_mat (d := M.d) (g := -M.g) hF 51
  obtain ⟨tu, tv, tq, tr⟩ := toInt_u (d := M.d) (f := -M.f) (g := -M.g) (N := 51) le_rfl
  have l0 := l3_of hL3.1 (D := D) xt hcw (k := 0) (by decide)
  have l1 := l3_of hL3.1 (D := D) xt hcw (k := 1) (by decide)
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
  refine WP.mono (build_ok S t₃ D (matOk_of M.d (-M.f) (-M.g) (N := 51) le_rfl)
      (by rw [n9, kg2 .r9 (by decide), r9, e51, BitVec.ofInt_neg])
      (by rw [n10, kg2 .r10 (by decide), r10, e51, BitVec.ofInt_neg])
      (by rw [n11, kg2 .r11 (by decide), r11, e51, BitVec.ofInt_neg])
      (by rw [n12, kg2 .r12 (by decide), r12, e51, BitVec.ofInt_neg])
      (fun k hk => by rw [v3, v2, kv rMask (by decide)]; exact B.bo.mask k hk)
      (by rw [ea_sc, hs₃.rdi]; exact ld_sc hs₃ (by simp only [oBS]; omega))
      (by
        rw [ea_sc, hs₃.rdi]
        show word t₃.mem base (oBS S D) = _
        rw [k3.2.1, o2.word (Or.inr (by simp only [oST, oBS]; omega)) (by simp only [oBS]; omega),
          o1.word (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega)]
        exact B.bs)
      (inW32 hs₃ (by simp only [oU6, oST]; omega)))
    fun t₄ ⟨bo4, x4, x04, gp4, m4, rd4, wr4⟩ => ?_
  have g4 : t₄.gpr = t₃.gpr := congrArg GV.GP.gpr gp4
  have hs₄ : Scr t₄ base size := ⟨by rw [g4]; exact hs₃.rdi, wr4 ▸ hs₃.wr, nw⟩
  have O4 : Outside base (oU6 S D) 32 t₂.mem t₄.mem := by
    rw [m4, ea_sc, hs₃.rdi, k3.2.1]; exact writeW256_outside' _ _ _ (by simp only [oU6, oST]; omega)
  have hc4 : qword256 (t₄.vy (.lo .xmm0)) 0 = BitVec.ofNat 64 k := by
    rw [x04, v3, v2, kv (.lo .xmm0) (by decide)]; exact hc
  refine WP.mono (cntDec_ok t₄ hk1 hk hc4)
    fun t₅ ⟨m5, c5, ev5, g5, v5, rd5, wr5⟩ => ?_
  have hs₅ : Scr t₅ base size := ⟨by rw [g5 .rdi (by decide)]; exact hs₄.rdi, wr5 ▸ hs₄.wr, nw⟩
  have gr : ∀ r, r ≠ .rax → t₅.gpr r = t₃.gpr r := fun r hr => by rw [g5 r hr, g4]
  have O5 : Outside base (oCnt S D) 8 t₄.mem t₅.mem := by
    rw [m5]; exact Outside.refl _ _ _ _
  have vx : ∀ j < S.L, t₅.vy (X j) = t.vy (X j) := fun j hj => by
    rw [v5 (X j) (vr_ne0 _), x4 j (by omega), v3, v2]
  have s9 : ∀ r, r ∉ chunkRegsR → r ∉ [Reg.r9, .r10, .r11, .r12] := by
    intro r hr h; apply hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have slw : ∀ r, r ∉ chunkRegsR → r ∉ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r14, .r15] := by
    intro r hr h; apply hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨a', b', ⟨hs₅, xt.congr vx fun _ _ => rfl,
    BuildOk.of_outside bo4 v5 O5 (Or.inl (by simp only [oU6, oST, oCnt]; omega)) (by simp only [oU6, oST]; omega)
      hs₄.rdi hs₅.rdi, ?_, ?_, R, le_rfl, by omega, ?_, ?_, ?_⟩,
    c5, ev5, fun r hr => ?_, ?_, by rw [rd5, rd4, k3.2.2.1, rd2, rd1],
    by rw [wr5, wr4, k3.2.2.2, wr2, wr1]⟩
  · exact TblOk.of_outside (TblOk.of_outside (TblOk.of_outside (TblOk.of_outside B.tb o1
      (by simp only [oMI, oCW]; omega) (by simp only [oCW]; omega) B.scr.rdi hs₁.rdi) o2
      (by simp only [oMI, oST]; omega) (by simp only [oST]; omega) hs₁.rdi hs₂.rdi) O4
      (by simp only [oMI, oU6, oST]; omega) (by simp only [oU6, oST]; omega) hs₂.rdi hs₄.rdi) O5
      (by simp only [oMI, oCnt]; omega) (by simp only [oCnt]; omega) hs₄.rdi hs₅.rdi
  · rw [m5, O4.word (Or.inr (by simp only [oU6, oST, oBS]; omega)) (by simp only [oBS]; omega),
      o2.word (Or.inr (by simp only [oST, oBS]; omega))
      (by simp only [oBS]; omega), o1.word (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega)]
    exact B.bs
  · rw [gr _ (by decide), k3.1 .rbx (by decide), kg2 .rbx (by decide), rb]
  · rw [gr _ (by decide), k3.1 .r14 (by decide), e14, Int.emod_emod_of_dvd _ (dvd_refl _)]
  · rw [gr _ (by decide), k3.1 .r15 (by decide), e15, Int.emod_emod_of_dvd _ (dvd_refl _)]
  · rw [gr r (by rintro rfl; exact hr (by decide)), k3.1 r (s9 r hr), kg2 r (slw r hr), kp r hr]
  · exact (o1.mono le_rfl (by omega)).trans ((o2.mono (by simp only [oCW, oST]; omega)
      (by simp only [oCW, oST]; omega)).trans ((O4.mono (by simp only [oCW, oU6, oST]; omega)
      (by simp only [oCW, oU6, oST]; omega)).trans (O5.mono (by simp only [oCW, oCnt]; omega)
      (by simp only [oCW, oCnt]; omega))))

theorem shl_ofInt (e : Nat) (z : Int) : BitVec.ofInt 64 z <<< e = BitVec.ofInt 64 (2 ^ e * z) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, BitVec.mul_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofInt]
  push_cast
  rw [Int.toNat_emod (Int.pow_nonneg (by decide)) (by decide), show ((2 : Int) ^ e).toNat = 2 ^ e by
    rw [show ((2 : Int) ^ e) = ((2 ^ e : Nat) : Int) by simp, Int.toNat_natCast]]
  rfl

theorem shlLast_ok (S : Shape) (hS : 16 ≤ S.lastN ∧ S.lastN ≤ 30) (s : State) :
    WP isa (.block (shlLast S)) s fun t => t.gpr .r9 = s.gpr .r9 <<< (51 - S.lastN) ∧
      t.gpr .r10 = s.gpr .r10 <<< (51 - S.lastN) ∧ t.gpr .r11 = s.gpr .r11 <<< (51 - S.lastN) ∧
      t.gpr .r12 = s.gpr .r12 <<< (51 - S.lastN) ∧ X25519.X86_64.Keeps [.r9, .r10, .r11, .r12] s t := by
  have hc : 1 ≤ 51 - S.lastN ∧ 51 - S.lastN ≤ 63 := by omega
  irun [shlLast, execShift, hc]
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h9, h10, h11, h12⟩ := hr
  simp only [RegUpd.gpr_setReg_of_ne (h := h12), RegUpd.gpr_setReg_of_ne (h := h11),
    RegUpd.gpr_setReg_of_ne (h := h10), RegUpd.gpr_setReg_of_ne (h := h9), State.setFlags]

/-- The state before an update, as `BInv` without the steps' registers. -/
structure PInv (S : Shape) (base : Addr) (size D m mi : Nat) (x c : Int) (j n N : Nat) (d f g a b : Int) (s : State) : Prop where
  scr : Scr s base size
  xr : XRep S s (w4 f g a b)
  bo : BuildOk S s D (2 ^ (51 - N) * (pend N d f g).u) (2 ^ (51 - N) * (pend N d f g).v)
    (2 ^ (51 - N) * (pend N d f g).q) (2 ^ (51 - N) * (pend N d f g).r)
  tb : TblOk S s D m mi
  bs : word s.mem base (oBS S D) = 2 ^ 51
  run : RunOk m x c j n d f g a b
  hN : N ≤ 51
  hn : n + N ≤ 51 * S.full + S.lastN

/-- The last batch: `lastN` steps, their matrix times `2^(51 - lastN)` in lanes. -/
theorem batchLast_ok {S : Shape} {base : Addr} {size D m mi : Nat} {x c : Int} {j n N : Nat} {d f g a b : Int} {s : State}
    (G : IGlob S base size D m mi x) (B : BInv S base size D m mi x c j n N d f g a b s) (hn : n + N + S.lastN ≤ 51 * S.full + S.lastN) :
    WP isa (.block (batchLast S D)) s fun t => ∃ a' b' : Int,
      PInv S base size D m mi x c (j + 1) (n + N) S.lastN (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g) a' b' t ∧
      (∀ r, r ∉ chunkRegsR → t.gpr r = s.gpr r) ∧ Outside base (oCW S D) 128 s.mem t.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have lay := G.lay
  have hlN := G.last
  have hL3 : 3 ≤ S.L ∧ S.L ≤ 11 := G.sh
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
  have hd30 : |M.d| ≤ 2 ^ 30 := by have := B.hn; have := G.tot; omega
  rw [batchLast]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (iter_num G B G.sg (N' := S.lastN) fun u hu hb => stepsLast_ok S G.last u hd30 hF
      (by rw [hb, B.rbx]) (by rw [hu .r14 (by decide)]; exact B.r14) (by rw [hu .r15 (by decide)]; exact B.r15))
    fun t ⟨a', b', xt, R, _, o1, rd1, wr1, _, r9, r10, r11, r12, kp, kv⟩ => ?_
  have hs₁ : Scr t base size := ⟨by rw [kp .rdi (by decide)]; exact B.scr.rdi, wr1 ▸ B.scr.wr, nw⟩
  rw [WP.block_append_iff]
  refine WP.mono (vk_keep _ (shlLast_vk S) (shlLast_ok S G.last t)) fun t₂ ⟨⟨s9, s10, s11, s12, k2⟩, v2⟩ => ?_
  have hs₂ := hs₁.of_keeps k2 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (negs_ok t₂) fun t₃ ⟨n9, n10, n11, n12, k3, v3⟩ => ?_
  have hs₃ := hs₂.of_keeps k3 (by decide)
  refine WP.mono (build_ok S t₃ D (matOk_of M.d (-M.f) (-M.g) (N := S.lastN) (by omega))
      (by rw [n9, s9, r9, shl_ofInt, BitVec.ofInt_neg])
      (by rw [n10, s10, r10, shl_ofInt, BitVec.ofInt_neg])
      (by rw [n11, s11, r11, shl_ofInt, BitVec.ofInt_neg])
      (by rw [n12, s12, r12, shl_ofInt, BitVec.ofInt_neg])
      (fun k hk => by rw [v3, v2, kv rMask (by decide)]; exact B.bo.mask k hk)
      (by rw [ea_sc, hs₃.rdi]; exact ld_sc hs₃ (by simp only [oBS]; omega))
      (by
        rw [ea_sc, hs₃.rdi]
        show word t₃.mem base (oBS S D) = _
        rw [k3.2.1, k2.2.1, o1.word (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega)]
        exact B.bs)
      (inW32 hs₃ (by simp only [oU6, oST]; omega)))
    fun t₄ ⟨bo4, x4, _, gp4, m4, rd4, wr4⟩ => ?_
  have g4 : t₄.gpr = t₃.gpr := congrArg GV.GP.gpr gp4
  have hs₄ : Scr t₄ base size := ⟨by rw [g4]; exact hs₃.rdi, wr4 ▸ hs₃.wr, nw⟩
  have O4 : Outside base (oU6 S D) 32 t.mem t₄.mem := by
    rw [m4, ea_sc, hs₃.rdi, k3.2.1, k2.2.1]; exact writeW256_outside' _ _ _ (by simp only [oU6, oST]; omega)
  have s9 : ∀ r, r ∉ chunkRegsR → r ∉ [Reg.r9, .r10, .r11, .r12] := by
    intro r hr h; apply hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  refine ⟨a', b', ⟨hs₄, xt.congr (fun j hj => by rw [x4 j (by omega), v3, v2]) fun _ _ => rfl, bo4, ?_, ?_, R,
    by omega, by omega⟩, fun r hr => by rw [g4, k3.1 r (s9 r hr), k2.1 r (s9 r hr), kp r hr],
    (o1.mono le_rfl (by omega)).trans (O4.mono (by simp only [oCW, oU6, oST]; omega)
      (by simp only [oCW, oU6, oST]; omega)),
    by rw [rd4, k3.2.2.1, k2.2.2.1, rd1], by rw [wr4, k3.2.2.2, k2.2.2.2, wr1]⟩
  · exact TblOk.of_outside (TblOk.of_outside B.tb o1 (by simp only [oMI, oCW]; omega) (by simp only [oCW]; omega)
      B.scr.rdi hs₁.rdi) O4 (by simp only [oMI, oU6, oST]; omega) (by simp only [oU6, oST]; omega) hs₁.rdi hs₄.rdi
  · rw [O4.word (Or.inr (by simp only [oU6, oST, oBS]; omega)) (by simp only [oBS]; omega),
      o1.word (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega)]
    exact B.bs

/-- What the start's limbs need of a shape: `3 ≤ L ≤ 11`, the top limb starts inside the last word, not at
its bit `0`. -/
structure SOk (S : Shape) : Prop where
  l : LOk S
  w : 52 * (S.L - 1) / 64 + 1 = S.W
  b : 52 * (S.L - 1) % 64 ≠ 0

/-- The top of the batch with `k` full batches left, from `s₀`. -/
def LInv (S : Shape) (base : Addr) (size D m mi : Nat) (x c : Int) (s₀ : State) (k : Nat) (t : State) : Prop :=
  ∃ (j n N : Nat) (d f g a b : Int), BInv S base size D m mi x c j n N d f g a b t ∧ j + k = S.full ∧
    n + N + 51 * k = 51 * S.full ∧ qword256 (t.vy (.lo .xmm0)) 0 = BitVec.ofNat 64 k ∧
    (∀ r, r ∉ chunkRegsR → t.gpr r = s₀.gpr r) ∧ Outside base (oCW S D) 152 s₀.mem t.mem ∧
    t.rd = s₀.rd ∧ t.wr = s₀.wr

/-- The full batches, counted down in `xmm0`. -/
theorem loop_ok {S : Shape} {base : Addr} {size D m mi : Nat} {x c : Int} {s₀ s : State} (G : IGlob S base size D m mi x)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ S.full) (h : LInv S base size D m mi x c s₀ k s) :
    WP isa (.loop (.block (batchFull S D)) .ne) s (LInv S base size D m mi x c s₀ 0) := by
  refine WP.loop (M := isa) (fun k t => 1 ≤ k ∧ k ≤ S.full ∧ LInv S base size D m mi x c s₀ k t) ?_ k s ⟨hk1, hk, h⟩
  intro k t ⟨h1, h17, j, n, N, d, f, g, a, b, B, hj, hn, hc, kg, ko, krd, kwr⟩
  refine WP.mono (batchFull_ok G B h1 (by have := G.tot; omega) hc (by omega))
    fun t' ⟨a', b', B', hc', ev, kg', ko', rd', wr'⟩ => ?_
  have L : ∀ k', k' = k - 1 → LInv S base size D m mi x c s₀ k' t' := fun k' hk' => by
    subst hk'
    exact ⟨j + 1, n + N, 51, _, _, _, a', b', B', by omega, by omega, hc', fun r hr => by rw [kg' r hr, kg r hr],
      ko.trans ko', by rw [rd', krd], by rw [wr', kwr]⟩
  by_cases hz : k - 1 = 0
  · exact Or.inl ⟨by rw [ev]; simp [hz], L 0 hz.symm⟩
  · exact Or.inr ⟨by rw [ev]; simp [hz], k - 1, by omega, by omega, by omega, L _ rfl⟩

end VG.Proof.Weierstrass.X86_64.IV
