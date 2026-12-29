module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64.Ifma
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.CombSteps
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Flags
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Scalars
public import VerifiedGarbage.Proof.Ecdh.X86_64.P521.Comb
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.MulBaseIfma
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages
import VerifiedGarbage.Proof.Framework.Merge
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
import VerifiedGarbage.Proof.Weierstrass.Law3
import VerifiedGarbage.Proof.Weierstrass.Jac
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Fprog
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# P-521 verification on x86-64 with AVX512_IFMA: the points by the comb and `vg_p521_mul_base_ifma`

`points521Comb` computes `R = [u]G + [v]Q`: `[v]Q` by ECDH's comb, `[u]G` by `vg_p521_mul_base_ifma`, each
projective, a scalar of zero giving `O` by masks (`Cfg.nonzero`), their sum by the complete addition (`rcb3`),
then in Jacobian coordinates. The steps around the two multiplications are here, each on the working space's
offsets.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521.Comb

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Ecdsa.Verify.X86_64 (p521vxc comb521Pre)
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.Mont.X86_64 (Keeps.regs)
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdh.X86_64 Spec.Weierstrass
open VG.Proof.Ecdsa.Verify.X86_64 (Mid JointPointsPost ProjectiveInput consts_tmv)
open VG.Proof.Ecdh.X86_64.P521 (mulQC mulQCP_ok ConstsG cWP)
open VG.Impl.Ecdh.X86_64 (p521xi PX PY)
open VG.Impl.Ecdsa.Verify.X86_64 (U V)
open VG.Proof.Fe48.X86_64.P521.HComb (Far24)
open VG.Proof.Ecdsa.X86_64.P521 (mulBaseIfma_ok mbW24)
open VG.Impl.Ecdsa.Verify.X86_64 (comb521Mid comb521Zero keepSel521 comb521R comb521T comb521D comb521S comb521Jac)
open VG.Impl.Weierstrass (rcb3)
open VG.Proof.Ecdsa.Verify.X86_64.CombSteps

/-- What `comb521Pre` changes. -/
abbrev preW : List (Nat × Nat) := [(2368, 72), (1576, 72), (2296, 72), (3304, 1), (3240, 8)]

theorem combPre_eq : comb521Pre = copy 9 2368 2512 ++ copy 9 1576 2296 ++ copy 9 2296 2584 ++
    ([.mov .rax (.mem (sc 2296)), .alu .and .rax (.imm 1), .store8 (sc 3304) .rax] : List Instr) ++
    p521vxc.nonzero 2584 ++ ([.store (sc 3240) .rdx] : List Instr) := rfl

/-- `comb521Pre`: `u` into `D`, `r` into `TY`, `v` into `K`, `v`'s low bit and mask. -/
theorem combPre_ok {s : State} {base : Addr} (hs : Scr s base wide) :
    WP isa (.block comb521Pre) s fun t => Scr t base wide ∧ KeepRegs [.rax, .rcx, .rdx] s t ∧
      Unch base preW s.mem t.mem ∧
      wordsVal t.mem base 2368 9 = wordsVal s.mem base 2512 9 ∧
      wordsVal t.mem base 1576 9 = wordsVal s.mem base 2296 9 ∧
      wordsVal t.mem base 2296 9 = wordsVal s.mem base 2584 9 ∧
      t.mem (off base 3304) = (if (wordsVal s.mem base 2584 9).testBit 0 then 1 else 0) ∧
      word t.mem base 3240 = mask (wordsVal s.mem base 2584 9 ≠ 0) := by
  have hn := hs.nowrap
  have hsz : wide = 8192 := rfl
  rw [combPre_eq]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (copyU_ok 9 hs (o := 2368) (a := 2512) (by omega) (by omega) (by omega)) fun s₁ ⟨e₁, k₁, U₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copyU_ok 9 hs₁ (o := 1576) (a := 2296) (by omega) (by omega) (by omega)) fun s₂ ⟨e₂, k₂, U₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copyU_ok 9 hs₂ (o := 2296) (a := 2584) (by omega) (by omega) (by omega)) fun s₄ ⟨e₄, k₄, U₄⟩ => ?_
  have hs₄ := hs₂.of_keepRegs k₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (bit0_ok hs₄ (k := 2296) (b := 3304) (by omega) (by omega)) fun s₅ ⟨e₅, k₅, U₅⟩ => ?_
  have hs₅ := hs₄.of_keepRegs k₅ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (nonzero_ok p521vxc hs₅ (a := 2584) (by decide) (by decide)) fun s₆ ⟨e₆, k₆⟩ => ?_
  have hs₆ := hs₅.of_keepRegs (Keeps.regs k₆) (by decide)
  have U₆ : Unch base [] s₅.mem s₆.mem := fun _ _ => by rw [k₆.2.1]
  refine WP.mono (storeU_ok hs₆ .rdx (d := 3240) (by omega)) fun s₇ ⟨e₇, k₇, U₇⟩ => ?_
  have k : KeepRegs [.rax, .rcx, .rdx] s s₇ :=
    (((((k₁.trans k₂).trans k₄).trans k₅).mono (by decide)).trans ((Keeps.regs k₆).mono (by decide))).trans
      (k₇.mono (by decide))
  have V₁ := ((((U₂.trans U₄).trans U₅).trans U₆).trans U₇)
  have V₂ := (((U₄.trans U₅).trans U₆).trans U₇)
  have V₄ := ((U₅.trans U₆).trans U₇)
  have v₂ : wordsVal s₂.mem base 2584 9 = wordsVal s.mem base 2584 9 :=
    ((U₁.trans U₂).wordsVal (by decide) (by omega))
  have v₅ : wordsVal s₅.mem base 2584 9 = wordsVal s.mem base 2584 9 :=
    (((U₄.trans U₅).wordsVal (by decide) (by omega))).trans v₂
  refine ⟨hs₆.of_keepRegs k₇ (by decide), k, (((((U₁.trans U₂).trans U₄).trans U₅).trans U₆).trans U₇).mono (by decide),
    (V₁.wordsVal (by decide) (by omega)).trans e₁,
    (V₂.wordsVal (by decide) (by omega)).trans (e₂.trans ((U₁.wordsVal (by decide) (by omega)))),
    (V₄.wordsVal (by decide) (by omega)).trans (e₄.trans v₂), ?_, ?_⟩
  · rw [(U₆.trans U₇).byte (by decide) (by omega), e₅, ← testBit0_wordsVal s₄.mem base 2296 8, e₄, v₂]
  · rw [e₇, e₆, show p521vxc.n = 9 from rfl, v₅]

/-- What the setup and the comb change. -/
abbrev combAW : List (Nat × Nat) := preW ++ cWP

/-- The setup and the comb: `u`, `r` and `v`'s mask kept, `[v]Q` at `R` (projective). -/
theorem stageA_ok (hI : InvSounds) (hII : InvSoundsI) (hc : BaseCfgOk p521vxc) (hL : Weierstrass.Law Spec.P521.curve)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve)
    {s₀ s : State} {base : Addr} {g : Reg → BitVec 64} (h : Mid p521vxc s₀ base g s) (hZ : Scr s base 24576)
    (hG : ConstsG base s)
    {Q : Point p521vxc.C} (hQ : onCurve p521vxc.C Q = true)
    (hq : Rep p521vxc.C (tmv p521vxc.C p521vxc.n base s (p521vxc.sl PX))
      (tmv p521vxc.C p521vxc.n base s (p521vxc.sl PY)) (tmv p521vxc.C p521vxc.n base s (p521vxc.sl ONEP)) Q) :
    WP isa (.seq (.block comb521Pre) mulQC.inline) s fun t =>
      Scr t base wide ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms ∧ Fixed p521vxc base g t.mem ∧
      Unch base combAW s.mem t.mem ∧
      sv p521vxc base t D = sv p521vxc base s U ∧
      wordsVal t.mem base 1576 9 = sv p521vxc base s K ∧
      word t.mem base 3240 = mask (sv p521vxc base s V ≠ 0) ∧
      (1 ≤ sv p521vxc base s V → sv p521vxc base s V < p521vxc.C.n →
        Rep p521vxc.C (tmv p521vxc.C p521vxc.n base t (p521vxc.sl RX))
          (tmv p521vxc.C p521vxc.n base t (p521vxc.sl RY))
          (tmv p521vxc.C p521vxc.n base t (p521vxc.sl RZ)) (mul (sv p521vxc base s V) Q)) ∧
      sv p521vxc base t RX < p521vxc.C.p ∧ sv p521vxc base t RY < p521vxc.C.p ∧
      sv p521vxc base t RZ < p521vxc.C.p := by
  have hs := h.scr
  have hn := hs.nowrap
  have hsz : wide = 8192 := rfl
  refine WP.seq (WP.mono_syms (combPre_ok hs) fun s₁ ⟨hs₁, k₁, U₁, d₁, r₁, kv₁, b₁, m₁⟩ sy₁ => ?_)
  obtain F₁ : Fixed p521xi base g s₁.mem :=
    Fixed.cfg (c := p521vxc) (c' := p521xi) rfl rfl (h.fixed.unch hc.n10 hn (by unfold FixedOk; decide) U₁)
  have hG₁ : ConstsG base s₁ := hG.keep sy₁ k₁.rd (VG.Proof.Ecdh.X86_64.Unch.beyond U₁ (by decide))
  have hZ₁ : Scr s₁ base 24576 := hZ.of_keepRegs k₁ (by decide)
  have px : sv p521vxc base s₁ PX = sv p521vxc base s PX := sv_unch U₁ hc.n10 hn (by decide) (by decide)
  have py : sv p521vxc base s₁ PY = sv p521vxc base s PY := sv_unch U₁ hc.n10 hn (by decide) (by decide)
  have po : sv p521vxc base s₁ ONEP = sv p521vxc base s ONEP := sv_unch U₁ hc.n10 hn (by decide) (by decide)
  have hrep : Rep p521vxc.C (tmv p521vxc.C p521vxc.n base s₁ (p521vxc.sl PX))
      (tmv p521vxc.C p521vxc.n base s₁ (p521vxc.sl PY)) (tmv p521vxc.C p521vxc.n base s₁ (p521vxc.sl ONEP)) Q := by
    simp only [tmv] at hq ⊢
    simp only [sv] at px py po
    rw [px, py, po]
    exact hq
  have kv : sv p521vxc base s₁ K = sv p521vxc base s V := kv₁
  have ht : s₁.mem (off base (bitsAt p521vxc.n 0)) = if (sv p521vxc base s₁ K).testBit 0 then 1 else 0 := by
    rw [kv]; exact b₁
  obtain hpx : sv p521vxc base s₁ PX < p521vxc.C.p := by rw [px]; exact h.px_lt
  obtain hpy : sv p521vxc base s₁ PY < p521vxc.C.p := by rw [py]; exact h.py_lt
  have hv8 : sv p521vxc base s₁ K < 2 ^ (8 * p521vxc.C.len) := by
    rw [kv]; exact Nat.lt_of_lt_of_le h.v_lt hc.n_len
  obtain hv8' : sv p521vxc base s V < 2 ^ (8 * p521xi.C.len) := Nat.lt_of_lt_of_le h.v_lt
    (Eq.mp (by kernel_rfl : (p521vxc.C.n ≤ 2 ^ (8 * p521vxc.C.len)) = (p521vxc.C.n ≤ 2 ^ (8 * p521xi.C.len))) hc.n_len)
  obtain hrep' : Rep p521xi.C (tmv p521xi.C p521xi.n base s₁ (p521xi.sl PX))
      (tmv p521xi.C p521xi.n base s₁ (p521xi.sl PY)) (tmv p521xi.C p521xi.n base s₁ (p521xi.sl ONEP)) Q :=
    Eq.mp (by kernel_rfl : (Rep p521vxc.C (tmv p521vxc.C p521vxc.n base s₁ (p521vxc.sl PX))
      (tmv p521vxc.C p521vxc.n base s₁ (p521vxc.sl PY)) (tmv p521vxc.C p521vxc.n base s₁ (p521vxc.sl ONEP)) Q) =
      Rep p521xi.C (tmv p521xi.C p521xi.n base s₁ (p521xi.sl PX))
      (tmv p521xi.C p521xi.n base s₁ (p521xi.sl PY)) (tmv p521xi.C p521xi.n base s₁ (p521xi.sl ONEP)) Q) hrep
  refine WP.mono_syms (mulQCP_ok hI hII hL hO hK hs₁ (hZ₁.mono (by decide)) hG₁ F₁ (P := Q) hQ hpx hpy hrep'
    (k := sv p521vxc base s V) kv hv8' (kv ▸ ht)) fun t M syt => ?_
  obtain xt : sv p521vxc base t RX < p521vxc.C.p :=
    Eq.mp (by kernel_rfl : (sv p521xi base t RX < p521xi.C.p) = (sv p521vxc base t RX < p521vxc.C.p)) M.rx_lt
  obtain yt : sv p521vxc base t RY < p521vxc.C.p :=
    Eq.mp (by kernel_rfl : (sv p521xi base t RY < p521xi.C.p) = (sv p521vxc base t RY < p521vxc.C.p)) M.ry_lt
  obtain zt : sv p521vxc base t RZ < p521vxc.C.p :=
    Eq.mp (by kernel_rfl : (sv p521xi base t RZ < p521xi.C.p) = (sv p521vxc base t RZ < p521vxc.C.p)) M.rz_lt
  obtain qt : 1 ≤ sv p521vxc base s V → sv p521vxc base s V < p521vxc.C.n →
      Rep p521vxc.C (tmv p521vxc.C p521vxc.n base t (p521vxc.sl RX))
        (tmv p521vxc.C p521vxc.n base t (p521vxc.sl RY))
        (tmv p521vxc.C p521vxc.n base t (p521vxc.sl RZ)) (mul (sv p521vxc base s V) Q) :=
    Eq.mp (by kernel_rfl : (1 ≤ sv p521vxc base s V → sv p521vxc base s V < p521xi.C.n →
      Rep p521xi.C (tmv p521xi.C p521xi.n base t (p521xi.sl RX))
        (tmv p521xi.C p521xi.n base t (p521xi.sl RY))
        (tmv p521xi.C p521xi.n base t (p521xi.sl RZ)) (mul (sv p521vxc base s V) Q)) =
      (1 ≤ sv p521vxc base s V → sv p521vxc base s V < p521vxc.C.n →
      Rep p521vxc.C (tmv p521vxc.C p521vxc.n base t (p521vxc.sl RX))
        (tmv p521vxc.C p521vxc.n base t (p521vxc.sl RY))
        (tmv p521vxc.C p521vxc.n base t (p521vxc.sl RZ)) (mul (sv p521vxc base s V) Q))) M.q
  have Ut := M.unch
  refine ⟨M.scr, M.keep.rd.trans k₁.rd, M.keep.wr.trans k₁.wr, syt.trans sy₁,
    Fixed.cfg (c := p521xi) (c' := p521vxc) rfl rfl M.fixed,
    U₁.trans Ut, (sv_unch Ut hc.n10 hn (i := D) (by decide) (by decide)).trans d₁,
    (Ut.wordsVal (by decide) (by omega)).trans r₁,
    (Ut.word (by decide) (by omega)).trans m₁, qt, xt, yt, zt⟩

abbrev midW : List (Nat × Nat) := [(1360, 72), (1432, 72), (1504, 72), (2296, 72)]

theorem combMid_eq : comb521Mid = copy 9 1360 1072 ++ copy 9 1432 1144 ++ copy 9 1504 1216 ++ copy 9 2296 2368 ++
    ([.mov .rcx (.reg .rdi)] : List Instr) := rfl

theorem movRcxRdi_ok (s : State) :
    WP isa (.block [.mov .rcx (.reg .rdi)]) s fun t => t.gpr .rcx = s.gpr .rdi ∧ Keeps [.rcx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some, RegUpd.gpr_setReg,
    Option.some.injEq, exists_eq_left', ite_true]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

/-- `[v]Q` from `R` to `DY`, `DZ`, `TX`, `u` to `K`, and `rcx` set to the working space. -/
theorem stageMid_ok {t : State} {base : Addr} (hs : Scr t base wide) :
    WP isa (.block comb521Mid) t fun s₄ => Scr s₄ base wide ∧ KeepRegs [.rax, .rcx] t s₄ ∧ s₄.syms = t.syms ∧
      Unch base midW t.mem s₄.mem ∧
      wordsVal s₄.mem base 1360 9 = wordsVal t.mem base 1072 9 ∧
      wordsVal s₄.mem base 1432 9 = wordsVal t.mem base 1144 9 ∧
      wordsVal s₄.mem base 1504 9 = wordsVal t.mem base 1216 9 ∧
      wordsVal s₄.mem base 2296 9 = wordsVal t.mem base 2368 9 := by
  have hn := hs.nowrap
  have hsz : wide = 8192 := rfl
  rw [combMid_eq]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyU_ok 9 hs (o := 1360) (a := 1072) (by omega) (by omega) (by omega)) fun s₁ ⟨e₁, k₁, U₁⟩ sy₁ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyU_ok 9 hs₁ (o := 1432) (a := 1144) (by omega) (by omega) (by omega)) fun s₂ ⟨e₂, k₂, U₂⟩ sy₂ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyU_ok 9 hs₂ (o := 1504) (a := 1216) (by omega) (by omega) (by omega)) fun s₃ ⟨e₃, k₃, U₃⟩ sy₃ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyU_ok 9 hs₃ (o := 2296) (a := 2368) (by omega) (by omega) (by omega))
    fun s₅ ⟨e₄₀, k₅, U₄₀⟩ sy₅ => ?_
  have hs₅ := hs₃.of_keepRegs k₅ (by decide)
  refine WP.mono_syms (movRcxRdi_ok s₅) fun s₄ ⟨_, k₆⟩ sy₆ => ?_
  have hs₄ := hs₅.of_keepRegs (Keeps.regs k₆) (by decide)
  have M₆ : s₄.mem = s₅.mem := k₆.2.1
  have U₄ : Unch base [(2296, 8 * 9)] s₃.mem s₄.mem := by rw [M₆]; exact U₄₀
  have e₄ : wordsVal s₄.mem base 2296 9 = wordsVal s₃.mem base 2368 9 := by rw [M₆]; exact e₄₀
  have k : KeepRegs [.rax, .rcx] t s₄ := (((((k₁.trans k₂).trans k₃).trans k₅).mono (by decide))).trans
    ((Keeps.regs k₆).mono (by decide))
  refine ⟨hs₄, k, sy₆.trans (sy₅.trans (sy₃.trans (sy₂.trans sy₁))), (((U₁.trans U₂).trans U₃).trans U₄).mono (by decide),
    (((U₂.trans U₃).trans U₄).wordsVal (by decide) (by omega)).trans e₁,
    ((U₃.trans U₄).wordsVal (by decide) (by omega)).trans (e₂.trans (U₁.wordsVal (by decide) (by omega))),
    (U₄.wordsVal (by decide) (by omega)).trans (e₃.trans ((U₁.trans U₂).wordsVal (by decide) (by omega))),
    e₄.trans (((U₁.trans U₂).trans U₃).wordsVal (by decide) (by omega))⟩

/-- `stageMid_ok`, then `vg_p521_mul_base_ifma`: `[u]G` at `R`. -/
theorem stageB_ok (hI : InvSounds) (hII : InvSoundsI) (hc : BaseCfgOk p521vxc) (hL : Weierstrass.Law Spec.P521.curve)
    {s t : State} {base : Addr} {g : Reg → BitVec 64}
    (hTb : ∀ w : State, w.rd = s.rd → w.syms = s.syms → Unch base [(0, 24576)] s.mem w.mem →
      TblMem w (w.syms "VG_P521_HCOMB64") (p521xs.combWords p521h.d) ∧
        (∀ i < (p521xs.combWords p521h.d).length, ∀ b < 8,
        wide ≤ ofs base (w.syms "VG_P521_HCOMB64" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) ∧
        Far24 base (w.syms "VG_P521_HCOMB64") 101376)
    (hs : Scr t base wide) (hZ : Scr t base 24576) (hrd : t.rd = s.rd) (hsy : t.syms = s.syms) (F : Fixed p521vxc base g t.mem)
    (U : Unch base combAW s.mem t.mem) :
    WP isa (.seq (.block comb521Mid) mulBaseP521Ifma.inlineAll) t fun w =>
      Scr w base wide ∧ w.rd = s.rd ∧ w.wr = t.wr ∧ w.syms = s.syms ∧ Fixed p521vxc base g w.mem ∧
      Unch base (midW ++ mbW24) t.mem w.mem ∧
      wordsVal w.mem base 1360 9 = wordsVal t.mem base 1072 9 ∧
      wordsVal w.mem base 1432 9 = wordsVal t.mem base 1144 9 ∧
      wordsVal w.mem base 1504 9 = wordsVal t.mem base 1216 9 ∧
      (0 < sv p521vxc base t D → sv p521vxc base t D < p521vxc.C.n →
        Rep p521vxc.C (tmv p521vxc.C p521vxc.n base w (p521vxc.sl RX))
          (tmv p521vxc.C p521vxc.n base w (p521vxc.sl RY))
          (tmv p521vxc.C p521vxc.n base w (p521vxc.sl RZ)) (mul (sv p521vxc base t D) (G p521vxc.C))) ∧
      sv p521vxc base w RX < p521vxc.C.p ∧ sv p521vxc base w RY < p521vxc.C.p ∧
      sv p521vxc base w RZ < p521vxc.C.p := by
  have hn := hs.nowrap
  refine WP.seq (WP.mono_syms (stageMid_ok hs) fun s₄ ⟨hs₄, k, sy₄, V, c₁, c₂, c₃, kv⟩ _ => ?_)
  obtain F₄ : Fixed p521vxc base g s₄.mem := F.unch hc.n10 hn (by unfold FixedOk; decide) V
  have hsy₄ : s₄.syms = s.syms := sy₄.trans hsy
  obtain ⟨hTM, hout, hfar⟩ := hTb s₄ (k.rd.trans hrd) hsy₄ ((U.trans V).cover (by decide))
  refine WP.mono_syms (mulBaseIfma_ok hI hII hL (hZ.regrow hs₄ k.wr) (Fixed.cfg (c := p521vxc) (c' := p521xs) rfl rfl F₄) hTM hout hfar kv)
    fun w ⟨kw, Uw, Mw, ltw, qw⟩ syw => ?_
  refine ⟨hs₄.of_keepRegs kw (by decide), kw.rd.trans (k.rd.trans hrd), kw.wr.trans k.wr, syw.trans hsy₄,
    F₄.unch hc.n10 hn (by unfold FixedOk; decide) Uw, V.trans Uw,
    (Uw.wordsVal (by decide) (by omega)).trans c₁, (Uw.wordsVal (by decide) (by omega)).trans c₂,
    (Uw.wordsVal (by decide) (by omega)).trans c₃, fun h1 h2 => ?_, ltw _ (by decide), ltw _ (by decide), ltw _ (by decide)⟩
  exact Eq.mp (by kernel_rfl : (Rep p521xs.C (tmv p521xs.C p521xs.n base w (p521xs.sl RX))
      (tmv p521xs.C p521xs.n base w (p521xs.sl RY)) (tmv p521xs.C p521xs.n base w (p521xs.sl RZ))
      (mul (sv p521vxc base t D) (G p521xs.C))) = Rep p521vxc.C (tmv p521vxc.C p521vxc.n base w (p521vxc.sl RX))
      (tmv p521vxc.C p521vxc.n base w (p521vxc.sl RY)) (tmv p521vxc.C p521vxc.n base w (p521vxc.sl RZ))
      (mul (sv p521vxc base t D) (G p521vxc.C))) (qw h1 h2)

/-- A point at `x`, `y`, `z` kept where the mask `rcx` is all ones (`c`), else `(Z, O, Z)` from `ZERO` and `ONEP`. -/
theorem keepPt_ok {s : State} {base : Addr} (hs : Scr s base wide) (c : Bool)
    (hc : s.gpr .rcx = if c then BitVec.allOnes 64 else 0) {x y z : Nat} (hx : 496 ≤ x) (hy : x + 72 ≤ y)
    (hz : y + 72 ≤ z) (hz' : z + 72 ≤ wide) :
    WP isa (.block (sel 9 x 280 x ++ sel 9 y 424 y ++ sel 9 z 280 z)) s fun t =>
      wordsVal t.mem base x 9 = (if c then wordsVal s.mem base x 9 else wordsVal s.mem base 280 9) ∧
      wordsVal t.mem base y 9 = (if c then wordsVal s.mem base y 9 else wordsVal s.mem base 424 9) ∧
      wordsVal t.mem base z 9 = (if c then wordsVal s.mem base z 9 else wordsVal s.mem base 280 9) ∧
      KeepRegs [.rax, .rdx] s t ∧ Unch base [(x, 72), (y, 72), (z, 72)] s.mem t.mem := by
  have hn := hs.nowrap
  have hsz : wide = 8192 := rfl
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel_ok c 9 hs hc (o := x) (a := 280) (b := x) (by omega) (by omega) (by omega) (by omega)
    (by omega)) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok c 9 hs₁ (by rw [k₁.gpr _ (by decide), hc]) (o := y) (a := 424) (b := y) (by omega)
    (by omega) (by omega) (by omega) (by omega)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (sel_ok c 9 hs₂ (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), hc]) (o := z) (a := 280)
    (b := z) (by omega) (by omega) (by omega) (by omega) (by omega)) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  have U₁ := O₁.unch; have U₂ := O₂.unch; have U₃ := O₃.unch
  have a₁ : ∀ d, d + 72 ≤ wide → (d + 72 ≤ x ∨ x + 72 ≤ d) →
      wordsVal s₁.mem base d 9 = wordsVal s.mem base d 9 := fun d h1 h2 =>
    U₁.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega) (by omega)
  have a₂ : ∀ d, d + 72 ≤ wide → (d + 72 ≤ y ∨ y + 72 ≤ d) →
      wordsVal s₂.mem base d 9 = wordsVal s₁.mem base d 9 := fun d h1 h2 =>
    U₂.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega) (by omega)
  have a₃ : ∀ d, d + 72 ≤ wide → (d + 72 ≤ z ∨ z + 72 ≤ d) →
      wordsVal s₃.mem base d 9 = wordsVal s₂.mem base d 9 := fun d h1 h2 =>
    U₃.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega) (by omega)
  refine ⟨?_, ?_, ?_, (k₁.trans k₂).trans k₃, ((U₁.trans U₂).trans U₃).mono (by simp)⟩
  · rw [a₃ x (by omega) (by omega), a₂ x (by omega) (by omega), e₁]
  · rw [a₃ y (by omega) (by omega), e₂, a₁ y (by omega) (by omega), a₁ 424 (by omega) (by omega)]
  · rw [e₃, a₂ z (by omega) (by omega), a₁ z (by omega) (by omega), a₂ 280 (by omega) (by omega),
      a₁ 280 (by omega) (by omega)]

theorem combZero_eq : comb521Zero = p521vxc.nonzero 2368 ++ (([.mov .rcx (.reg .rdx)] : List Instr) ++
    ((sel 9 1072 280 1072 ++ sel 9 1144 424 1144 ++ sel 9 1216 280 1216) ++ (([.mov .rcx (.mem (sc 3240))] : List Instr) ++
    ((sel 9 1360 280 1360 ++ sel 9 1432 424 1432 ++ sel 9 1504 280 1504) ++
      setConst p521vxc.n 2224 (p521vxc.mont p521vxc.C.b))))) := by
  simp only [comb521Zero, keepSel521, List.append_assoc]; rfl

abbrev zeroW : List (Nat × Nat) := [(1072, 72), (1144, 72), (1216, 72), (1360, 72), (1432, 72), (1504, 72), (2224, 72)]

/-- `comb521Zero`: `R` kept if `u ≠ 0`, `T` if `v ≠ 0`, else `(Z, O, Z)`; `b` (Montgomery) into `PT`. -/
theorem combZero_ok (hc : BaseCfgOk p521vxc) {s : State} {base : Addr} (hs : Scr s base wide) {v : Nat}
    (hm : word s.mem base 3240 = mask (v ≠ 0)) :
    WP isa (.block comb521Zero) s fun t =>
      Scr t base wide ∧ KeepRegs [.rax, .rcx, .rdx] s t ∧ Unch base zeroW s.mem t.mem ∧
      wordsVal t.mem base 1072 9 = (if decide (wordsVal s.mem base 2368 p521vxc.n ≠ 0) then wordsVal s.mem base 1072 9
        else wordsVal s.mem base 280 9) ∧
      wordsVal t.mem base 1144 9 = (if decide (wordsVal s.mem base 2368 p521vxc.n ≠ 0) then wordsVal s.mem base 1144 9
        else wordsVal s.mem base 424 9) ∧
      wordsVal t.mem base 1216 9 = (if decide (wordsVal s.mem base 2368 p521vxc.n ≠ 0) then wordsVal s.mem base 1216 9
        else wordsVal s.mem base 280 9) ∧
      wordsVal t.mem base 1360 9 = (if decide (v ≠ 0) then wordsVal s.mem base 1360 9 else wordsVal s.mem base 280 9) ∧
      wordsVal t.mem base 1432 9 = (if decide (v ≠ 0) then wordsVal s.mem base 1432 9 else wordsVal s.mem base 424 9) ∧
      wordsVal t.mem base 1504 9 = (if decide (v ≠ 0) then wordsVal s.mem base 1504 9 else wordsVal s.mem base 280 9) ∧
      wordsVal t.mem base 2224 p521vxc.n = p521vxc.mont p521vxc.C.b := by
  have hn := hs.nowrap
  have hsz : wide = 8192 := rfl
  have h9 : p521vxc.n = 9 := rfl
  rw [combZero_eq, WP.block_append_iff]
  refine WP.mono (nonzero_ok p521vxc hs (a := 2368) (by decide) (by decide)) fun s₁ ⟨e₁, k₁⟩ => ?_
  have hs₁ := hs.of_keepRegs (Keeps.regs k₁) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (movRcx_ok s₁) fun s₂ ⟨e₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs (Keeps.regs k₂) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (keepPt_ok hs₂ (decide (wordsVal s.mem base 2368 p521vxc.n ≠ 0)) (by rw [e₂, e₁, mask_decide]) (x := 1072) (y := 1144) (z := 1216) (by omega)
    (by omega) (by omega) (by omega)) fun s₃ ⟨x₃, y₃, z₃, k₃, U₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (loadRcx_ok hs₃ (d := 3240) (by omega)) fun s₄ ⟨e₄, k₄⟩ => ?_
  have hs₄ := hs₃.of_keepRegs (Keeps.regs k₄) (by decide)
  have m₃ : word s₃.mem base 3240 = word s.mem base 3240 := by
    rw [U₃.word (by decide) (by omega), k₂.2.1, k₁.2.1]
  rw [WP.block_append_iff]
  refine WP.mono (keepPt_ok hs₄ (decide (v ≠ 0)) (by rw [e₄, m₃, hm, mask_decide]) (x := 1360) (y := 1432)
    (z := 1504) (by omega) (by omega) (by omega) (by omega)) fun s₅ ⟨x₅, y₅, z₅, k₅, U₅⟩ => ?_
  have hs₅ := hs₄.of_keepRegs k₅ (by decide)
  have hb : p521vxc.mont p521vxc.C.b < 2 ^ (64 * p521vxc.n) :=
    Nat.lt_trans (Nat.mod_lt _ (by have := hc.p_odd; omega)) hc.p_lt
  refine WP.mono (setConst_ok hs₅ (n := p521vxc.n) (o := 2224) (by decide) hb) fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  have U₆ := O₆.unch
  have M₂ : s₂.mem = s.mem := k₂.2.1.trans k₁.2.1
  have M₄ : s₄.mem = s₃.mem := k₄.2.1
  have w₃ : ∀ d, d + 72 ≤ wide → (d + 72 ≤ 1072 ∨ 1288 ≤ d) → wordsVal s₃.mem base d 9 = wordsVal s.mem base d 9 :=
    fun d h1 h2 => by
      rw [U₃.wordsVal (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> omega) (by omega), M₂]
  have w₆ : ∀ d, d + 72 ≤ wide → (d + 72 ≤ 1360 ∨ 1576 ≤ d) → (d + 72 ≤ 2224 ∨ 2296 ≤ d) →
      wordsVal s₆.mem base d 9 = wordsVal s₄.mem base d 9 := fun d h1 h2 h3 => by
    rw [U₆.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega) (by omega),
      U₅.wordsVal (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> omega) (by omega)]
  refine ⟨hs₅.of_keepRegs k₆ (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e₆⟩
  · exact (((((Keeps.regs k₁).mono (by decide)).trans ((Keeps.regs k₂).mono (by decide))).trans (k₃.mono (by decide))).trans
      ((Keeps.regs k₄).mono (by decide))).trans ((k₅.mono (by decide)).trans (k₆.mono (by decide)))
  · have V₁ : Unch base [] s.mem s₂.mem := fun _ _ => by rw [M₂]
    have V₄ : Unch base [] s₃.mem s₄.mem := fun _ _ => by rw [M₄]
    exact ((((V₁.trans U₃).trans V₄).trans U₅).trans U₆).mono (by decide)
  · rw [w₆ 1072 (by omega) (by omega) (by omega), M₄, x₃, M₂]
  · rw [w₆ 1144 (by omega) (by omega) (by omega), M₄, y₃, M₂]
  · rw [w₆ 1216 (by omega) (by omega) (by omega), M₄, z₃, M₂]
  · rw [U₆.wordsVal (by decide) (by omega), x₅, M₄, w₃ 1360 (by omega) (by omega), w₃ 280 (by omega) (by omega)]
  · rw [U₆.wordsVal (by decide) (by omega), y₅, M₄, w₃ 1432 (by omega) (by omega), w₃ 424 (by omega) (by omega)]
  · rw [U₆.wordsVal (by decide) (by omega), z₅, M₄, w₃ 1504 (by omega) (by omega), w₃ 280 (by omega) (by omega)]

/-- The slots of the addition and of the conversion to Jacobian coordinates. -/
abbrev combSl : List Nat := [AP, PT, T0, T1, T2, T3, T4, T5, RX, RY, RZ, DY, DZ, TX, D, U, V]

abbrev SlC : Nat → Prop := (· ∈ combSl.map p521vxc.sl)

/-- `D = R + T` by the complete addition (`rcb3`, `a = -3`), `T` at `DY`, `DZ`, `TX`, the sum at `D`, `U`, `V`. -/
theorem addStage_ok (hc : BaseCfgOk p521vxc) (hC : Weierstrass.Law p521vxc.C) (ha : Weierstrass.AM3 p521vxc.C)
    {z : State} {base : Addr} {g : Reg → BitVec 64} (hs : Scr z base wide) (F : Fixed p521vxc base g z.mem)
    (hb : wordsVal z.mem base 2224 p521vxc.n = p521vxc.mont p521vxc.C.b)
    (hlt : ∀ i ∈ [RX, RY, RZ, DY, DZ, TX], sv p521vxc base z i < p521vxc.C.p) {A B : Point p521vxc.C}
    (hA : onCurve p521vxc.C A = true) (hB : onCurve p521vxc.C B = true)
    (hR : Rep p521vxc.C (tmv p521vxc.C p521vxc.n base z (p521vxc.sl RX))
      (tmv p521vxc.C p521vxc.n base z (p521vxc.sl RY)) (tmv p521vxc.C p521vxc.n base z (p521vxc.sl RZ)) A)
    (hT : Rep p521vxc.C (tmv p521vxc.C p521vxc.n base z (p521vxc.sl DY))
      (tmv p521vxc.C p521vxc.n base z (p521vxc.sl DZ)) (tmv p521vxc.C p521vxc.n base z (p521vxc.sl TX)) B) :
    WP isa (fprogB p521vxc.MP' (rcb3 comb521S comb521R comb521T comb521D)).inline z fun t =>
      ProgKeep p521vxc.MP' base (rcbW comb521S comb521D) z t ∧
      Inv p521vxc.MP' base wide p521vxc.C.p SlC ([D, U, V].map p521vxc.sl) (tmv p521vxc.C p521vxc.MP'.n base t) t ∧
      Rep p521vxc.C (tmv p521vxc.C p521vxc.n base t (p521vxc.sl D))
        (tmv p521vxc.C p521vxc.n base t (p521vxc.sl U)) (tmv p521vxc.C p521vxc.n base t (p521vxc.sl V))
        (Spec.Weierstrass.add A B) := by
  have hp0 : 0 < p521vxc.C.p := by have := hc.p_odd; omega
  have hMn : p521vxc.MP'.n = p521vxc.n := rfl
  obtain hL : Lay p521vxc.MP' wide SlC := lay_mapW hc rfl rfl rfl (by decide)
  obtain I : Inv p521vxc.MP' base wide p521vxc.C.p SlC (rcbR comb521S comb521R comb521T)
      (tmv p521vxc.C p521vxc.MP'.n base z) z := by
    refine ⟨hs, modPW_of hc F.mp, by decide, fun x hx => ?_, fun _ _ => rfl⟩
    rw [hMn]
    simp only [rcbR, comb521S, comb521R, comb521T, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [F.ap]; exact Nat.mod_lt _ hp0
    · exact hb ▸ Nat.mod_lt _ hp0
    all_goals exact hlt _ (by decide)
  rw [← hMn] at hR hT
  refine WP.mono (rcb3_ok hL (unitMod_pow_two hc.p_odd _) ⟨by decide, by decide⟩ (by decide) I (fun _ h => h))
    fun t ⟨P, I', e⟩ => ?_
  have tb : tmv p521vxc.C p521vxc.MP'.n base z comb521S.b3 = Fin.ofNat p521vxc.C.p p521vxc.C.b := by
    show toM _ _ (wordsVal z.mem base 2224 p521vxc.MP'.n) = _
    rw [hMn, hb]; exact toM_cmont hc _
  rw [tb] at e
  have r := hC.add3 ha hA hB hR hT e.symm
  have sub : ∀ x ∈ [D, U, V].map p521vxc.sl, x ∈ [comb521D.x, comb521D.y, comb521D.z] ++
      rcbR comb521S comb521R comb521T := by
    decide
  refine ⟨P, ⟨I'.scr, I'.mod, fun x hx => I'.sl x (sub x hx), fun x hx => I'.lt x (sub x hx), fun _ _ => rfl⟩, ?_⟩
  rw [← I'.val comb521D.x (by decide), ← I'.val comb521D.y (by decide), ← I'.val comb521D.z (by decide), hMn] at r
  exact r

theorem combJac_run (e : Nat → Fe p521vxc.C) :
    runOps comb521Jac e (p521vxc.sl RX) = e (p521vxc.sl D) * e (p521vxc.sl V) ∧
    runOps comb521Jac e (p521vxc.sl RY) = e (p521vxc.sl U) * (e (p521vxc.sl V) * e (p521vxc.sl V)) := by
  simp only [comb521Jac, comb521D, runOps_cons, runOps_nil, FOp.run, Fun.update_apply]
  simp only [show p521vxc.sl RX = 1072 from rfl, show p521vxc.sl RY = 1144 from rfl, show p521vxc.sl D = 2368 from rfl,
    show p521vxc.sl U = 2512 from rfl, show p521vxc.sl V = 2584 from rfl, show p521vxc.sl T0 = 1720 from rfl]
  simp

abbrev jacW : List (Nat × Nat) := [(1072, 72), (1720, 72), (1144, 72), (4024, 72), (1216, 72), (2296, 72)]

theorem jacTail_eq : copy p521vxc.n (p521vxc.sl RZ) comb521D.z ++ copy p521vxc.n (p521vxc.sl K)
    VG.Impl.Ecdsa.Verify.X86_64.rAt521 = copy 9 1216 2584 ++ copy 9 2296 1576 :=
  rfl

/-- `R = (X Z, Y Z², Z)` from `D = (X : Y : Z)` (at `D`, `U`, `V`), then `r` back at `K`. -/
theorem jacStage_ok (hc : BaseCfgOk p521vxc) (hC : Weierstrass.Law p521vxc.C) {t : State} {base : Addr}
    (I : Inv p521vxc.MP' base wide p521vxc.C.p SlC ([D, U, V].map p521vxc.sl) (tmv p521vxc.C p521vxc.MP'.n base t) t)
    {P : Point p521vxc.C}
    (hP : Rep p521vxc.C (tmv p521vxc.C p521vxc.n base t (p521vxc.sl D))
      (tmv p521vxc.C p521vxc.n base t (p521vxc.sl U)) (tmv p521vxc.C p521vxc.n base t (p521vxc.sl V)) P) :
    WP isa (.seq (fprogB p521vxc.MP' comb521Jac).inline
      (.block (copy 9 1216 2584 ++ copy 9 2296 1576))) t fun f =>
      Scr f base wide ∧ f.rd = t.rd ∧ f.wr = t.wr ∧ Unch base jacW t.mem f.mem ∧
      InvJ p521vxc.C (tmv p521vxc.C p521vxc.n base f (p521vxc.sl RX))
        (tmv p521vxc.C p521vxc.n base f (p521vxc.sl RY)) (tmv p521vxc.C p521vxc.n base f (p521vxc.sl RZ)) P ∧
      sv p521vxc base f RX < p521vxc.C.p ∧ sv p521vxc base f RZ < p521vxc.C.p ∧
      wordsVal f.mem base 2296 9 = wordsVal t.mem base 1576 9 := by
  have hs := I.scr
  have hn := hs.nowrap
  have hsz : wide = 8192 := rfl
  have hMn : p521vxc.MP'.n = p521vxc.n := rfl
  obtain hL : Lay p521vxc.MP' wide SlC := lay_mapW hc rfl rfl rfl (by decide)
  refine WP.seq (WP.mono (fprogB_ok hL (unitMod_pow_two hc.p_odd _) comb521Jac I (by decide) (by decide))
    fun t₁ ⟨P₁, I₁⟩ => ?_)
  have hs₁ := P₁.scr hs
  have U₁ := P₁.unch
  rw [WP.block_append_iff]
  refine WP.mono (copyU_ok 9 hs₁ (o := 1216) (a := 2584) (by omega) (by omega) (by omega)) fun t₂ ⟨e₂, k₂, U₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (copyU_ok 9 hs₂ (o := 2296) (a := 1576) (by omega) (by omega) (by omega)) fun f ⟨e₃, k₃, U₃⟩ => ?_
  have k := k₂.trans k₃
  have run := combJac_run (tmv p521vxc.C p521vxc.MP'.n base t)
  have vx := I₁.val (p521vxc.sl RX) (by decide)
  have vy := I₁.val (p521vxc.sl RY) (by decide)
  rw [run.1] at vx
  rw [run.2] at vy
  have xf : wordsVal f.mem base 1072 9 = wordsVal t₁.mem base 1072 9 :=
    (U₂.trans U₃).wordsVal (by decide) (by omega)
  have yf : wordsVal f.mem base 1144 9 = wordsVal t₁.mem base 1144 9 :=
    (U₂.trans U₃).wordsVal (by decide) (by omega)
  have zf : wordsVal f.mem base 1216 9 = wordsVal t.mem base 2584 9 := by
    rw [U₃.wordsVal (by decide) (by omega), e₂]
    exact U₁.wordsVal (by decide) (by omega)
  have j := InvJ.of_rep hC hP
  refine ⟨hs₂.of_keepRegs k₃ (by decide), k.rd.trans P₁.rd, k.wr.trans P₁.wr,
    ((U₁.trans U₂).trans U₃).mono (by decide), ?_, ?_, ?_, ?_⟩
  · show InvJ _ (toM _ _ (wordsVal f.mem base 1072 9)) (toM _ _ (wordsVal f.mem base 1144 9))
      (toM _ _ (wordsVal f.mem base 1216 9)) P
    rw [xf, yf, zf]
    rw [hMn] at vx vy
    rw [show (1072 : Nat) = p521vxc.sl RX from rfl, show (1144 : Nat) = p521vxc.sl RY from rfl,
      show (9 : Nat) = p521vxc.n from rfl, vx, vy]
    exact j
  · show wordsVal f.mem base 1072 9 < _
    rw [xf]; exact I₁.lt (p521vxc.sl RX) (by decide)
  · show wordsVal f.mem base 1216 9 < _
    rw [zf]; exact I.lt (p521vxc.sl V) (by decide)
  · rw [e₃]
    exact (U₁.trans U₂).wordsVal (by decide) (by omega)

/-- The points' code with its calls inlined. -/
def pointsC : Prog isa :=
  .seq (.block comb521Pre) <| .seq mulQC.inline <| .seq (.block comb521Mid) <| .seq mulBaseP521Ifma.inlineAll <|
  .seq (.block comb521Zero) <| .seq (fprogB p521vxc.MP' (rcb3 comb521S comb521R comb521T comb521D)).inline <|
  .seq (fprogB p521vxc.MP' comb521Jac).inline (.block (copy 9 1216 2584 ++ copy 9 2296 1576))

/-- `R = [u]G + [v]Q` (Jacobian) and `r` back at `K`, from the verifier's scalars. -/
theorem pointsC_ok (hI : InvSounds) (hII : InvSoundsI) (hc : BaseCfgOk p521vxc)
    (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hK : Weierstrass.KilledByN Spec.P521.curve) (ha : Weierstrass.AM3 p521vxc.C)
    {s₀ s : State} {g : Reg → BitVec 64} (h : Mid p521vxc s₀ (s₀.gpr .rcx) g s) (hZ : Scr s (s₀.gpr .rcx) 24576)
    (hG : ConstsG (s₀.gpr .rcx) s)
    (hTb : ∀ w : State, w.rd = s.rd → w.syms = s.syms → Unch (s₀.gpr .rcx) [(0, 24576)] s.mem w.mem →
      TblMem w (w.syms "VG_P521_HCOMB64") (p521xs.combWords p521h.d) ∧
        (∀ i < (p521xs.combWords p521h.d).length, ∀ b < 8,
        wide ≤ ofs (s₀.gpr .rcx) (w.syms "VG_P521_HCOMB64" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) ∧
        Far24 (s₀.gpr .rcx) (w.syms "VG_P521_HCOMB64") 101376)
    {Q : Point p521vxc.C} (hQ : onCurve p521vxc.C Q = true)
    (hq : Rep p521vxc.C (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) s (p521vxc.sl PX))
      (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) s (p521vxc.sl PY))
      (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) s (p521vxc.sl ONEP)) Q) :
    WP isa pointsC s (JointPointsPost p521vxc s₀ s g Q) := by
  have hn := h.scr.nowrap
  have hsz : wide = 8192 := rfl
  have h9 : p521vxc.n = 9 := rfl
  have hC : Weierstrass.Law p521vxc.C := hL
  have hp0 : 0 < p521vxc.C.p := by have := hc.p_odd; omega
  unfold pointsC
  refine WP.assoc (WP.seq (WP.mono (stageA_ok hI hII hc hL hO hK h hZ hG hQ hq)
    fun t ⟨hst, rdt, wrt, syt, Ft, Ut, dt, rt, mt, qt, xt, yt, zt⟩ => ?_))
  refine WP.assoc (WP.seq (WP.mono (stageB_ok hI hII hc hL hTb hst (hZ.regrow hst wrt) rdt syt Ft Ut)
    fun w ⟨hsw, rdw, wrw, syw, Fw, Uw, tx, ty, tz, gw, rxw, ryw, rzw⟩ => ?_))
  have mw : word w.mem (s₀.gpr .rcx) 3240 = mask (sv p521vxc (s₀.gpr .rcx) s V ≠ 0) :=
    (Uw.word (by decide) (by omega)).trans mt
  refine WP.seq (WP.mono (combZero_ok hc hsw mw) fun z ⟨hsz', kz, Uz, zx, zy, zz, zt1, zt2, zt3, zb⟩ => ?_)
  have du : wordsVal w.mem (s₀.gpr .rcx) 2368 p521vxc.n = sv p521vxc (s₀.gpr .rcx) s U :=
    (Uw.wordsVal (by decide) (by omega)).trans dt
  rw [du] at zx zy zz
  rw [dt] at gw
  have Fz : Fixed p521vxc (s₀.gpr .rcx) g z.mem := Fw.unch hc.n10 hn (by unfold FixedOk; decide) Uz
  have w0 : wordsVal w.mem (s₀.gpr .rcx) 280 9 = 0 := Fw.zero
  have o1 := (consts_tmv hc Fw).2.2
  have hRz : Rep p521vxc.C (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) z (p521vxc.sl RX))
      (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) z (p521vxc.sl RY))
      (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) z (p521vxc.sl RZ)) (mul (sv p521vxc (s₀.gpr .rcx) s U) (G p521vxc.C)) := by
    refine rep_kept hC h.u_lt gw ?_ ?_ ?_
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 1072 9) = _
      rw [zx, toM_ite, w0, toM_zero]; rfl
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 1144 9) = _
      rw [zy, toM_ite]; rw [← o1]; rfl
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 1216 9) = _
      rw [zz, toM_ite, w0, toM_zero]; rfl
  have hTz : Rep p521vxc.C (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) z (p521vxc.sl DY))
      (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) z (p521vxc.sl DZ))
      (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) z (p521vxc.sl TX)) (mul (sv p521vxc (s₀.gpr .rcx) s V) Q) := by
    refine rep_kept hC h.v_lt (fun h1 h2 => qt h1 h2) ?_ ?_ ?_
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 1360 9) = _
      rw [zt1, toM_ite, tx, w0, toM_zero]; rfl
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 1432 9) = _
      rw [zt2, toM_ite, ty]; rw [← o1]; rfl
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 1504 9) = _
      rw [zt3, toM_ite, tz, w0, toM_zero]; rfl
  have onep : wordsVal w.mem (s₀.gpr .rcx) 424 9 < p521vxc.C.p := by
    show wordsVal w.mem (s₀.gpr .rcx) (p521vxc.sl ONEP) p521vxc.n < _
    rw [Fw.onep]; exact Nat.mod_lt _ hp0
  have hlt : ∀ i ∈ [RX, RY, RZ, DY, DZ, TX], sv p521vxc (s₀.gpr .rcx) z i < p521vxc.C.p := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · show wordsVal z.mem _ 1072 9 < _
      rw [zx]; exact ite_lt (fun _ => rxw) (fun _ => w0 ▸ hp0)
    · show wordsVal z.mem _ 1144 9 < _
      rw [zy]; exact ite_lt (fun _ => ryw) (fun _ => onep)
    · show wordsVal z.mem _ 1216 9 < _
      rw [zz]; exact ite_lt (fun _ => rzw) (fun _ => w0 ▸ hp0)
    · show wordsVal z.mem _ 1360 9 < _
      rw [zt1, tx]; exact ite_lt (fun _ => xt) (fun _ => w0 ▸ hp0)
    · show wordsVal z.mem _ 1432 9 < _
      rw [zt2, ty]; exact ite_lt (fun _ => yt) (fun _ => onep)
    · show wordsVal z.mem _ 1504 9 < _
      rw [zt3, tz]; exact ite_lt (fun _ => zt) (fun _ => w0 ▸ hp0)
  refine WP.seq (WP.mono (addStage_ok hc hC ha hsz' Fz zb hlt (hC.onCurve_mul hc.onG _) (hC.onCurve_mul hQ _) hRz hTz)
    fun d ⟨Pd, Id, repd⟩ => ?_)
  refine WP.mono (jacStage_ok hc hC Id repd) fun f ⟨hsf, rdf, wrf, Uf, invf, xlt, zlt, k1⟩ => ?_
  have Ud := Pd.unch
  have Ff : Fixed p521vxc (s₀.gpr .rcx) g f.mem :=
    (Fz.unch hc.n10 hn (by unfold FixedOk; decide) Ud).unch hc.n10 hn (by unfold FixedOk; decide) Uf
  have kf : sv p521vxc (s₀.gpr .rcx) f K = sigR p521vxc s₀ := by
    rw [← h.k]
    show wordsVal f.mem _ 2296 9 = _
    rw [k1, Ud.wordsVal (by decide) (by omega), Uz.wordsVal (by decide) (by omega),
      Uw.wordsVal (by decide) (by omega), rt]
  have ff : word f.mem (s₀.gpr .rcx) (p521vxc.sl FLAG) = word s.mem (s₀.gpr .rcx) (p521vxc.sl FLAG) := by
    show word f.mem _ 3232 = word s.mem _ 3232
    rw [Uf.word (by decide) (by omega), Ud.word (by decide) (by omega), Uz.word (by decide) (by omega),
      Uw.word (by decide) (by omega), Ut.word (by decide) (by omega)]
  exact ⟨⟨hsf, Ff, kf, ff.trans h.flag, xlt, zlt⟩, invf⟩

end VG.Proof.Ecdsa.Verify.X86_64.P521.Comb
