module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64.Ifma
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Flags
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Scalars
public import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Comb
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedIfma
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
# P-384 verification on x86-64 with AVX512_IFMA: the points by the comb and `vg_p384_mul_base_ifma`

`points384Comb` computes `R = [u]G + [v]Q`: `[v]Q` by ECDH's comb, `[u]G` by `vg_p384_mul_base_ifma`, each
projective, a scalar of zero giving `O` by masks (`Cfg.nonzero`), their sum by the complete addition (`rcb3`),
then in Jacobian coordinates. The steps around the two multiplications are here, each on the working space's
offsets.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P384.Comb

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Ecdsa.Verify.X86_64 (p384vxc combPre)
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.Mont.X86_64 (Keeps.regs)
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdh.X86_64 Spec.Weierstrass
open VG.Proof.Ecdsa.Verify.X86_64 (Mid JointPointsPost ProjectiveInput consts_tmv)
open VG.Proof.Ecdh.X86_64.P384 (mulQC mulQCP_ok ConstsG)
open VG.Impl.Ecdh.X86_64 (p384xi PX PY)
open VG.Impl.Ecdsa.Verify.X86_64 (U V)
open VG.Proof.Fe48.X86_64.P384EcdhWin (combV)
open VG.Proof.Ecdsa.X86_64.P384 (mulBaseIfma_ok mbW8 p384x8W)
open VG.Impl.Ecdsa.Verify.X86_64 (combMid combZero keepSel combR combT combD combS combJac)
open VG.Impl.Weierstrass (rcb3)

/-- `copy_ok`, its frame as `Unch`. -/
theorem copyU_ok {s : State} {base : Addr} {size : Nat} (n : Nat) {o a : Nat} (hs : Scr s base size)
    (ho : o + 8 * n ≤ size) (ha : a + 8 * n ≤ size) (hsep : o ≤ a ∨ a + 8 * n ≤ o) :
    WP isa (.block (copy n o a)) s fun t =>
      wordsVal t.mem base o n = wordsVal s.mem base a n ∧ KeepRegs [.rax] s t ∧ Unch base [(o, 8 * n)] s.mem t.mem :=
  WP.mono (copy_ok n hs ho ha hsep) fun _ ⟨e, k, O⟩ => ⟨e, k, O.unch⟩

theorem and_one_setWidth (w : BitVec 64) :
    (w &&& 1).setWidth 8 = if w.toNat.testBit 0 then 1 else 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, Nat.testBit_zero]
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one w.toNat with h | h
  · simp only [h, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h, decide_true, ↓reduceIte]; rfl

theorem testBit0_wordsVal (m : Mem) (base : Addr) (a n : Nat) :
    (wordsVal m base a (n + 1)).testBit 0 = (word m base a).toNat.testBit 0 := by
  simp only [wordsVal, Nat.testBit_zero]
  have : ((word m base a).toNat + 2 ^ 64 * wordsVal m base (a + 8) n) % 2 = (word m base a).toNat % 2 := by
    omega
  rw [this]

theorem byte_writeW_self (m : Mem) (a : Addr) (v : BitVec 8) : m.writeW a v a = v := by
  simp only [Mem.writeW, Mem.write, BitVec.sub_self, BitVec.toNat_zero, Nat.mul_zero,
    show 0 < 8 / 8 from by decide, ↓reduceIte]
  ext i hi
  simp

theorem writeW_byte_unch (m : Mem) (base : Addr) {d : Nat} (v : BitVec 8) (h : d + 1 ≤ 2 ^ 64) :
    Unch base [(d, 1)] m (m.writeW (off base d) v) := by
  refine Outside.unch fun x hx => ?_
  simp only [Mem.writeW]
  apply Mem.write_apply
  rw [Offset.lt_iff x base (by omega_using [h])]
  simp only [ofs] at hx
  omega_using [hx]

/-- `v`'s low bit, as the byte the comb's sign fix reads (`bitsAt 6 0`). -/
theorem bit0_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {k b : Nat} (hk : k + 8 ≤ size)
    (hb : b + 1 ≤ size) :
    WP isa (.block [.mov .rax (.mem (sc k)), .alu .and .rax (.imm 1), .store8 (sc b) .rax]) s fun t =>
      t.mem (off base b) = (if (word s.mem base k).toNat.testBit 0 then 1 else 0) ∧ KeepRegs [.rax] s t ∧
        Unch base [(b, 1)] s.mem t.mem := by
  have hn := hs.nowrap
  have hw : InRegions s.wr (off base b) 1 := ⟨_, hs.wr, hs.contains hb (by decide)⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.map_some,
    Option.bind_some, State.load64, State.store8, ea_sc, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags,
    RegUpd.mem_arithFlags, reduceCtorEq, ite_true, ite_false, hs.rdi,
    ld_sc hs (d := k) hk, hw, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, ?_, ?_⟩, writeW_byte_unch _ _ _ (by omega)⟩
  · rw [byte_writeW_self]
    exact and_one_setWidth _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
  · rfl
  · rfl

theorem writeW_word_unch (m : Mem) (base : Addr) {d : Nat} (v : BitVec 64) (h : d + 8 ≤ 2 ^ 64) :
    Unch base [(d, 8)] m (m.writeW (off base d) v) := by
  refine Outside.unch fun x hx => ?_
  simp only [Mem.writeW]
  apply Mem.write_apply
  rw [Offset.lt_iff x base (by omega_using [h])]
  simp only [ofs] at hx
  omega_using [hx]

/-- A store of any register, its frame as `Unch`. -/
theorem storeU_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (r : Reg) {d : Nat}
    (hd : d + 8 ≤ size) :
    WP isa (.block [.store (sc d) r]) s fun t =>
      word t.mem base d = s.gpr r ∧ KeepRegs [] s t ∧ Unch base [(d, 8)] s.mem t.mem := by
  have hn := hs.nowrap
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, store_sc hs hd, Option.some.injEq,
    exists_eq_left']
  exact ⟨Mem.readW_writeW_self64 _ _ _, ⟨fun _ _ => rfl, rfl, rfl⟩, writeW_word_unch _ _ _ (by omega)⟩

/-- What `combPre` changes. -/
abbrev preW : List (Nat × Nat) := [(1600, 48), (1648, 16), (2184, 32), (1552, 48), (2224, 1), (2216, 8)]

theorem combPre_eq : combPre = copy 6 1600 1696 ++ copy 2 1648 1552 ++ copy 4 2184 1568 ++ copy 6 1552 1744 ++
    ([.mov .rax (.mem (sc 1552)), .alu .and .rax (.imm 1), .store8 (sc 2224) .rax] : List Instr) ++
    p384vxc.nonzero 1744 ++ ([.store (sc 2216) .rdx] : List Instr) := rfl

/-- `combPre`: `u` into `D`, `r` into `rLo`/`rHi`, `v` into `K`, `v`'s low bit and mask. -/
theorem combPre_ok {s : State} {base : Addr} (hs : Scr s base size) :
    WP isa (.block combPre) s fun t => Scr t base size ∧ KeepRegs [.rax, .rcx, .rdx] s t ∧
      Unch base preW s.mem t.mem ∧
      wordsVal t.mem base 1600 6 = wordsVal s.mem base 1696 6 ∧
      wordsVal t.mem base 1648 2 = wordsVal s.mem base 1552 2 ∧
      wordsVal t.mem base 2184 4 = wordsVal s.mem base 1568 4 ∧
      wordsVal t.mem base 1552 6 = wordsVal s.mem base 1744 6 ∧
      t.mem (off base 2224) = (if (wordsVal s.mem base 1744 6).testBit 0 then 1 else 0) ∧
      word t.mem base 2216 = mask (wordsVal s.mem base 1744 6 ≠ 0) := by
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  rw [combPre_eq]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (copyU_ok 6 hs (o := 1600) (a := 1696) (by omega) (by omega) (by omega)) fun s₁ ⟨e₁, k₁, U₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copyU_ok 2 hs₁ (o := 1648) (a := 1552) (by omega) (by omega) (by omega)) fun s₂ ⟨e₂, k₂, U₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copyU_ok 4 hs₂ (o := 2184) (a := 1568) (by omega) (by omega) (by omega)) fun s₃ ⟨e₃, k₃, U₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copyU_ok 6 hs₃ (o := 1552) (a := 1744) (by omega) (by omega) (by omega)) fun s₄ ⟨e₄, k₄, U₄⟩ => ?_
  have hs₄ := hs₃.of_keepRegs k₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (bit0_ok hs₄ (k := 1552) (b := 2224) (by omega) (by omega)) fun s₅ ⟨e₅, k₅, U₅⟩ => ?_
  have hs₅ := hs₄.of_keepRegs k₅ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (nonzero_ok p384vxc hs₅ (a := 1744) (by decide) (by decide)) fun s₆ ⟨e₆, k₆⟩ => ?_
  have hs₆ := hs₅.of_keepRegs (Keeps.regs k₆) (by decide)
  have U₆ : Unch base [] s₅.mem s₆.mem := fun _ _ => by rw [k₆.2.1]
  refine WP.mono (storeU_ok hs₆ .rdx (d := 2216) (by omega)) fun s₇ ⟨e₇, k₇, U₇⟩ => ?_
  have k : KeepRegs [.rax, .rcx, .rdx] s s₇ :=
    ((((((k₁.trans k₂).trans k₃).trans k₄).trans k₅).mono (by decide)).trans ((Keeps.regs k₆).mono (by decide))).trans
      (k₇.mono (by decide))
  have V₁ := (((((U₂.trans U₃).trans U₄).trans U₅).trans U₆).trans U₇)
  have V₂ := ((((U₃.trans U₄).trans U₅).trans U₆).trans U₇)
  have V₃ := (((U₄.trans U₅).trans U₆).trans U₇)
  have V₄ := ((U₅.trans U₆).trans U₇)
  have v₃ : wordsVal s₃.mem base 1744 6 = wordsVal s.mem base 1744 6 :=
    (((U₁.trans U₂).trans U₃).wordsVal (by decide) (by omega))
  have v₅ : wordsVal s₅.mem base 1744 6 = wordsVal s.mem base 1744 6 :=
    (((U₄.trans U₅).wordsVal (by decide) (by omega))).trans v₃
  refine ⟨hs₆.of_keepRegs k₇ (by decide), k, ((((((U₁.trans U₂).trans U₃).trans U₄).trans U₅).trans U₆).trans U₇).mono (by decide),
    (V₁.wordsVal (by decide) (by omega)).trans e₁,
    (V₂.wordsVal (by decide) (by omega)).trans (e₂.trans ((U₁.wordsVal (by decide) (by omega)))),
    (V₃.wordsVal (by decide) (by omega)).trans (e₃.trans (((U₁.trans U₂).wordsVal (by decide) (by omega)))),
    (V₄.wordsVal (by decide) (by omega)).trans (e₄.trans v₃), ?_, ?_⟩
  · rw [(U₆.trans U₇).byte (by decide) (by omega), e₅, ← testBit0_wordsVal s₄.mem base 1552 5, e₄, v₃]
  · rw [e₇, e₆, show p384vxc.n = 6 from rfl, v₅]

theorem Fixed.cfg {c c' : Cfg} (hn : c.n = c'.n) (hC : c.C = c'.C) {base : Addr} {g : Reg → BitVec 64} {m : Mem}
    (h : Fixed c base g m) : Fixed c' base g m := by
  have hsl : c.sl = c'.sl := by funext i; unfold Cfg.sl; rw [hn]
  have hm : c.mont = c'.mont := by funext x; unfold Cfg.mont Cfg.R; rw [hn, hC]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  rw [hsl, hn] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  rw [hC] at a1 a2 a5 a10 a11
  rw [hm, hC] at a6 a7 a8 a9
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

/-- What the setup and the comb change. -/
abbrev combAW : List (Nat × Nat) := preW ++ (mulQJW p384xi ++ combV)

/-- The setup and the comb: `u`, `r` and `v`'s mask kept, `[v]Q` at `R` (projective). -/
theorem stageA_ok (hcI : CfgOk p384xi) (hc : BaseCfgOk p384vxc) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve)
    {s₀ s : State} {base : Addr} {g : Reg → BitVec 64} (h : Mid p384vxc s₀ base g s) (hG : ConstsG base s)
    {Q : Point p384vxc.C} (hQ : onCurve p384vxc.C Q = true)
    (hq : Rep p384vxc.C (tmv p384vxc.C p384vxc.n base s (p384vxc.sl PX))
      (tmv p384vxc.C p384vxc.n base s (p384vxc.sl PY)) (tmv p384vxc.C p384vxc.n base s (p384vxc.sl ONEP)) Q) :
    WP isa (.seq (.block combPre) mulQC.inline) s fun t =>
      Scr t base size ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms ∧ Fixed p384vxc base g t.mem ∧
      Unch base combAW s.mem t.mem ∧
      sv p384vxc base t D = sv p384vxc base s U ∧
      wordsVal t.mem base 1648 2 = wordsVal s.mem base 1552 2 ∧
      wordsVal t.mem base 2184 4 = wordsVal s.mem base 1568 4 ∧
      word t.mem base 2216 = mask (sv p384vxc base s V ≠ 0) ∧
      (1 ≤ sv p384vxc base s V → sv p384vxc base s V < p384vxc.C.n →
        Rep p384vxc.C (tmv p384vxc.C p384vxc.n base t (p384vxc.sl RX))
          (tmv p384vxc.C p384vxc.n base t (p384vxc.sl RY))
          (tmv p384vxc.C p384vxc.n base t (p384vxc.sl RZ)) (mul (sv p384vxc base s V) Q)) ∧
      sv p384vxc base t RX < p384vxc.C.p ∧ sv p384vxc base t RY < p384vxc.C.p ∧
      sv p384vxc base t RZ < p384vxc.C.p := by
  have hs := h.scr
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  refine WP.seq (WP.mono_syms (combPre_ok hs) fun s₁ ⟨hs₁, k₁, U₁, d₁, lo₁, hi₁, kv₁, b₁, m₁⟩ sy₁ => ?_)
  obtain F₁ : Fixed p384xi base g s₁.mem :=
    Fixed.cfg (c := p384vxc) (c' := p384xi) rfl rfl (h.fixed.unch hc.n10 hn (by unfold FixedOk; decide) U₁)
  have hG₁ : ConstsG base s₁ := hG.keep sy₁ k₁.rd (VG.Proof.Ecdh.X86_64.Unch.beyond U₁ (by decide))
  have px : sv p384vxc base s₁ PX = sv p384vxc base s PX := sv_unch U₁ hc.n10 hn (by decide) (by decide)
  have py : sv p384vxc base s₁ PY = sv p384vxc base s PY := sv_unch U₁ hc.n10 hn (by decide) (by decide)
  have po : sv p384vxc base s₁ ONEP = sv p384vxc base s ONEP := sv_unch U₁ hc.n10 hn (by decide) (by decide)
  have hrep : Rep p384vxc.C (tmv p384vxc.C p384vxc.n base s₁ (p384vxc.sl PX))
      (tmv p384vxc.C p384vxc.n base s₁ (p384vxc.sl PY)) (tmv p384vxc.C p384vxc.n base s₁ (p384vxc.sl ONEP)) Q := by
    simp only [tmv] at hq ⊢
    simp only [sv] at px py po
    rw [px, py, po]
    exact hq
  have kv : sv p384vxc base s₁ K = sv p384vxc base s V := kv₁
  have ht : s₁.mem (off base (bitsAt p384vxc.n 0)) = if (sv p384vxc base s₁ K).testBit 0 then 1 else 0 := by
    rw [kv]; exact b₁
  have hpx : sv p384vxc base s₁ PX < p384vxc.C.p := px ▸ h.px_lt
  have hpy : sv p384vxc base s₁ PY < p384vxc.C.p := py ▸ h.py_lt
  have hv8 : sv p384vxc base s₁ K < 2 ^ (8 * p384vxc.C.len) := by
    rw [kv]; exact Nat.lt_of_lt_of_le h.v_lt hc.n_len
  refine WP.mono_syms (mulQCP_ok hcI hL hO hK hs₁ hG₁ F₁ hQ hpx hpy
    (Eq.mp (by kernel_rfl : (Rep p384vxc.C (tmv p384vxc.C p384vxc.n base s₁ (p384vxc.sl PX))
      (tmv p384vxc.C p384vxc.n base s₁ (p384vxc.sl PY)) (tmv p384vxc.C p384vxc.n base s₁ (p384vxc.sl ONEP)) Q) =
      Rep p384xi.C (tmv p384xi.C p384xi.n base s₁ (p384xi.sl PX))
      (tmv p384xi.C p384xi.n base s₁ (p384xi.sl PY)) (tmv p384xi.C p384xi.n base s₁ (p384xi.sl ONEP)) Q) hrep)
    rfl (Eq.mp (by kernel_rfl : (sv p384vxc base s₁ K < 2 ^ (8 * p384vxc.C.len)) =
      (sv p384xi base s₁ K < 2 ^ (8 * p384xi.C.len))) hv8) ht)
    fun t ⟨kt, st, Ft, Ut, qt, xt, yt, zt⟩ syt => ?_
  have kvx : sv p384xi base s₁ K = sv p384vxc base s V := kv
  refine ⟨st, kt.rd.trans k₁.rd, kt.wr.trans k₁.wr, syt.trans sy₁, Fixed.cfg (c := p384xi) (c' := p384vxc) rfl rfl Ft,
    U₁.trans Ut, (sv_unch Ut hc.n10 hn (i := D) (by decide) (by decide)).trans d₁,
    (Ut.wordsVal (by decide) (by omega)).trans lo₁, (Ut.wordsVal (by decide) (by omega)).trans hi₁,
    (Ut.word (by decide) (by omega)).trans m₁, fun h1 h2 => ?_, xt, yt, zt⟩
  have q := qt (kvx ▸ h1) (by rw [kvx]; exact h2)
  rw [kvx] at q
  exact Eq.mp (by kernel_rfl : (Rep p384xi.C (tmv p384xi.C p384xi.n base t (p384xi.sl RX))
      (tmv p384xi.C p384xi.n base t (p384xi.sl RY)) (tmv p384xi.C p384xi.n base t (p384xi.sl RZ))
      (mul (sv p384vxc base s V) Q)) = Rep p384vxc.C (tmv p384vxc.C p384vxc.n base t (p384vxc.sl RX))
      (tmv p384vxc.C p384vxc.n base t (p384vxc.sl RY)) (tmv p384vxc.C p384vxc.n base t (p384vxc.sl RZ))
      (mul (sv p384vxc base s V) Q)) q

abbrev midW : List (Nat × Nat) := [(1024, 48), (1072, 48), (1120, 48), (1552, 48)]

theorem combMid_eq : combMid = copy 6 1024 736 ++ copy 6 1072 784 ++ copy 6 1120 832 ++ copy 6 1552 1600 := rfl

/-- `[v]Q` from `R` to `T`, `u` to `K`, then `vg_p384_mul_base_ifma`: `[u]G` at `R`. -/
theorem stageB_ok (hc : BaseCfgOk p384vxc) (hcS : BaseCfgOk p384xs) (hL : Weierstrass.Law Spec.P384.curve)
    {s t : State} {base : Addr} {g : Reg → BitVec 64}
    (hTb : ∀ w : State, w.rd = s.rd → w.syms = s.syms → Unch base [(0, size)] s.mem w.mem →
      TblMem w (w.syms "VG_P384_HCOMB64") p384x8W ∧ ∀ i < p384x8W.length, ∀ b < 8,
        size ≤ ofs base (w.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hs : Scr t base size) (hrd : t.rd = s.rd) (hsy : t.syms = s.syms) (F : Fixed p384vxc base g t.mem)
    (U : Unch base combAW s.mem t.mem) :
    WP isa (.seq (.block combMid) mulBaseP384Ifma.inline) t fun w =>
      Scr w base size ∧ w.rd = s.rd ∧ w.wr = t.wr ∧ w.syms = s.syms ∧ Fixed p384vxc base g w.mem ∧
      Unch base (midW ++ mbW8) t.mem w.mem ∧
      wordsVal w.mem base 1024 6 = wordsVal t.mem base 736 6 ∧
      wordsVal w.mem base 1072 6 = wordsVal t.mem base 784 6 ∧
      wordsVal w.mem base 1120 6 = wordsVal t.mem base 832 6 ∧
      (0 < sv p384vxc base t D → sv p384vxc base t D < p384vxc.C.n →
        Rep p384vxc.C (tmv p384vxc.C p384vxc.n base w (p384vxc.sl RX))
          (tmv p384vxc.C p384vxc.n base w (p384vxc.sl RY))
          (tmv p384vxc.C p384vxc.n base w (p384vxc.sl RZ)) (mul (sv p384vxc base t D) (G p384vxc.C))) ∧
      sv p384vxc base w RX < p384vxc.C.p ∧ sv p384vxc base w RY < p384vxc.C.p ∧
      sv p384vxc base w RZ < p384vxc.C.p := by
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  rw [combMid_eq]
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyU_ok 6 hs (o := 1024) (a := 736) (by omega) (by omega) (by omega)) fun s₁ ⟨e₁, k₁, U₁⟩ sy₁ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyU_ok 6 hs₁ (o := 1072) (a := 784) (by omega) (by omega) (by omega)) fun s₂ ⟨e₂, k₂, U₂⟩ sy₂ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyU_ok 6 hs₂ (o := 1120) (a := 832) (by omega) (by omega) (by omega)) fun s₃ ⟨e₃, k₃, U₃⟩ sy₃ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono_syms (copyU_ok 6 hs₃ (o := 1552) (a := 1600) (by omega) (by omega) (by omega))
    fun s₄ ⟨e₄, k₄, U₄⟩ sy₄ => ?_
  have hs₄ := hs₃.of_keepRegs k₄ (by decide)
  have k : KeepRegs [.rax] t s₄ := ((k₁.trans k₂).trans k₃).trans k₄
  have V : Unch base midW t.mem s₄.mem := (((U₁.trans U₂).trans U₃).trans U₄).mono (by decide)
  obtain F₄ : Fixed p384vxc base g s₄.mem := F.unch hc.n10 hn (by unfold FixedOk; decide) V
  have hsy₄ : s₄.syms = s.syms := sy₄.trans (sy₃.trans (sy₂.trans (sy₁.trans hsy)))
  obtain ⟨hTM, hout⟩ := hTb s₄ (k.rd.trans hrd) hsy₄ ((U.trans V).cover (by decide))
  have kv : wordsVal s₄.mem base 1552 6 = sv p384vxc base t D :=
    e₄.trans (((U₁.trans U₂).trans U₃).wordsVal (by decide) (by omega))
  refine WP.mono_syms (mulBaseIfma_ok hcS hL hs₄ (Fixed.cfg (c := p384vxc) (c' := p384xs) rfl rfl F₄) hTM hout kv)
    fun w ⟨kw, Uw, Mw, ltw, qw⟩ syw => ?_
  refine ⟨hs₄.of_keepRegs kw (by decide), kw.rd.trans (k.rd.trans hrd), kw.wr.trans k.wr, syw.trans hsy₄,
    F₄.unch hc.n10 hn (by unfold FixedOk; decide) Uw, V.trans Uw,
    (((U₂.trans U₃).trans U₄).trans Uw).wordsVal (by decide) (by omega) |>.trans e₁,
    ((U₃.trans U₄).trans Uw).wordsVal (by decide) (by omega) |>.trans
      (e₂.trans (U₁.wordsVal (by decide) (by omega))),
    (U₄.trans Uw).wordsVal (by decide) (by omega) |>.trans
      (e₃.trans ((U₁.trans U₂).wordsVal (by decide) (by omega))),
    fun h1 h2 => ?_, ltw _ (by decide), ltw _ (by decide), ltw _ (by decide)⟩
  exact Eq.mp (by kernel_rfl : (Rep p384xs.C (tmv p384xs.C p384xs.n base w (p384xs.sl RX))
      (tmv p384xs.C p384xs.n base w (p384xs.sl RY)) (tmv p384xs.C p384xs.n base w (p384xs.sl RZ))
      (mul (sv p384vxc base t D) (G p384xs.C))) = Rep p384vxc.C (tmv p384vxc.C p384vxc.n base w (p384vxc.sl RX))
      (tmv p384vxc.C p384vxc.n base w (p384vxc.sl RY)) (tmv p384vxc.C p384vxc.n base w (p384vxc.sl RZ))
      (mul (sv p384vxc base t D) (G p384vxc.C))) (qw h1 h2)

theorem movRcx_ok (s : State) :
    WP isa (.block [.mov .rcx (.reg .rdx)]) s fun t => t.gpr .rcx = s.gpr .rdx ∧ Keeps [.rcx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some, RegUpd.gpr_setReg,
    Option.some.injEq, exists_eq_left', ite_true]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

theorem loadRcx_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat} (hd : d + 8 ≤ size) :
    WP isa (.block [.mov .rcx (.mem (sc d))]) s fun t => t.gpr .rcx = word s.mem base d ∧ Keeps [.rcx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some, State.load64, ea_sc,
    hs.rdi, ld_sc hs hd, RegUpd.gpr_setReg, Option.some.injEq, exists_eq_left', ite_true]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

theorem mask_decide (b : Prop) [Decidable b] : mask b = if decide b then BitVec.allOnes 64 else 0 := by
  unfold mask; by_cases h : b <;> simp [h]

/-- A point at `x`, `y`, `z` kept where the mask `rcx` is all ones (`c`), else `(Z, O, Z)` from `ZERO` and `ONEP`. -/
theorem keepPt_ok {s : State} {base : Addr} (hs : Scr s base size) (c : Bool)
    (hc : s.gpr .rcx = if c then BitVec.allOnes 64 else 0) {x y z : Nat} (hx : 640 ≤ x) (hy : x + 48 ≤ y)
    (hz : y + 48 ≤ z) (hz' : z + 48 ≤ size) :
    WP isa (.block (sel 6 x 208 x ++ sel 6 y 304 y ++ sel 6 z 208 z)) s fun t =>
      wordsVal t.mem base x 6 = (if c then wordsVal s.mem base x 6 else wordsVal s.mem base 208 6) ∧
      wordsVal t.mem base y 6 = (if c then wordsVal s.mem base y 6 else wordsVal s.mem base 304 6) ∧
      wordsVal t.mem base z 6 = (if c then wordsVal s.mem base z 6 else wordsVal s.mem base 208 6) ∧
      KeepRegs [.rax, .rdx] s t ∧ Unch base [(x, 48), (y, 48), (z, 48)] s.mem t.mem := by
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel_ok c 6 hs hc (o := x) (a := 208) (b := x) (by omega) (by omega) (by omega) (by omega)
    (by omega)) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok c 6 hs₁ (by rw [k₁.gpr _ (by decide), hc]) (o := y) (a := 304) (b := y) (by omega)
    (by omega) (by omega) (by omega) (by omega)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (sel_ok c 6 hs₂ (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), hc]) (o := z) (a := 208)
    (b := z) (by omega) (by omega) (by omega) (by omega) (by omega)) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  have U₁ := O₁.unch; have U₂ := O₂.unch; have U₃ := O₃.unch
  have a₁ : ∀ d, d + 48 ≤ size → (d + 48 ≤ x ∨ x + 48 ≤ d) →
      wordsVal s₁.mem base d 6 = wordsVal s.mem base d 6 := fun d h1 h2 =>
    U₁.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega) (by omega)
  have a₂ : ∀ d, d + 48 ≤ size → (d + 48 ≤ y ∨ y + 48 ≤ d) →
      wordsVal s₂.mem base d 6 = wordsVal s₁.mem base d 6 := fun d h1 h2 =>
    U₂.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega) (by omega)
  have a₃ : ∀ d, d + 48 ≤ size → (d + 48 ≤ z ∨ z + 48 ≤ d) →
      wordsVal s₃.mem base d 6 = wordsVal s₂.mem base d 6 := fun d h1 h2 =>
    U₃.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega) (by omega)
  refine ⟨?_, ?_, ?_, (k₁.trans k₂).trans k₃, ((U₁.trans U₂).trans U₃).mono (by simp)⟩
  · rw [a₃ x (by omega) (by omega), a₂ x (by omega) (by omega), e₁]
  · rw [a₃ y (by omega) (by omega), e₂, a₁ y (by omega) (by omega), a₁ 304 (by omega) (by omega)]
  · rw [e₃, a₂ z (by omega) (by omega), a₁ z (by omega) (by omega), a₂ 208 (by omega) (by omega),
      a₁ 208 (by omega) (by omega)]

theorem combZero_eq : combZero = p384vxc.nonzero 1600 ++ (([.mov .rcx (.reg .rdx)] : List Instr) ++
    ((sel 6 736 208 736 ++ sel 6 784 304 784 ++ sel 6 832 208 832) ++ (([.mov .rcx (.mem (sc 2216))] : List Instr) ++
    ((sel 6 1024 208 1024 ++ sel 6 1072 304 1072 ++ sel 6 1120 208 1120) ++
      setConst p384vxc.n 1504 (p384vxc.mont p384vxc.C.b))))) := by
  simp only [combZero, keepSel, List.append_assoc]; rfl

abbrev zeroW : List (Nat × Nat) := [(736, 48), (784, 48), (832, 48), (1024, 48), (1072, 48), (1120, 48), (1504, 48)]

/-- `combZero`: `R` kept if `u ≠ 0`, `T` if `v ≠ 0`, else `(Z, O, Z)`; `b` (Montgomery) into `PT`. -/
theorem combZero_ok (hc : BaseCfgOk p384vxc) {s : State} {base : Addr} (hs : Scr s base size) {v : Nat}
    (hm : word s.mem base 2216 = mask (v ≠ 0)) :
    WP isa (.block combZero) s fun t =>
      Scr t base size ∧ KeepRegs [.rax, .rcx, .rdx] s t ∧ Unch base zeroW s.mem t.mem ∧
      wordsVal t.mem base 736 6 = (if decide (wordsVal s.mem base 1600 p384vxc.n ≠ 0) then wordsVal s.mem base 736 6
        else wordsVal s.mem base 208 6) ∧
      wordsVal t.mem base 784 6 = (if decide (wordsVal s.mem base 1600 p384vxc.n ≠ 0) then wordsVal s.mem base 784 6
        else wordsVal s.mem base 304 6) ∧
      wordsVal t.mem base 832 6 = (if decide (wordsVal s.mem base 1600 p384vxc.n ≠ 0) then wordsVal s.mem base 832 6
        else wordsVal s.mem base 208 6) ∧
      wordsVal t.mem base 1024 6 = (if decide (v ≠ 0) then wordsVal s.mem base 1024 6 else wordsVal s.mem base 208 6) ∧
      wordsVal t.mem base 1072 6 = (if decide (v ≠ 0) then wordsVal s.mem base 1072 6 else wordsVal s.mem base 304 6) ∧
      wordsVal t.mem base 1120 6 = (if decide (v ≠ 0) then wordsVal s.mem base 1120 6 else wordsVal s.mem base 208 6) ∧
      wordsVal t.mem base 1504 p384vxc.n = p384vxc.mont p384vxc.C.b := by
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  have h6 : p384vxc.n = 6 := rfl
  rw [combZero_eq, WP.block_append_iff]
  refine WP.mono (nonzero_ok p384vxc hs (a := 1600) (by decide) (by decide)) fun s₁ ⟨e₁, k₁⟩ => ?_
  have hs₁ := hs.of_keepRegs (Keeps.regs k₁) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (movRcx_ok s₁) fun s₂ ⟨e₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs (Keeps.regs k₂) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (keepPt_ok hs₂ (decide (wordsVal s.mem base 1600 p384vxc.n ≠ 0)) (by rw [e₂, e₁, mask_decide]) (x := 736) (y := 784) (z := 832) (by omega)
    (by omega) (by omega) (by omega)) fun s₃ ⟨x₃, y₃, z₃, k₃, U₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (loadRcx_ok hs₃ (d := 2216) (by omega)) fun s₄ ⟨e₄, k₄⟩ => ?_
  have hs₄ := hs₃.of_keepRegs (Keeps.regs k₄) (by decide)
  have m₃ : word s₃.mem base 2216 = word s.mem base 2216 := by
    rw [U₃.word (by decide) (by omega), k₂.2.1, k₁.2.1]
  rw [WP.block_append_iff]
  refine WP.mono (keepPt_ok hs₄ (decide (v ≠ 0)) (by rw [e₄, m₃, hm, mask_decide]) (x := 1024) (y := 1072)
    (z := 1120) (by omega) (by omega) (by omega) (by omega)) fun s₅ ⟨x₅, y₅, z₅, k₅, U₅⟩ => ?_
  have hs₅ := hs₄.of_keepRegs k₅ (by decide)
  have hb : p384vxc.mont p384vxc.C.b < 2 ^ (64 * p384vxc.n) :=
    Nat.lt_trans (Nat.mod_lt _ (by have := hc.p_odd; omega)) hc.p_lt
  refine WP.mono (setConst_ok hs₅ (n := p384vxc.n) (o := 1504) (by decide) hb) fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  have U₆ := O₆.unch
  have M₂ : s₂.mem = s.mem := k₂.2.1.trans k₁.2.1
  have M₄ : s₄.mem = s₃.mem := k₄.2.1
  have w₃ : ∀ d, d + 48 ≤ size → (d + 48 ≤ 736 ∨ 880 ≤ d) → wordsVal s₃.mem base d 6 = wordsVal s.mem base d 6 :=
    fun d h1 h2 => by
      rw [U₃.wordsVal (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> omega) (by omega), M₂]
  have w₆ : ∀ d, d + 48 ≤ size → (d + 48 ≤ 1024 ∨ 1168 ≤ d) → (d + 48 ≤ 1504 ∨ 1552 ≤ d) →
      wordsVal s₆.mem base d 6 = wordsVal s₄.mem base d 6 := fun d h1 h2 h3 => by
    rw [U₆.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega) (by omega),
      U₅.wordsVal (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> omega) (by omega)]
  refine ⟨hs₅.of_keepRegs k₆ (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e₆⟩
  · exact (((((Keeps.regs k₁).mono (by decide)).trans ((Keeps.regs k₂).mono (by decide))).trans (k₃.mono (by decide))).trans
      ((Keeps.regs k₄).mono (by decide))).trans ((k₅.mono (by decide)).trans (k₆.mono (by decide)))
  · have V₁ : Unch base [] s.mem s₂.mem := fun _ _ => by rw [M₂]
    have V₄ : Unch base [] s₃.mem s₄.mem := fun _ _ => by rw [M₄]
    exact ((((V₁.trans U₃).trans V₄).trans U₅).trans U₆).mono (by decide)
  · rw [w₆ 736 (by omega) (by omega) (by omega), M₄, x₃, M₂]
  · rw [w₆ 784 (by omega) (by omega) (by omega), M₄, y₃, M₂]
  · rw [w₆ 832 (by omega) (by omega) (by omega), M₄, z₃, M₂]
  · rw [U₆.wordsVal (by decide) (by omega), x₅, M₄, w₃ 1024 (by omega) (by omega), w₃ 208 (by omega) (by omega)]
  · rw [U₆.wordsVal (by decide) (by omega), y₅, M₄, w₃ 1072 (by omega) (by omega), w₃ 304 (by omega) (by omega)]
  · rw [U₆.wordsVal (by decide) (by omega), z₅, M₄, w₃ 1120 (by omega) (by omega), w₃ 208 (by omega) (by omega)]

/-- The slots of the addition and of the conversion to Jacobian coordinates. -/
abbrev combSl : List Nat := [AP, PT, T0, T1, T2, T3, T4, T5, RX, RY, RZ, TX, TY, TZ, DX, DY, DZ]

abbrev SlC : Nat → Prop := (· ∈ combSl.map p384vxc.sl)

/-- `D = R + T` by the complete addition (`rcb3`, `a = -3`). -/
theorem addStage_ok (hc : BaseCfgOk p384vxc) (hC : Weierstrass.Law p384vxc.C) (ha : Weierstrass.AM3 p384vxc.C)
    {z : State} {base : Addr} {g : Reg → BitVec 64} (hs : Scr z base size) (F : Fixed p384vxc base g z.mem)
    (hb : wordsVal z.mem base 1504 p384vxc.n = p384vxc.mont p384vxc.C.b)
    (hlt : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ], sv p384vxc base z i < p384vxc.C.p) {A B : Point p384vxc.C}
    (hA : onCurve p384vxc.C A = true) (hB : onCurve p384vxc.C B = true)
    (hR : Rep p384vxc.C (tmv p384vxc.C p384vxc.n base z (p384vxc.sl RX))
      (tmv p384vxc.C p384vxc.n base z (p384vxc.sl RY)) (tmv p384vxc.C p384vxc.n base z (p384vxc.sl RZ)) A)
    (hT : Rep p384vxc.C (tmv p384vxc.C p384vxc.n base z (p384vxc.sl TX))
      (tmv p384vxc.C p384vxc.n base z (p384vxc.sl TY)) (tmv p384vxc.C p384vxc.n base z (p384vxc.sl TZ)) B) :
    WP isa (fprogB p384vxc.MP' (rcb3 combS combR combT combD)).inline z fun t =>
      ProgKeep p384vxc.MP' base (rcbW combS combD) z t ∧
      Inv p384vxc.MP' base size p384vxc.C.p SlC ([DX, DY, DZ].map p384vxc.sl) (tmv p384vxc.C p384vxc.MP'.n base t) t ∧
      Rep p384vxc.C (tmv p384vxc.C p384vxc.n base t (p384vxc.sl DX))
        (tmv p384vxc.C p384vxc.n base t (p384vxc.sl DY)) (tmv p384vxc.C p384vxc.n base t (p384vxc.sl DZ))
        (Spec.Weierstrass.add A B) := by
  have hp0 : 0 < p384vxc.C.p := by have := hc.p_odd; omega
  have hMn : p384vxc.MP'.n = p384vxc.n := rfl
  obtain hL : Lay p384vxc.MP' size SlC := lay_map hc rfl rfl rfl (by decide)
  obtain I : Inv p384vxc.MP' base size p384vxc.C.p SlC (rcbR combS combR combT)
      (tmv p384vxc.C p384vxc.MP'.n base z) z := by
    refine ⟨hs, modP_of hc F.mp, by decide, fun x hx => ?_, fun _ _ => rfl⟩
    rw [hMn]
    simp only [rcbR, combS, combR, combT, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [F.ap]; exact Nat.mod_lt _ hp0
    · exact hb ▸ Nat.mod_lt _ hp0
    all_goals exact hlt _ (by decide)
  rw [← hMn] at hR hT
  refine WP.mono (rcb3_ok hL (unitMod_pow_two hc.p_odd _) ⟨by decide, by decide⟩ (by decide) I (fun _ h => h))
    fun t ⟨P, I', e⟩ => ?_
  have tb : tmv p384vxc.C p384vxc.MP'.n base z combS.b3 = Fin.ofNat p384vxc.C.p p384vxc.C.b := by
    show toM _ _ (wordsVal z.mem base 1504 p384vxc.MP'.n) = _
    rw [hMn, hb]; exact toM_cmont hc _
  rw [tb] at e
  have r := hC.add3 ha hA hB hR hT e.symm
  have sub : ∀ x ∈ [DX, DY, DZ].map p384vxc.sl, x ∈ [combD.x, combD.y, combD.z] ++ rcbR combS combR combT := by
    decide
  refine ⟨P, ⟨I'.scr, I'.mod, fun x hx => I'.sl x (sub x hx), fun x hx => I'.lt x (sub x hx), fun _ _ => rfl⟩, ?_⟩
  rw [← I'.val combD.x (by decide), ← I'.val combD.y (by decide), ← I'.val combD.z (by decide), hMn] at r
  exact r
theorem combJac_run (e : Nat → Fe p384vxc.C) :
    runOps combJac e (p384vxc.sl RX) = e (p384vxc.sl DX) * e (p384vxc.sl DZ) ∧
    runOps combJac e (p384vxc.sl RY) = e (p384vxc.sl DY) * (e (p384vxc.sl DZ) * e (p384vxc.sl DZ)) := by
  simp only [combJac, runOps_cons, runOps_nil, FOp.run, Fun.update_apply]
  simp only [show p384vxc.sl RX = 736 from rfl, show p384vxc.sl RY = 784 from rfl, show p384vxc.sl DX = 880 from rfl,
    show p384vxc.sl DY = 928 from rfl, show p384vxc.sl DZ = 976 from rfl, show p384vxc.sl T0 = 1168 from rfl]
  simp

abbrev jacW : List (Nat × Nat) := [(736, 48), (1168, 48), (784, 48), (4048, 48), (832, 48), (1552, 16), (1568, 32)]

theorem jacTail_eq : copy p384vxc.n (p384vxc.sl RZ) (p384vxc.sl DZ) ++ copy 2 (p384vxc.sl K) VG.Impl.Ecdsa.Verify.X86_64.rLo ++
    copy 4 (p384vxc.sl K + 16) VG.Impl.Ecdsa.Verify.X86_64.rHi = copy 6 832 976 ++ copy 2 1552 1648 ++ copy 4 1568 2184 :=
  rfl

/-- `R = (X Z, Y Z², Z)` from `D = (X : Y : Z)`, then `r` back at `K`. -/
theorem jacStage_ok (hc : BaseCfgOk p384vxc) (hC : Weierstrass.Law p384vxc.C) {t : State} {base : Addr}
    (I : Inv p384vxc.MP' base size p384vxc.C.p SlC ([DX, DY, DZ].map p384vxc.sl) (tmv p384vxc.C p384vxc.MP'.n base t) t)
    {P : Point p384vxc.C}
    (hP : Rep p384vxc.C (tmv p384vxc.C p384vxc.n base t (p384vxc.sl DX))
      (tmv p384vxc.C p384vxc.n base t (p384vxc.sl DY)) (tmv p384vxc.C p384vxc.n base t (p384vxc.sl DZ)) P) :
    WP isa (.seq (fprogB p384vxc.MP' combJac).inline
      (.block (copy 6 832 976 ++ copy 2 1552 1648 ++ copy 4 1568 2184))) t fun f =>
      Scr f base size ∧ f.rd = t.rd ∧ f.wr = t.wr ∧ Unch base jacW t.mem f.mem ∧
      InvJ p384vxc.C (tmv p384vxc.C p384vxc.n base f (p384vxc.sl RX))
        (tmv p384vxc.C p384vxc.n base f (p384vxc.sl RY)) (tmv p384vxc.C p384vxc.n base f (p384vxc.sl RZ)) P ∧
      sv p384vxc base f RX < p384vxc.C.p ∧ sv p384vxc base f RZ < p384vxc.C.p ∧
      wordsVal f.mem base 1552 2 = wordsVal t.mem base 1648 2 ∧
      wordsVal f.mem base 1568 4 = wordsVal t.mem base 2184 4 := by
  have hs := I.scr
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  have hMn : p384vxc.MP'.n = p384vxc.n := rfl
  obtain hL : Lay p384vxc.MP' size SlC := lay_map hc rfl rfl rfl (by decide)
  refine WP.seq (WP.mono (fprogB_ok hL (unitMod_pow_two hc.p_odd _) combJac I (by decide) (by decide))
    fun t₁ ⟨P₁, I₁⟩ => ?_)
  have hs₁ := P₁.scr hs
  have U₁ := P₁.unch
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (copyU_ok 6 hs₁ (o := 832) (a := 976) (by omega) (by omega) (by omega)) fun t₂ ⟨e₂, k₂, U₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copyU_ok 2 hs₂ (o := 1552) (a := 1648) (by omega) (by omega) (by omega)) fun t₃ ⟨e₃, k₃, U₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono (copyU_ok 4 hs₃ (o := 1568) (a := 2184) (by omega) (by omega) (by omega)) fun f ⟨e₄, k₄, U₄⟩ => ?_
  have k := (k₂.trans k₃).trans k₄
  have run := combJac_run (tmv p384vxc.C p384vxc.MP'.n base t)
  have vx := I₁.val (p384vxc.sl RX) (by decide)
  have vy := I₁.val (p384vxc.sl RY) (by decide)
  rw [run.1] at vx
  rw [run.2] at vy
  have xf : wordsVal f.mem base 736 6 = wordsVal t₁.mem base 736 6 :=
    ((U₂.trans U₃).trans U₄).wordsVal (by decide) (by omega)
  have yf : wordsVal f.mem base 784 6 = wordsVal t₁.mem base 784 6 :=
    ((U₂.trans U₃).trans U₄).wordsVal (by decide) (by omega)
  have zf : wordsVal f.mem base 832 6 = wordsVal t.mem base 976 6 := by
    rw [(U₃.trans U₄).wordsVal (by decide) (by omega), e₂]
    exact U₁.wordsVal (by decide) (by omega)
  have j := InvJ.of_rep hC hP
  refine ⟨hs₃.of_keepRegs k₄ (by decide), k.rd.trans P₁.rd, k.wr.trans P₁.wr,
    (((U₁.trans U₂).trans U₃).trans U₄).mono (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · show InvJ _ (toM _ _ (wordsVal f.mem base 736 6)) (toM _ _ (wordsVal f.mem base 784 6))
      (toM _ _ (wordsVal f.mem base 832 6)) P
    rw [xf, yf, zf]
    rw [hMn] at vx vy
    rw [show (736 : Nat) = p384vxc.sl RX from rfl, show (784 : Nat) = p384vxc.sl RY from rfl,
      show (6 : Nat) = p384vxc.n from rfl, vx, vy]
    exact j
  · show wordsVal f.mem base 736 6 < _
    rw [xf]; exact I₁.lt (p384vxc.sl RX) (by decide)
  · show wordsVal f.mem base 832 6 < _
    rw [zf]; exact I.lt (p384vxc.sl DZ) (by decide)
  · rw [U₄.wordsVal (by decide) (by omega), e₃]
    exact (U₁.trans U₂).wordsVal (by decide) (by omega)
  · rw [e₄]
    exact ((U₁.trans U₂).trans U₃).wordsVal (by decide) (by omega)

theorem wordsVal_six (m : Mem) (base : Addr) (a : Nat) :
    wordsVal m base a 6 = wordsVal m base a 2 + 2 ^ 128 * wordsVal m base (a + 16) 4 := by
  simp only [wordsVal, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem WP.assoc {a b c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa (.seq (.seq a b) c) s Q) :
    WP isa (.seq a (.seq b c)) s Q :=
  let ⟨t, s', e, q⟩ := h; ⟨t, s', Exec.seq_assoc.mp e, q⟩

/-- The points' code with its calls inlined. -/
def pointsC : Prog isa :=
  .seq (.block combPre) <| .seq mulQC.inline <| .seq (.block combMid) <| .seq mulBaseP384Ifma.inline <|
  .seq (.block combZero) <| .seq (fprogB p384vxc.MP' (rcb3 combS combR combT combD)).inline <|
  .seq (fprogB p384vxc.MP' combJac).inline (.block (copy 6 832 976 ++ copy 2 1552 1648 ++ copy 4 1568 2184))

theorem mul_zero' {C : Curve} (P : Point C) : mul 0 P = .infinity := by
  rw [Spec.Weierstrass.mul]; simp

/-- A point kept by a mask, or `(0 : 1 : 0)`, represents `[k]P` for `k < n`. -/
theorem rep_kept {C : Curve} (hC : Weierstrass.Law C) {P : Point C} {k n : Nat} (hkn : k < n)
    {X Y Z X' Y' Z' : Fe C} (hk : 0 < k → k < n → Rep C X Y Z (mul k P))
    (hX : X' = if decide (k ≠ 0) then X else 0) (hY : Y' = if decide (k ≠ 0) then Y else 1)
    (hZ : Z' = if decide (k ≠ 0) then Z else 0) : Rep C X' Y' Z' (mul k P) := by
  by_cases h : k = 0
  · subst h
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hX hY hZ
    rw [mul_zero', hX, hY, hZ]
    exact ⟨rfl, hC.one_ne_zero, rfl⟩
  · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte] at hX hY hZ
    rw [hX, hY, hZ]
    exact hk (Nat.pos_of_ne_zero h) hkn

theorem toM_ite (m R : Nat) [NeZero m] (c : Bool) (a b : Nat) :
    toM m R (if c then a else b) = if c then toM m R a else toM m R b := by
  cases c <;> rfl

theorem ite_lt {c : Bool} {a b p : Nat} (ha : c = true → a < p) (hb : c = false → b < p) :
    (if c then a else b) < p := by
  cases c
  · exact hb rfl
  · exact ha rfl

/-- `R = [u]G + [v]Q` (Jacobian) and `r` back at `K`, from the verifier's scalars. -/
theorem pointsC_ok (hcI : CfgOk p384xi) (hc : BaseCfgOk p384vxc) (hcS : BaseCfgOk p384xs)
    (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hK : Weierstrass.KilledByN Spec.P384.curve) (ha : Weierstrass.AM3 p384vxc.C)
    {s₀ s : State} {g : Reg → BitVec 64} (h : Mid p384vxc s₀ (s₀.gpr .rcx) g s) (hG : ConstsG (s₀.gpr .rcx) s)
    (hTb : ∀ w : State, w.rd = s.rd → w.syms = s.syms → Unch (s₀.gpr .rcx) [(0, size)] s.mem w.mem →
      TblMem w (w.syms "VG_P384_HCOMB64") p384x8W ∧ ∀ i < p384x8W.length, ∀ b < 8,
        size ≤ ofs (s₀.gpr .rcx) (w.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    {Q : Point p384vxc.C} (hQ : onCurve p384vxc.C Q = true)
    (hq : Rep p384vxc.C (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) s (p384vxc.sl PX))
      (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) s (p384vxc.sl PY))
      (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) s (p384vxc.sl ONEP)) Q) :
    WP isa pointsC s (JointPointsPost p384vxc s₀ s g Q) := by
  have hn := h.scr.nowrap
  have hsz : size = 8192 := rfl
  have h6 : p384vxc.n = 6 := rfl
  have hC : Weierstrass.Law p384vxc.C := hL
  have hp0 : 0 < p384vxc.C.p := by have := hc.p_odd; omega
  unfold pointsC
  refine WP.assoc (WP.seq (WP.mono (stageA_ok hcI hc hL hO hK h hG hQ hq)
    fun t ⟨hst, rdt, wrt, syt, Ft, Ut, dt, lot, hit, mt, qt, xt, yt, zt⟩ => ?_))
  refine WP.assoc (WP.seq (WP.mono (stageB_ok hc hcS hL hTb hst rdt syt Ft Ut)
    fun w ⟨hsw, rdw, wrw, syw, Fw, Uw, tx, ty, tz, gw, rxw, ryw, rzw⟩ => ?_))
  have mw : word w.mem (s₀.gpr .rcx) 2216 = mask (sv p384vxc (s₀.gpr .rcx) s V ≠ 0) :=
    (Uw.word (by decide) (by omega)).trans mt
  refine WP.seq (WP.mono (combZero_ok hc hsw mw) fun z ⟨hsz', kz, Uz, zx, zy, zz, zt1, zt2, zt3, zb⟩ => ?_)
  have du : wordsVal w.mem (s₀.gpr .rcx) 1600 p384vxc.n = sv p384vxc (s₀.gpr .rcx) s U :=
    (Uw.wordsVal (by decide) (by omega)).trans dt
  rw [du] at zx zy zz
  rw [dt] at gw
  have Fz : Fixed p384vxc (s₀.gpr .rcx) g z.mem := Fw.unch hc.n10 hn (by unfold FixedOk; decide) Uz
  have w0 : wordsVal w.mem (s₀.gpr .rcx) 208 6 = 0 := Fw.zero
  have w1 : wordsVal w.mem (s₀.gpr .rcx) 304 6 = 2 ^ (64 * p384vxc.n) % p384vxc.C.p := Fw.onep
  have o1 := (consts_tmv hc Fw).2.2
  have hRz : Rep p384vxc.C (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) z (p384vxc.sl RX))
      (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) z (p384vxc.sl RY))
      (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) z (p384vxc.sl RZ)) (mul (sv p384vxc (s₀.gpr .rcx) s U) (G p384vxc.C)) := by
    refine rep_kept hC h.u_lt gw ?_ ?_ ?_
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 736 6) = _
      rw [zx, toM_ite, w0, toM_zero]; rfl
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 784 6) = _
      rw [zy, toM_ite]; rw [← o1]; rfl
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 832 6) = _
      rw [zz, toM_ite, w0, toM_zero]; rfl
  have hTz : Rep p384vxc.C (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) z (p384vxc.sl TX))
      (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) z (p384vxc.sl TY))
      (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) z (p384vxc.sl TZ)) (mul (sv p384vxc (s₀.gpr .rcx) s V) Q) := by
    refine rep_kept hC h.v_lt (fun h1 h2 => qt h1 h2) ?_ ?_ ?_
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 1024 6) = _
      rw [zt1, toM_ite, tx, w0, toM_zero]; rfl
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 1072 6) = _
      rw [zt2, toM_ite, ty]; rw [← o1]; rfl
    · show toM _ _ (wordsVal z.mem (s₀.gpr .rcx) 1120 6) = _
      rw [zt3, toM_ite, tz, w0, toM_zero]; rfl
  have onep : wordsVal w.mem (s₀.gpr .rcx) 304 6 < p384vxc.C.p := w1 ▸ Nat.mod_lt _ hp0
  have hlt : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ], sv p384vxc (s₀.gpr .rcx) z i < p384vxc.C.p := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · show wordsVal z.mem _ 736 6 < _
      rw [zx]; exact ite_lt (fun _ => rxw) (fun _ => w0 ▸ hp0)
    · show wordsVal z.mem _ 784 6 < _
      rw [zy]; exact ite_lt (fun _ => ryw) (fun _ => onep)
    · show wordsVal z.mem _ 832 6 < _
      rw [zz]; exact ite_lt (fun _ => rzw) (fun _ => w0 ▸ hp0)
    · show wordsVal z.mem _ 1024 6 < _
      rw [zt1, tx]; exact ite_lt (fun _ => xt) (fun _ => w0 ▸ hp0)
    · show wordsVal z.mem _ 1072 6 < _
      rw [zt2, ty]; exact ite_lt (fun _ => yt) (fun _ => onep)
    · show wordsVal z.mem _ 1120 6 < _
      rw [zt3, tz]; exact ite_lt (fun _ => zt) (fun _ => w0 ▸ hp0)
  refine WP.seq (WP.mono (addStage_ok hc hC ha hsz' Fz zb hlt (hC.onCurve_mul hc.onG _) (hC.onCurve_mul hQ _) hRz hTz)
    fun d ⟨Pd, Id, repd⟩ => ?_)
  refine WP.mono (jacStage_ok hc hC Id repd) fun f ⟨hsf, rdf, wrf, Uf, invf, xlt, zlt, k1, k2⟩ => ?_
  have Ud := Pd.unch
  have Ff : Fixed p384vxc (s₀.gpr .rcx) g f.mem :=
    (Fz.unch hc.n10 hn (by unfold FixedOk; decide) Ud).unch hc.n10 hn (by unfold FixedOk; decide) Uf
  have kf : sv p384vxc (s₀.gpr .rcx) f K = sigR p384vxc s₀ := by
    rw [← h.k]
    show wordsVal f.mem _ 1552 6 = wordsVal s.mem _ 1552 6
    rw [wordsVal_six, wordsVal_six, k1, k2,
      Ud.wordsVal (by decide) (by omega), Ud.wordsVal (by decide) (by omega),
      Uz.wordsVal (by decide) (by omega), Uz.wordsVal (by decide) (by omega),
      Uw.wordsVal (by decide) (by omega), Uw.wordsVal (by decide) (by omega), lot, hit]
  have ff : word f.mem (s₀.gpr .rcx) (p384vxc.sl FLAG) = word s.mem (s₀.gpr .rcx) (p384vxc.sl FLAG) := by
    show word f.mem _ 2176 = word s.mem _ 2176
    rw [Uf.word (by decide) (by omega), Ud.word (by decide) (by omega), Uz.word (by decide) (by omega),
      Uw.word (by decide) (by omega), Ut.word (by decide) (by omega)]
  exact ⟨⟨hsf, Ff, kf, ff.trans h.flag, xlt, zlt⟩, invf⟩

end VG.Proof.Ecdsa.Verify.X86_64.P384.Comb
