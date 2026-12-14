module

public import VerifiedGarbage.Proof.Dsa.RISCV64.ParamsCT
public import VerifiedGarbage.Proof.Dsa.RISCV64.DeriveFn
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Bignum.RISCV64.Run
import VerifiedGarbage.Proof.Bignum.RISCV64.PubCorrect
import VerifiedGarbage.Proof.Framework.Flat
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Dsa.RISCV64.ParamsCT
meta import VerifiedGarbage.Proof.Dsa.RISCV64.DeriveFn
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Bignum.RISCV64.PubCorrect
meta import VerifiedGarbage.Proof.Framework.Flat
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-!
# DSA key derivation on RISC-V: constant time, the levels

`vg_dsa_derive_key` (`Derive.derive`) runs `Derive.entry`, then
`checkParamsC` with `Derive.body` or `zeroOut`, then `restore`. Its public data
(`vdD`) is the domain's octets, x's address and length, and `out`, which the
header keeps. Its levels are those of a caller of `vg_dsa_check_domain`
(`ParamsCT.lean`, `relTD`), whose failing side is `zeroOut` (`zero_rel`, cut
after its loads of the header).
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64.CT

open VG VG.RISCV64 VG.RISCV64.Taint VG.Proof.Mont VG.Proof.Bignum.RISCV64
open VG.Impl.Bignum VG.Impl.Bignum.RISCV64 VG.Impl.Dsa.RISCV64 VG.Proof.Dsa.RISCV64
open VG.Proof.Bignum.RISCV64.Pre (Two Pins two_taint)
open VG.Proof.Bignum.RISCV64 (At chain_cons chain_start at_zero_inv)

/-! ## The failing side: `zeroOut` -/

/-- `out`, which the header keeps. -/
abbrev oOf (v : VD) : Addr := v.out.getD 0

/-- `zeroOut`'s loads of the header. -/
abbrev ZH : List Instr :=
  [.load .d .t4 .s6 Sign.hOut] ++ getP .t5 ++ getQ .t2 ++ ([.add .t2 .t2 .t5, .add .t5 .t5 .t2, .add .t5 .t5 .t2,
    .li .s0 0] : List Instr)

abbrev FZ : List (Prog isa) := Code.flat Derive.zeroOut

theorem zhead_ok {v : VD} {s : State} (B : Base v s) (ho : v.out = some (oOf v)) :
    WP isa (.block ZH) s (Fix [(.s6, v.L.S), (.t4, oOf v), (.t5, BitVec.ofNat 64 (3 * v.L.pl + 2 * v.L.ql))]) := by
  have hL := B.ok
  obtain ⟨hin24, hal24⟩ := ScrL.hdr B.scr hL (d := 24) (by decide) (by decide)
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (WP.keep [.t4] (Q := fun u => u.gpr .t4 = oOf v ∧ u.mem = s.mem)
    (by brun [Sign.hOut, B.regs.s6, hin24, hal24]; exact B.hout _ ho) (by decide) (by rfl))
    fun u ⟨⟨a4, mu⟩, ku⟩ => ?_
  have Bu := B.keepM ku mu
  refine WP.mono (getP_ok Bu.scr hL Bu.regs .t5) fun w ⟨⟨b5, mw⟩, kw⟩ => ?_
  have Bw := Bu.keepM kw mw
  refine WP.mono (getQ_ok Bw.scr hL Bw.regs .t2) fun x ⟨⟨b2, mx⟩, kx⟩ => ?_
  have Bx := Bw.keepM kx mx
  refine WP.mono (WP.keep [.t2, .t5, .s0] (Q := fun u => u.gpr .t5 = BitVec.ofNat 64 (3 * v.L.pl + 2 * v.L.ql))
    (by
      brun [kx.gpr (r := .t5) (by decide), b5, b2, exec_li_zero]
      simp only [BitVec.ofNat_add_ofNat]; congr 1; omega_using []) (by decide) (by rfl)) fun t ⟨a5, kt⟩ => ?_
  exact ⟨(kt.gpr (r := .s6) (by decide)).trans Bx.regs.s6,
    (kt.gpr (r := .t4) (by decide)).trans ((kx.gpr (r := .t4) (by decide)).trans ((kw.gpr (r := .t4) (by decide)).trans a4)),
    a5, trivial⟩

/-- `zeroOut`, from a level whose states keep `out` in the header. -/
theorem zero_rel {Φ : VD → State → Prop} (hrun : ∀ v s, Φ v s → WP isa (Code.seqL FZ) s fun _ => True)
    (hB : ∀ v s, Φ v s → Base v s) (hO : ∀ v s, Φ v s → v.out = some (oOf v)) :
    RelCT isa (Two Φ) Derive.zeroOut fun _ _ => True :=
  chain_start (chain_cons hrun (m := 1) (by decide)
    (two_taint _ (pins_at_fix (rs := [.s6, .s11, .ra]) fixB (fun _ => rfl) fun _ _ h => ⟨[], _, .block rfl, (hB _ _ h).fixB⟩)
      (by taint_decide))
    (two_taint _ (pins_at_fix (rs := [.s6, .t4, .t5]) (fun v => [(.s6, v.L.S), (.t4, oOf v),
        (.t5, BitVec.ofNat 64 (3 * v.L.pl + 2 * v.L.ql))]) (fun _ => rfl) fun _ _ h =>
      WP.of_flat (c := .block ZH) rfl (zhead_ok (hB _ _ h) (hO _ _ h))) (by taint_decide)))

/-- The failing side's runs. -/
theorem run_else {α : Type} {Φ : α → State → Prop} {F : List (Prog isa)} {n : Nat} {r : Reg} {t e : Prog isa}
    (hrun : ∀ a s, Φ a s → WP isa (Code.seqL F) s fun _ => True)
    (hF : (F.drop n).take 1 = [.ite (.zero r) t e]) :
    ∀ a u, (At Φ F n a u ∧ u.gpr r ≠ 0) → WP isa (Code.seqL e.flat) u fun _ => True :=
  fun _ _ ⟨h, hz⟩ => WP.of_flat rfl (WP.ite_false (run_ite hrun hF h) (by
    rw [Steps.eval_zero]; simpa using hz))

/-! ## The entry -/

/-- A call's public data. -/
def vdD (s : State) : VD :=
  ⟨dlayOf s, s.gpr .a2, s.gpr .a5, 0, 0, Spec.Rsa.bytesAt s.mem (s.gpr .a2) (s.gpr .a3).toNat, (s.gpr .a3).toNat,
    (s.gpr .a6).toNat, false, some (s.gpr .a0)⟩

/-- The contract's buffers are apart from `scratch`. -/
theorem dsrc {s : State} {A : Addr} {n k : Nat} (hm : (⟨A, n⟩ : Region) ∈ s.rd)
    (hd : (⟨A, n⟩ : Region).Disjoint ⟨s.gpr .a7, (stackArg s 0).toNat * 8⟩) (hn : n < 2 ^ 64) (hk : k ≤ n)
    {t : State} (hr : t.rd = s.rd) (hw : t.wr = s.wr) : Src t (dlayOf s) A k :=
  ⟨fun i hi => ⟨_, by rw [hr, hw]; exact List.mem_append_left _ hm,
    Offset.contains_base _ (by omega_arith) (by omega_arith)⟩,
    fun i hi => Pub.ne_of_disjoint hd (by omega_arith) i (by omega_arith)⟩

/-- On entry. -/
def C0d (v : VD) (s : State) : Prop := dContract.pre s ∧ vdD s = v

theorem frontD : ∀ v s, C0d v s → WP isa (.block Derive.entry) s (P0 v) := by
  rintro _ s ⟨h, rfl⟩
  have hL := dlayOf_ok h
  have hZ := hL.z256
  have hpre := h
  obtain ⟨hrd, -, -, -, -, -, dPS, dXS, -, -, -, -, -, -, -, hkl, -, -, -⟩ := h
  refine WP.mono (dfront_ok hpre) fun t ⟨F, k⟩ => ?_
  have hK : Src t (dlayOf s) (s.gpr .a2) (s.gpr .a3).toNat :=
    dsrc (by rw [hrd]; simp) dPS (s.gpr .a3).isLt (Nat.le_refl _) k.2.1 k.2.2
  exact ⟨⟨hL, F.regs, F.scr, hK, dsrc (by rw [hrd]; simp) dXS (s.gpr .a6).isLt (Nat.le_refl _) k.2.1 k.2.2,
    src_nil (Nat.zero_min _), hK.bytes F.out (by simp only [dlayOf] at hZ ⊢; omega_using [hZ]),
    (by simp only [vdD, dlayOf]; omega_using [hkl]), (fun h => nomatch h), (fun o ho => by cases ho; exact F.outw), F.sigw⟩,
    F.lens.trans (congrArg _ (Nat.zero_min _).symm)⟩

theorem outD : ∀ v s, C0d v s → v.out = some (oOf v) := by
  rintro _ s ⟨-, rfl⟩
  rfl

/-- `scratch` is public. -/
theorem pins_a7 : Pins C0d [.a7] := by
  intro v s₁ s₂ h₁ h₂ r hr
  rw [List.mem_singleton] at hr
  subst hr
  exact congrArg (fun v : VD => v.L.S) (h₁.2.trans h₂.2.symm)

/-! ## The levels -/

abbrev FTd : List (Prog isa) := TD Derive.entry Derive.body Derive.zeroOut
abbrev FBd : List (Prog isa) := Code.flat Derive.body

abbrev ΦBd (v : VD) (u : State) : Prop := At C0d FTd 3 v u ∧ u.gpr .a0 = 0

theorem runTd : ∀ v s, C0d v s → WP isa (Code.seqL FTd) s fun _ => True := fun _ s h =>
  let ⟨tr, t, e, _⟩ := deriveKey_correct s h.1
  ⟨tr, t, exec_flat.mp e, trivial⟩

theorem runBd : ∀ v s, ΦBd v s → WP isa (Code.seqL FBd) s fun _ => True := run_then runTd hTD

/-- `body`'s phase: the domain passed the checks. -/
abbrev SD (v : VD) (u : State) : Prop := CK v u ∧ KM v ∧ EOk v (v.L.pl + v.L.ql)

theorem onBd : ∀ v u, ΦBd v u → SD v u := fun _ _ h =>
  let m := semTDok frontD h
  ⟨m.1, m.2.1, m.2.2⟩

end VG.Proof.Dsa.RISCV64.CT
