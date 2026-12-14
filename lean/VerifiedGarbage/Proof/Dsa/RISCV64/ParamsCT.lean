module

public import VerifiedGarbage.Proof.Dsa.RISCV64.CTParams
public import VerifiedGarbage.Proof.Dsa.RISCV64.ParamsFront
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Bignum.RISCV64.Run
import VerifiedGarbage.Proof.Dsa.RISCV64.ParamsFn
import VerifiedGarbage.Proof.Framework.Flat
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Dsa.SizeBounds
meta import VerifiedGarbage.Proof.Dsa.RISCV64.CTParams
meta import VerifiedGarbage.Proof.Dsa.RISCV64.ParamsFront
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Dsa.RISCV64.ParamsFn
meta import VerifiedGarbage.Proof.Framework.Flat
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Dsa.SizeBounds

/-!
# DSA domain checks on RISC-V: constant time

`vg_dsa_check_domain` (`domainBody`) is `checkParams` as a function, which
the domain's and keys' checks and key derivation call (`checkParamsC`). Its
states are the entries of calls from verification's phase `P0` (`CE`);
after `domEntry` they are `P0`'s, and its levels are verification's
(`CTParams.lean`) up to g's check, which leaves 0 or 1: their lists start
with the same programs, so their cuts' registers, branches and phases are
verification's (`atL`, `pinsL`, `zeroL`, `relL`). For its callers, what the
call leaves is `DV` (`checkDomain_P0`), by correctness (`checkDomain_ok`), and
their first cuts are `relTD`'s.

`vg_dsa_check_parameters` (`Params.checkParameters`) runs `Params.entry`,
then the call, with the status 1 or 0, then `restore`. Its public data
(`vdP`) is the domain's octets with no signature or digest; `pfront_P0`
gives `P0` after `Params.entry`, which `vg_dsa_validate_public_key` shares
(`ValidateCT.lean`).
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64.CT

open VG VG.RISCV64 VG.RISCV64.Taint VG.Proof.Mont VG.Proof.Bignum.RISCV64
open VG.Impl.Bignum VG.Impl.Bignum.RISCV64 VG.Impl.Dsa.RISCV64 VG.Proof.Dsa.RISCV64
open VG.Proof.Bignum.RISCV64.Pre (Two Pins two_taint)
open VG.Proof.Bignum.RISCV64 (At chain_cons chain_start at_zero_inv)

/-! ## Lists with the same first programs -/

theorem atL {α : Type} {Φ : α → State → Prop} {F F' : List (Prog isa)} {n : Nat} (hF : F'.take n = F.take n)
    {a : α} {u : State} (h : At Φ F' n a u) : At Φ F n a u :=
  at_mono (fun _ _ h => h) hF h

theorem pinsL {α : Type} {Φ : α → State → Prop} {F F' : List (Prog isa)} {n : Nat} {rs : List Reg}
    (hF : F'.take n = F.take n) (h : Pins (At Φ F n) rs) : Pins (At Φ F' n) rs :=
  pins_mono h fun _ _ h => atL hF h

theorem zeroL {α : Type} {Φ : α → State → Prop} {F F' : List (Prog isa)} {n : Nat} (hF : F'.take n = F.take n)
    (hz : ∀ a s₁ s₂, At Φ F n a s₁ → At Φ F n a s₂ → (s₁.gpr .a0 == 0) = (s₂.gpr .a0 == 0)) :
    ∀ a s₁ s₂, At Φ F' n a s₁ → At Φ F' n a s₂ → (s₁.gpr .a0 == 0) = (s₂.gpr .a0 == 0) :=
  fun a _ _ h₁ h₂ => hz a _ _ (atL hF h₁) (atL hF h₂)

theorem relL {α : Type} {Φ : α → State → Prop} {F F' : List (Prog isa)} {n m : Nat} (hF : F'.take n = F.take n)
    (hs : seg F' n m = seg F n m) (h : RelCT isa (Two (At Φ F n)) (seg F n m) fun _ _ => True) :
    RelCT isa (Two (At Φ F' n)) (seg F' n m) fun _ _ => True := by
  rw [hs]
  exact h.mono (fun _ _ ⟨a, h₁, h₂, hsp⟩ => ⟨a, atL hF h₁, atL hF h₂, hsp⟩) fun _ _ h => h

/-- The passing side of the checks: 1 into `a0`. -/
abbrev ok1 : Prog isa := .block [.li .a0 1]

theorem ok_rel {α : Type} {Ψ : α → State → Prop} : RelCT isa (Two Ψ) ok1 fun _ _ => True :=
  two_taint [] (fun _ _ _ _ _ _ h => absurd h List.not_mem_nil) (by taint_decide)

/-! ## The entry -/

/-- A call's public data, for the domain's or the key's octets at `a0` (`a1`
of them) and `scratch` at `a4`. -/
def vdP (s : State) : VD :=
  ⟨playOf s, s.gpr .a0, 0, 0, 0, Spec.Rsa.bytesAt s.mem (s.gpr .a0) (s.gpr .a1).toNat, (s.gpr .a1).toNat, 0,
    false, none⟩

theorem src_nil {s : State} {L : Lay} {D : Addr} {n : Nat} (hn : n = 0) : Src s L D n :=
  ⟨fun _ h => absurd (hn ▸ h) (Nat.not_lt_zero _), fun _ h => absurd (hn ▸ h) (Nat.not_lt_zero _)⟩

/-- `Params.entry` leaves `P0`. -/
theorem pfront_P0 {s : State} (hL : (playOf s).Ok) (hrd : s.rd = [⟨s.gpr .a0, (s.gpr .a1).toNat⟩])
    (hwr : s.wr = [⟨s.gpr .a4, (s.gpr .a5).toNat * 8⟩])
    (dPS : (⟨s.gpr .a0, (s.gpr .a1).toNat⟩ : Region).Disjoint ⟨s.gpr .a4, (s.gpr .a5).toNat * 8⟩)
    (nw : (s.gpr .a4).toNat + (s.gpr .a5).toNat * 8 ≤ 2 ^ 64) (alS : (s.gpr .a4).toNat % 8 = 0)
    (hkn : 2 * (s.gpr .a2).toNat + (s.gpr .a3).toNat ≤ (s.gpr .a1).toNat) :
    WP isa (.block Params.entry) s (P0 (vdP s)) := by
  have hZ := hL.z256
  refine WP.mono (pfront_ok_of hL hwr nw alS) fun t ⟨F, k⟩ => ?_
  have hK : Src t (playOf s) (s.gpr .a0) (s.gpr .a1).toNat := psrc_of hrd dPS (Nat.le_refl _) k.2.1 k.2.2
  exact ⟨⟨hL, F.regs, F.scr, hK, src_nil rfl, src_nil (Nat.zero_min _),
    hK.bytes F.out (by simp only [playOf] at hZ ⊢; omega_using [hZ]), (by simp only [vdP, playOf]; omega_using [hkn]),
    (fun h => nomatch h), fun _ h => (nomatch h), F.sigw⟩, F.lens.trans (congrArg _ (Nat.zero_min _).symm)⟩

/-- Runs that agree on `a0` to `a5` and on the octets at `a0` have the same public data `vdP`. -/
theorem vdP_eq {s t : State} (e0 : s.gpr .a0 = t.gpr .a0) (e1 : s.gpr .a1 = t.gpr .a1)
    (e2 : s.gpr .a2 = t.gpr .a2) (e3 : s.gpr .a3 = t.gpr .a3) (e4 : s.gpr .a4 = t.gpr .a4)
    (e5 : s.gpr .a5 = t.gpr .a5)
    (hb : Spec.Rsa.bytesAt s.mem (s.gpr .a0) (s.gpr .a1).toNat = Spec.Rsa.bytesAt t.mem (t.gpr .a0) (t.gpr .a1).toNat) :
    vdP s = vdP t := by
  simp only [vdP, playOf]
  rw [hb, e0, e1, e2, e3, e4, e5]

/-- `a4` is public. -/
theorem pins_a4 {Φ : VD → State → Prop} (h : ∀ v s, Φ v s → vdP s = v) : Pins Φ [.a4] := by
  intro v s₁ s₂ h₁ h₂ r hr
  rw [List.mem_singleton] at hr
  subst hr
  exact congrArg (fun v : VD => v.L.S) ((h _ _ h₁).trans (h _ _ h₂).symm)

/-! ## The call of `vg_dsa_check_domain`, for the public data -/

/-- The domain passed the checks. -/
abbrev KG (v : VD) : Prop := KM v ∧ EOk v (v.L.pl + v.L.ql)

/-- `ParamsOk` of the public data. -/
theorem paramsOk_iff {v : VD} {s : State} (B : Base v s) : ParamsOk s.mem v.L v.key ↔ KG v := by
  rw [ParamsOk, B.p, B.q, gOf, B.bytes (by have := B.kn; omega_using [this])]
  constructor
  · rintro ⟨⟨hsz, hq, hp⟩, ⟨g1, g2⟩, pm, gq⟩
    obtain bd := VG.Proof.Dsa.supported_bounds hsz
    exact ⟨⟨hsz, hp, hq, (pmod_iff (by omega_using [bd]) (by omega_using [bd])).mp pm⟩, ⟨g1, g2⟩, gq⟩
  · rintro ⟨⟨hsz, hp, hq, pm⟩, ⟨g1, g2⟩, gq⟩
    obtain bd := VG.Proof.Dsa.supported_bounds hsz
    exact ⟨⟨hsz, hq, hp⟩, ⟨g1, g2⟩, (pmod_iff (by omega_using [bd]) (by omega_using [bd])).mpr pm, gq⟩

/-- `CK` from `Checked`. -/
theorem CK.ofChecked {v : VD} {s t : State} (B : Base v t) (c : Checked s t v.L v.key v.sig v.d)
    (hp : pOf s.mem v.L v.key = v.p) (hq : qOf s.mem v.L v.key = v.q) : CK v t :=
  ⟨B, c.inp, c.p0.trans hp, c.ptop, c.inv, by rw [c.p24, hp], c.q0.trans hq, c.qtop, by rw [Lens, c.lens, hq]; rfl⟩

/-- What the call of `vg_dsa_check_domain` and the load of `ra` leave. -/
abbrev DV (v : VD) (u : State) : Prop := Base v u ∧ (u.gpr .a0 = 0 ↔ KG v) ∧ (KG v → CK v u)

theorem d16 (v : VD) : v.d < 2 ^ 16 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)

theorem checkDomain_P0 {v : VD} {s : State} (h : P0 v s) : WP isa checkDomain s (DV v) := by
  obtain ⟨B, l⟩ := h
  refine WP.mono (checkDomain_ok B.ok B.scr B.regs B.hsig l (d16 v) (B.hk.take (by have := B.kn; omega_using [this])))
    fun t D => ?_
  obtain Bt := B.kept D.keep D.kept D.regs
  exact ⟨Bt, D.a0.trans (paramsOk_iff B), fun hg => CK.ofChecked Bt (D.checked ((paramsOk_iff B).mpr hg)) B.p B.q⟩

/-- After the call, `S` in `s6`, for the load of `ra`. -/
theorem domainCall_P0 {v : VD} {s : State} (h : P0 v s) :
    WP isa (.call "vg_dsa_check_domain" domainBody) s (Fix [(.s6, v.L.S)]) := by
  obtain ⟨B, l⟩ := h
  exact WP.mono (callBody_setupP (domainBody_ok B.ok B.scr B.regs B.hsig l (d16 v)
    (B.hk.take (by have := B.kn; omega_using [this]))) fun _ h => h.1) fun _ ⟨_, _, D, k, _⟩ =>
      ⟨(k.gpr (r := .s6) (by decide)).trans D.regs.s6, trivial⟩

/-! ## `domainBody`, the function `vg_dsa_check_domain`

Its states are the entries of the calls from a state of `P0` (`CE`). After
`domEntry`, which keeps the return address and loads `ra` from `hSig`, they
are `P0`'s, and its levels those of `checkParams` (`CTParams.lean`), with 0
or 1 into `a0`, before `ra` is loaded from `hRet`. -/

/-- On the entry of `vg_dsa_check_domain`: a call from a state of `P0`. -/
def CE (v : VD) (u : State) : Prop := ∃ s, P0 v s ∧ u = s.callEntry

theorem frontCE : ∀ v u, CE v u → WP isa (.block domEntry) u (P0 v) := by
  rintro v _ ⟨s, ⟨B, l⟩, rfl⟩
  refine WP.mono (domEntry_ok B.ok (B.scr.congr (State.callEntry_wr s))
    ((State.callEntry_gpr s (by decide)).trans B.regs.s6)) fun t ⟨⟨m, ra⟩, k⟩ => ?_
  rw [State.callEntry_mem] at m ra
  have hZ := B.ok.z256
  have hnw := B.ok.nowrap
  obtain o : Outside v.L.S hRet 8 s.mem t.mem := by
    rw [m]; exact writeW_outside _ _ _ (by simp only [hRet]; omega_using [hZ, hnw])
  obtain hw : ∀ {e : Nat}, e + 8 ≤ hRet → word t.mem v.L.S e = word s.mem v.L.S e := fun he =>
    o.word (Or.inl he) (by simp only [hRet] at he; omega_using [he, hZ, hnw])
  obtain hr : Regs t v.L v.key v.sig :=
    ⟨(k.gpr (by decide)).trans ((State.callEntry_gpr s (by decide)).trans B.regs.s6),
      (k.gpr (by decide)).trans ((State.callEntry_gpr s (by decide)).trans B.regs.s11),
      by rw [ra, ← m]; exact (hw (by decide)).trans B.hsig, by rw [hw (by decide)]; exact B.regs.pl,
      by rw [hw (by decide)]; exact B.regs.ql⟩
  exact ⟨B.step hr (k.2.1.trans (State.callEntry_rd s)) (k.2.2.trans (State.callEntry_wr s))
    (Kept.ofRet B.ok o).out (hw (by decide)) (hw (by decide)) (hw (by decide)), by rw [Lens, hw (by decide)]; exact l⟩

abbrev R3e : Prog isa := .seq setupP (andThen (.seq (.block ptrG) checkElem) fail0 ok1)
abbrev R2e : Prog isa := andThen pModQ R3e ok1
abbrev R1e : Prog isa := andThen (.block (ptrQ ++ odd)) R2e ok1
abbrev R0e : Prog isa := odds R2e ok1
abbrev X2e : Prog isa :=
  .seq (.block [.addi .a3 .a1 0, .shift .sll .d .t3 .a1 32, .load .d .t4 .s6 hLens, .add .t4 .t4 .t3,
    .store .d .t4 .s6 hLens]) (andThen pairs R0e ok1)
abbrev X1e : Prog isa := .seq (.block [.addi .a2 .a1 0]) (andThen (.seq (.block ptrQ) bytesBits) X2e ok1)

abbrev FTe : List (Prog isa) := Code.flat domainBody
abbrev FX1e : List (Prog isa) := Code.flat X1e
abbrev FX2e : List (Prog isa) := Code.flat X2e
abbrev FR0e : List (Prog isa) := Code.flat R0e
abbrev FR1e : List (Prog isa) := Code.flat R1e
abbrev FR2e : List (Prog isa) := Code.flat R2e
abbrev FR3e : List (Prog isa) := Code.flat R3e

abbrev ΦX1e (v : VD) (u : State) : Prop := At CE FTe 5 v u ∧ u.gpr .a0 = 0
abbrev ΦX2e (v : VD) (u : State) : Prop := At ΦX1e FX1e 5 v u ∧ u.gpr .a0 = 0
abbrev ΦR0e (v : VD) (u : State) : Prop := At ΦX2e FX2e 12 v u ∧ u.gpr .a0 = 0
abbrev ΦR1e (v : VD) (u : State) : Prop := At ΦR0e FR0e 1 v u ∧ u.gpr .a0 = 0
abbrev ΦR2e (v : VD) (u : State) : Prop := At ΦR1e FR1e 1 v u ∧ u.gpr .a0 = 0
abbrev ΦR3e (v : VD) (u : State) : Prop := At ΦR2e FR2e 23 v u ∧ u.gpr .a0 = 0
abbrev ΦEge (v : VD) (u : State) : Prop := At ΦR3e FR3e 30 v u ∧ u.gpr .a0 = 0

theorem hFTe : (FTe.drop 5).take 1 = [.ite (.zero .a0) X1e ok1] := rfl
theorem hFX1e : (FX1e.drop 5).take 1 = [.ite (.zero .a0) X2e ok1] := rfl
theorem hFX2e : (FX2e.drop 12).take 1 = [.ite (.zero .a0) R0e ok1] := rfl
theorem hFR0e : (FR0e.drop 1).take 1 = [.ite (.zero .a0) R1e ok1] := rfl
theorem hFR1e : (FR1e.drop 1).take 1 = [.ite (.zero .a0) R2e ok1] := rfl
theorem hFR2e : (FR2e.drop 23).take 1 = [.ite (.zero .a0) R3e ok1] := rfl
theorem hFR3ge : (FR3e.drop 30).take 1 = [.ite (.zero .a0) elemOrder (.block [])] := rfl
theorem hFR3e : (FR3e.drop 31).take 1 = [.ite (.zero .a0) fail0 ok1] := rfl

theorem runTe : ∀ v s, CE v s → WP isa (Code.seqL FTe) s fun _ => True := by
  rintro v _ ⟨s, ⟨B, l⟩, rfl⟩
  obtain ⟨tr, t, e, _⟩ := domainBody_ok B.ok B.scr B.regs B.hsig l (d16 v)
    (B.hk.take (by have := B.kn; omega_using [this]))
  exact ⟨tr, t, exec_flat.mp e, trivial⟩

theorem runX1e : ∀ v s, ΦX1e v s → WP isa (Code.seqL FX1e) s fun _ => True := run_then runTe hFTe
theorem runX2e : ∀ v s, ΦX2e v s → WP isa (Code.seqL FX2e) s fun _ => True := run_then runX1e hFX1e
theorem runR0e : ∀ v s, ΦR0e v s → WP isa (Code.seqL FR0e) s fun _ => True := run_then runX2e hFX2e
theorem runR1e : ∀ v s, ΦR1e v s → WP isa (Code.seqL FR1e) s fun _ => True := run_then runR0e hFR0e
theorem runR2e : ∀ v s, ΦR2e v s → WP isa (Code.seqL FR2e) s fun _ => True := run_then runR1e hFR1e
theorem runR3e : ∀ v s, ΦR3e v s → WP isa (Code.seqL FR3e) s fun _ => True := run_then runR2e hFR2e
theorem runEge : ∀ v s, ΦEge v s → WP isa (Code.seqL FE) s fun _ => True := run_then runR3e hFR3ge

theorem onX1e : ∀ v u, ΦX1e v u → SX1 v u := fun _ _ h => semX1 frontCE ⟨atL rfl h.1, h.2⟩
theorem onX2e : ∀ v u, ΦX2e v u → SX2 v u := fun _ _ h => semX2 onX1e ⟨atL rfl h.1, h.2⟩
theorem onR0e : ∀ v u, ΦR0e v u → P1 v u := fun _ _ h => semR0 onX2e ⟨atL rfl h.1, h.2⟩
theorem onR1e : ∀ v u, ΦR1e v u → P1 v u ∧ v.p % 2 = 1 := fun _ _ h => semR1 onR0e ⟨atL rfl h.1, h.2⟩
theorem onR2e : ∀ v u, ΦR2e v u → SR2 v u := fun _ _ h => semR2 onR1e ⟨atL rfl h.1, h.2⟩
theorem onR3e : ∀ v u, ΦR3e v u → SR3 v u := fun _ _ h => semR3 onR2e ⟨atL rfl h.1, h.2⟩

theorem R3e_rel : RelCT isa (Two ΦR3e) R3e fun _ _ => True := by
  refine chain_start (chain_cons runR3e (m := 1) (by decide)
    (relL rfl rfl (relR3_0 onR3e)) ?_)
  refine chain_cons runR3e (m := 2) (by decide) (two_taint _ (pinsL rfl (pinsR3_1 onR3e)) (by taint_decide)) ?_
  refine chain_cons runR3e (m := 3) (by decide) (two_taint _ (pinsL rfl (pinsR3_2 onR3e)) (by taint_decide)) ?_
  refine chain_cons runR3e (m := 30) (by decide) (two_taint _ (pinsL rfl (pinsR3_3 onR3e)) (by taint_decide)) ?_
  refine chain_cons runR3e (m := 31) (by decide) (rel_ite_at hFR3ge (zeroL rfl (zeroEg onR3e))
    (eo_rel runEge fun _ _ h => semEg onR3e ⟨atL rfl h.1, h.2⟩) nil_rel) ?_
  exact chain_cons runR3e (m := 32) (by decide) (rel_ite_at hFR3e (zeroL rfl (zeroR3 onR3e)) fail_rel ok_rel)
    nil_rel

theorem R2e_rel : RelCT isa (Two ΦR2e) R2e fun _ _ => True := by
  refine chain_start (chain_cons runR2e (m := 2) (by decide)
    (two_taint _ (pinsL rfl (pinsR2_0 onR2e)) (by taint_decide)) ?_)
  refine chain_cons runR2e (m := 10) (by decide) (two_taint _ (pinsL rfl (pinsR2_2 onR2e)) (by taint_decide)) ?_
  refine chain_cons runR2e (m := 23) (by decide) (two_taint _ (pinsL rfl (pinsR2_10 onR2e)) (by taint_decide)) ?_
  exact chain_cons runR2e (m := 24) (by decide) (rel_ite_at hFR2e (zeroL rfl (zeroR2 onR2e)) R3e_rel ok_rel)
    nil_rel

theorem R1e_rel : RelCT isa (Two ΦR1e) R1e fun _ _ => True :=
  chain_start (chain_cons runR1e (m := 1) (by decide) (relL rfl rfl (relR1 onR1e))
    (chain_cons runR1e (m := 2) (by decide) (rel_ite_at hFR1e (zeroL rfl (zeroR1 onR1e)) R2e_rel ok_rel)
      nil_rel))

theorem R0e_rel : RelCT isa (Two ΦR0e) R0e fun _ _ => True :=
  chain_start (chain_cons runR0e (m := 1) (by decide) (relL rfl rfl (relR0 onR0e))
    (chain_cons runR0e (m := 2) (by decide) (rel_ite_at hFR0e (zeroL rfl (zeroR0 onR0e)) R1e_rel ok_rel)
      nil_rel))

theorem X2e_rel : RelCT isa (Two ΦX2e) X2e fun _ _ => True :=
  chain_start (chain_cons runX2e (m := 12) (by decide)
    (two_taint _ (pinsL rfl (pinsX2_0 onX2e)) (by taint_decide))
    (chain_cons runX2e (m := 13) (by decide) (rel_ite_at hFX2e (zeroL rfl (zeroX2 onX2e)) R0e_rel ok_rel)
      nil_rel))

theorem X1e_rel : RelCT isa (Two ΦX1e) X1e fun _ _ => True := by
  refine chain_start (chain_cons runX1e (m := 2) (by decide)
    (two_taint _ (pinsL rfl (pinsX1_0 onX1e)) (by taint_decide)) ?_)
  refine chain_cons runX1e (m := 4) (by decide) (two_taint _ (pinsL rfl (pinsX1_2 onX1e)) (by taint_decide)) ?_
  refine chain_cons runX1e (m := 5) (by decide) (two_taint _ (pinsL rfl (pinsX1_4 onX1e)) (by taint_decide)) ?_
  exact chain_cons runX1e (m := 6) (by decide) (rel_ite_at hFX1e (zeroL rfl (zeroX1 onX1e)) X2e_rel ok_rel)
    nil_rel

theorem s6_kepte : ∀ i ∈ instrs (seg FTe 1 6), dstOf i ≠ some .s6 := by
  have h : (instrs (seg FTe 1 6)).all (fun i => dstOf i != some .s6) = true := by
    rw [← Code.allInstrs_eq]; decide +kernel
  intro i hi
  simpa using List.all_eq_true.mp h i hi

theorem pinsTe6 : Pins (At CE FTe 6) [.s6] :=
  pins_fix (fun v => [(.s6, v.L.S)]) (fun _ => rfl) fun v u ⟨s₀, t, h₀, e⟩ => by
    rw [take_split FTe (n := 1) (m := 6) (by decide)] at e
    obtain ⟨_, _, u₁, -, e₁, e₂⟩ := exec_seqL_append.mp e
    have h₁ : u₁.gpr .s6 = v.L.S := (at_sem (Φ := CE) (F := FTe) (n := 1) (M := P0)
      (fun _ _ h => WP.of_flat (c := .block domEntry) rfl (frontCE _ _ h)) ⟨s₀, _, h₀, e₁⟩).1.regs.s6
    exact ⟨(Exec.gpr s6_kepte e₂).trans h₁, trivial⟩

/-- `S` in `s6` on entry, for `domEntry`. -/
theorem pinsCE : Pins CE [.s6] :=
  pins_fix (fun v => [(.s6, v.L.S)]) (fun _ => rfl) fun _ _ ⟨s, ⟨B, _⟩, e⟩ => by
    subst e; exact ⟨(State.callEntry_gpr (r := .s6) s (by decide)).trans B.regs.s6, trivial⟩

theorem domainBody_rel : RelCT isa (Two CE) domainBody fun _ _ => True := by
  refine chain_start (chain_cons runTe (m := 1) (by decide)
    (two_taint _ (pins_mono pinsCE fun _ _ h => at_zero_inv h) (by taint_decide)) ?_)
  refine chain_cons runTe (m := 2) (by decide) (two_taint _ (pinsL rfl (pinsT1 frontCE)) (by taint_decide)) ?_
  refine chain_cons runTe (m := 4) (by decide) (two_taint _ (pinsL rfl (pinsT2 frontCE)) (by taint_decide)) ?_
  refine chain_cons runTe (m := 5) (by decide) (two_taint _ (pinsL rfl (pinsT4 frontCE)) (by taint_decide)) ?_
  refine chain_cons runTe (m := 6) (by decide) (rel_ite_at hFTe (zeroL rfl (zeroT frontCE)) X1e_rel ok_rel) ?_
  exact two_taint _ pinsTe6 (by taint_decide)

/-- The call of `domainBody`, from states whose calls enter it in `CE`. -/
theorem domainCall_rel {P : State → State → Prop} (hp : ∀ s t, P s t → Two CE s.callEntry t.callEntry) :
    RelCT isa P (.call "vg_dsa_check_domain" domainBody) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h e₁ e₂
  cases e₁ with
  | call h₁ b₁ r₁ =>
    cases e₂ with
    | call h₂ b₂ r₂ =>
      rw [call_callEntry, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      have ht := (domainBody_rel _ _ _ _ _ _ (hp _ _ h) b₁ b₂).1
      exact ⟨by simp only [ht], trivial⟩

/-! ## The levels of a caller

A caller runs its entry `e`, which leaves `P0`, then the call, the load of
`ra`, the branch on `a0` to `rest` or `fail`, and `restore` (`TD`): its
cuts are at 1 (after the entry), 2 (after the call, for the load of `ra`)
and 3 (the branch, on whether the domain passed, `KG`). -/

/-- A caller's list. -/
abbrev TD (e : List Instr) (rest fail : Prog isa) : List (Prog isa) :=
  Code.flat (.seq (.block e) (.seq (checkParamsC rest fail) (.block restore)))

theorem hTD {e : List Instr} {rest fail : Prog isa} :
    ((TD e rest fail).drop 3).take 1 = [.ite (.zero .a0) rest fail] := rfl

section Caller

variable {e : List Instr} {rest fail : Prog isa} {C : VD → State → Prop}
  (hfront : ∀ v s, C v s → WP isa (.block e) s (P0 v))
include hfront

/-- The call. -/
theorem relTD1 : RelCT isa (Two (At C (TD e rest fail) 1)) (seg (TD e rest fail) 1 2) fun _ _ => True := by
  show RelCT isa _ (Code.seqL [.call "vg_dsa_check_domain" domainBody]) _
  refine RelCT.seqL_single (domainCall_rel fun s t ⟨v, h₁, h₂, hsp⟩ =>
    ⟨v, ⟨s, ?_, rfl⟩, ⟨t, ?_, rfl⟩, hsp⟩)
  · exact at_sem (fun _ _ h => WP.of_flat (c := .block e) rfl (hfront _ _ h)) h₁
  · exact at_sem (fun _ _ h => WP.of_flat (c := .block e) rfl (hfront _ _ h)) h₂

/-- After the call, for the load of `ra`. -/
theorem pinsTD2 : Pins (At C (TD e rest fail) 2) [.s6] :=
  pins_at_fix (fun v => [(.s6, v.L.S)]) (fun _ => rfl) fun _ _ h =>
    WP.of_flat (c := .seq (.block e) (.call "vg_dsa_check_domain" domainBody)) rfl
      (WP.seq (WP.mono (hfront _ _ h) fun _ h => domainCall_P0 h))

theorem midTD {v : VD} {s : State} (h : C v s) : WP isa (Code.seqL ((TD e rest fail).take 3)) s (DV v) :=
  WP.of_flat (c := .seq (.block e) checkDomain) rfl (WP.seq (WP.mono (hfront _ _ h) fun _ h => checkDomain_P0 h))

theorem zeroTD : ∀ v s₁ s₂, At C (TD e rest fail) 3 v s₁ → At C (TD e rest fail) 3 v s₂ →
    (s₁.gpr .a0 == 0) = (s₂.gpr .a0 == 0) :=
  zero_at KG fun _ _ h => (midTD hfront h).mono fun _ h => h.2.1

theorem semTD {v : VD} {u : State} (h : At C (TD e rest fail) 3 v u) : DV v u :=
  at_sem (Φ := C) (F := TD e rest fail) (n := 3) (M := DV) (fun _ _ h => midTD hfront h) h

/-- The passing side's phase. -/
theorem semTDok {v : VD} {u : State} (h : At C (TD e rest fail) 3 v u ∧ u.gpr .a0 = 0) :
    CK v u ∧ KG v := by
  obtain ⟨-, a0, ck⟩ := semTD hfront h.1
  exact ⟨ck (a0.mp h.2), a0.mp h.2⟩

/-- The first cuts of a caller, before its branch. -/
theorem relTD (hrun : ∀ v s, C v s → WP isa (Code.seqL (TD e rest fail)) s fun _ => True)
    (hrel : RelCT isa (Two (At C (TD e rest fail) 3)) (Code.seqL ((TD e rest fail).drop 3)) fun _ _ => True) :
    RelCT isa (Two (At C (TD e rest fail) 1)) (Code.seqL ((TD e rest fail).drop 1)) fun _ _ => True :=
  chain_cons hrun (m := 2) (by decide) (relTD1 hfront)
    (chain_cons hrun (m := 3) (by decide) (by
      show RelCT isa _ (Code.seqL [.block [.load .d .ra .s6 hSig]]) _
      exact two_taint _ (pinsTD2 hfront) (by taint_decide)) hrel)

end Caller

/-! ## `vg_dsa_check_parameters` -/

/-- On entry. -/
def C0c (v : VD) (s : State) : Prop := pcContract.pre s ∧ vdP s = v

theorem frontC : ∀ v s, C0c v s → WP isa (.block Params.entry) s (P0 v) := by
  rintro _ s ⟨h, rfl⟩
  exact pfront_P0 (playOf_ok h) h.1 h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
    (by have := h.2.2.2.2.2.2.1; omega_using [this])

abbrev FTc : List (Prog isa) := TD Params.entry ok1 fail0

theorem runTc : ∀ v s, C0c v s → WP isa (Code.seqL FTc) s fun _ => True := fun _ s h =>
  let ⟨tr, t, e, _⟩ := checkParameters_correct s h.1
  ⟨tr, t, exec_flat.mp e, trivial⟩

theorem s6_keptc : ∀ i ∈ instrs (seg FTc 1 4), dstOf i ≠ some .s6 := by
  have h : (instrs (seg FTc 1 4)).all (fun i => dstOf i != some .s6) = true := by
    rw [← Code.allInstrs_eq]; decide +kernel
  intro i hi
  simpa using List.all_eq_true.mp h i hi

theorem pinsTc4 : Pins (At C0c FTc 4) [.s6] :=
  pins_fix (fun v => [(.s6, v.L.S)]) (fun _ => rfl) fun v u ⟨s₀, t, h₀, e⟩ => by
    rw [take_split FTc (n := 1) (m := 4) (by decide)] at e
    obtain ⟨_, _, u₁, -, e₁, e₂⟩ := exec_seqL_append.mp e
    have h₁ : u₁.gpr .s6 = v.L.S := (at_sem (Φ := C0c) (F := FTc) (n := 1) (M := P0)
      (fun _ _ h => WP.of_flat (c := .block Params.entry) rfl (frontC _ _ h)) ⟨s₀, _, h₀, e₁⟩).1.regs.s6
    exact ⟨(Exec.gpr s6_keptc e₂).trans h₁, trivial⟩

theorem check_rel : RelCT isa (Two C0c) Params.checkParameters fun _ _ => True := by
  refine chain_start (chain_cons runTc (m := 1) (by decide)
    (two_taint _ (pins_mono (pins_a4 fun _ _ h => h.2) fun _ _ h => at_zero_inv h) (by taint_decide)) ?_)
  refine relTD frontC runTc ?_
  refine chain_cons runTc (m := 4) (by decide) (rel_ite_at hTD (zeroTD frontC) ok_rel fail_rel) ?_
  exact two_taint _ pinsTc4 (by taint_decide)

theorem check_ct : ConstantTime isa pcContract.pre pcContract.pub Params.checkParameters :=
  RelCT.constantTime (check_rel.mono (fun s _ ⟨hs, ht, hp⟩ =>
    ⟨vdP s, ⟨hs, rfl⟩, ⟨ht, (vdP_eq hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
      ((List.map_inj_right fun _ _ h => BitVec.eq_of_toNat_eq h).mp hp.2.2.2.2.2.2.2)).symm⟩, hp.1⟩)
    fun _ _ h => h)

end VG.Proof.Dsa.RISCV64.CT
