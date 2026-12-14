module

public import VerifiedGarbage.Proof.Dsa.RISCV64.ParamsCT
public import VerifiedGarbage.Proof.Dsa.RISCV64.ValidateFn
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Bignum.RISCV64.Run
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Framework.Flat
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Dsa.RISCV64.ParamsCT
meta import VerifiedGarbage.Proof.Dsa.RISCV64.ValidateFn
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Bignum.Octets
meta import VerifiedGarbage.Proof.Framework.Flat
meta import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the taint checks of its levels cost more than their imports, and `ValidateVerified`
-- states the result without them

/-!
# DSA public key validation on RISC-V: constant time

`vg_dsa_validate_public_key` (`Prevalidated.validate`) runs `Params.entry`,
then `checkKeyC` with the status 1 or 0, then `restore`. Its public data is
`vdP` (`ParamsCT.lean`), with the key's `3 p_len + q_len` octets, all public.
Its levels are those of a caller of `vg_dsa_check_domain` (`ParamsCT.lean`,
`relTD`), then y's check, whose levels are verification's (`CTParams.lean`)
and whose passing side is the status 1.
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64.CT

open VG VG.RISCV64 VG.RISCV64.Taint VG.Proof.Mont VG.Proof.Bignum.RISCV64
open VG.Impl.Bignum VG.Impl.Bignum.RISCV64 VG.Impl.Dsa.RISCV64 VG.Proof.Dsa.RISCV64
open VG.Proof.Bignum.RISCV64.Pre (Two Pins two_taint)
open VG.Proof.Bignum.RISCV64 (At chain_cons chain_start at_zero_inv)

/-! ## The levels -/

/-- On entry. -/
def C0k (v : VD) (s : State) : Prop := vkContract.pre s ∧ vdP s = v

theorem frontK : ∀ v s, C0k v s → WP isa (.block Params.entry) s (P0 v) := by
  rintro _ s ⟨h, rfl⟩
  exact pfront_P0 (playOf_ok_of h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1) h.1 h.2.1 h.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1 (by have := h.2.2.2.2.2.2.1; omega_using [this])

/-- The public octets name y. -/
theorem kyC0k : ∀ v s, C0k v s → KY v := by
  rintro _ s ⟨h, rfl⟩
  show 3 * (s.gpr .a2).toNat + (s.gpr .a3).toNat ≤ (s.gpr .a1).toNat
  have := h.2.2.2.2.2.2.1
  omega_using [this]

abbrev RKk : Prog isa := andThen (.seq (.block ptrY) checkElem) ok1 fail0

abbrev FTk : List (Prog isa) := TD Params.entry RKk fail0
abbrev FKk : List (Prog isa) := Code.flat RKk

abbrev ΦKk (v : VD) (u : State) : Prop := At C0k FTk 3 v u ∧ u.gpr .a0 = 0
abbrev ΦEyk (v : VD) (u : State) : Prop := At ΦKk FKk 28 v u ∧ u.gpr .a0 = 0

theorem hFKyk : (FKk.drop 28).take 1 = [.ite (.zero .a0) elemOrder (.block [])] := rfl
theorem hFKk : (FKk.drop 29).take 1 = [.ite (.zero .a0) ok1 fail0] := rfl

theorem runTk : ∀ v s, C0k v s → WP isa (Code.seqL FTk) s fun _ => True := fun _ s h =>
  let ⟨tr, t, e, _⟩ := validate_correct s h.1
  ⟨tr, t, exec_flat.mp e, trivial⟩

theorem runKk : ∀ v s, ΦKk v s → WP isa (Code.seqL FKk) s fun _ => True := run_then runTk hTD
theorem runEyk : ∀ v s, ΦEyk v s → WP isa (Code.seqL FE) s fun _ => True := run_then runKk hFKyk

theorem onKk : ∀ v u, ΦKk v u → SK v u := fun _ _ h =>
  let m := semTDok frontK h
  ⟨m.1, m.2.1, m.2.2, at_pure kyC0k h.1⟩

/-! ## The levels' relations -/

theorem Kk_rel : RelCT isa (Two ΦKk) RKk fun _ _ => True := by
  refine chain_start (chain_cons runKk (m := 1) (by decide)
    (two_taint _ (pinsL rfl (pinsK_0 onKk)) (by taint_decide)) ?_)
  refine chain_cons runKk (m := 28) (by decide) (two_taint _ (pinsL rfl (pinsK_1 onKk)) (by taint_decide)) ?_
  refine chain_cons runKk (m := 29) (by decide) (rel_ite_at hFKyk (zeroL rfl (zeroEy onKk))
    (eo_rel runEyk fun _ _ h => semEy onKk ⟨atL rfl h.1, h.2⟩) nil_rel) ?_
  exact chain_cons runKk (m := 30) (by decide) (rel_ite_at hFKk (zeroL rfl (zeroK onKk)) ok_rel fail_rel) nil_rel

theorem s6_keptk : ∀ i ∈ instrs (seg FTk 1 4), dstOf i ≠ some .s6 := by
  have h : (instrs (seg FTk 1 4)).all (fun i => dstOf i != some .s6) = true := by
    rw [← Code.allInstrs_eq]; decide +kernel
  intro i hi
  simpa using List.all_eq_true.mp h i hi

theorem pinsTk4 : Pins (At C0k FTk 4) [.s6] :=
  pins_fix (fun v => [(.s6, v.L.S)]) (fun _ => rfl) fun v u ⟨s₀, t, h₀, e⟩ => by
    rw [take_split FTk (n := 1) (m := 4) (by decide)] at e
    obtain ⟨_, _, u₁, -, e₁, e₂⟩ := exec_seqL_append.mp e
    have h₁ : u₁.gpr .s6 = v.L.S := (at_sem (Φ := C0k) (F := FTk) (n := 1) (M := P0)
      (fun _ _ h => WP.of_flat (c := .block Params.entry) rfl (frontK _ _ h)) ⟨s₀, _, h₀, e₁⟩).1.regs.s6
    exact ⟨(Exec.gpr s6_keptk e₂).trans h₁, trivial⟩

theorem validate_rel : RelCT isa (Two C0k) Prevalidated.validate fun _ _ => True := by
  refine chain_start (chain_cons runTk (m := 1) (by decide)
    (two_taint _ (pins_mono (pins_a4 fun _ _ h => h.2) fun _ _ h => at_zero_inv h) (by taint_decide)) ?_)
  refine relTD frontK runTk ?_
  refine chain_cons runTk (m := 4) (by decide) (rel_ite_at hTD (zeroTD frontK) Kk_rel fail_rel) ?_
  exact two_taint _ pinsTk4 (by taint_decide)

/-- The key's public octets are all of them. -/
theorem leak_all {s : State} (hs : vkContract.pre s) :
    Spec.Dsa.publicBytesLeak (s.gpr .a2).toNat (s.gpr .a3).toNat
        (Spec.Rsa.bytesAt s.mem (s.gpr .a0) (s.gpr .a1).toNat) =
      (Spec.Rsa.bytesAt s.mem (s.gpr .a0) (s.gpr .a1).toNat).map (·.toNat) := by
  have := hs.2.2.2.2.2.2.1
  rw [Spec.Dsa.publicBytesLeak, List.take_of_length_le (by rw [VG.Proof.Bignum.bytesAt_length]; omega_using [this])]

theorem validate_ct : ConstantTime isa vkContract.pre vkContract.pub Prevalidated.validate :=
  RelCT.constantTime (validate_rel.mono (fun s _ ⟨hs, ht, hp⟩ =>
    ⟨vdP s, ⟨hs, rfl⟩, ⟨ht, (vdP_eq hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
      ((List.map_inj_right fun _ _ h => BitVec.eq_of_toNat_eq h).mp
        ((leak_all hs).symm.trans (hp.2.2.2.2.2.2.2.trans (leak_all ht))))).symm⟩, hp.1⟩)
    fun _ _ h => h)

end VG.Proof.Dsa.RISCV64.CT
