module

public import VerifiedGarbage.Proof.MlKem.X86_64.DcMat16
public import VerifiedGarbage.Proof.MlKem.MatrixWiden
public import VerifiedGarbage.Proof.MlKem.X86_64.Sample4Impl
public import VerifiedGarbage.Impl.MlKem.X86_64.Matrix
public import VerifiedGarbage.Proof.Framework.X86_64.FlagBranch
import VerifiedGarbage.Proof.MlKem.X86_64.Top768
import VerifiedGarbage.Proof.MlKem.X86_64.Instances
import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.WidenArg

/-!
# ML-KEM-768 on x86-64: decapsulation with the matrix kept after the key

`decapsM c` (`Impl/MlKem/X86_64/Matrix.lean`) reads the flag after the
matrix in `dk` (`testWord`) and, where it is set, decapsulates with the `Â`
it finds there (`kemDecapsMat`, `DcMat16.lean`), and otherwise as `decaps`.
`MatrixGiven` says that the flag is 0 or that `Â` is there with the flag 1
(`MatrixOf`): so where the word is at least 1, `Â` is there. The flag is
part of what the contract leaks, so two runs with the same public data take
the same branch.

The code that reads `Â` is proven against `decapsKM` (`DcMat16.lean`) for
`kem768m`, ML-KEM-768 with the 4616 bytes of the matrix and the flag after
the key, which the code does not depend on (`kemDecapsMat_m`). No state is
shown to hold a matrix sampled from its `ρ`, which would mean running
`SampleNTT` in the kernel: the branch takes that code's correctness and
constant time alone (`entryBranchC`), its contract's precondition following
from the function's where the flag is set.
-/

-- separate module: only the decapsulation with the matrix kept imports it

@[expose] public section

namespace VG.Proof.MlKem.X86_64.DecapsMat

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.X86_64.RegUpd
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-! ## ML-KEM-768 with the matrix after the key -/

/-- ML-KEM-768's layout, with the 4616 bytes of `Â` and the flag after the
key that decapsulation may read. -/
def kem768m : Kem16 := { kem768w with L := { kem768w.L with dkX := 4616 } }

/-- The code does not depend on the bytes after the key. -/
theorem kemDecapsMat_m (c : Callee4) : kemDecapsMat kem768m c = kemDecapsMat kem768w c := rfl

theorem kpke768m : KpkeOk kem768m.L :=
  ⟨KpkeOk.k768.kg, KpkeOk.k768.enc, KpkeOk.k768.dec⟩

theorem kemWf768m : KemWf kem768m.L := by kem_wf

theorem dm768 : DcMat.DmWf kem768m := by kem_wf kemWf768m

/-! ## The body's contract, from the one its proof is written against -/

/-- The body's contract, with `P` of `ρ` and the bytes after the key. -/
abbrev bodyK (P : List Byte → List Byte → Prop) : Contract isa :=
  Scrubbed.decapsMatrixBodyContract X86_64.abi 32 P

theorem matPre : ∀ s, (bodyK (MatrixOf mlKem768)).pre s → (decapsKM kem768m.L).pre s := by
  sig_implies_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
    decapsKM, decapsK, Decaps.dcDk, Decaps.dcTail, X86_64.abi, VG.X86_64.argRegs, kem768m, kem768w, kem768,
    Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, Params.dkMatrixLen,
    Params.matrixLen, mlKem768]

theorem matPost : ∀ s s', (bodyK (MatrixOf mlKem768)).pre s → (decapsKM kem768m.L).post s s' →
    (bodyK (MatrixOf mlKem768)).post s s' := by
  sig_implies_post [Scrubbed.decapsMatrixBodyContract, Scrubbed.decapsPost, Spec.MlKem.decapsMatrixSig,
    Spec.MlKem.decapsMatrixSigOf, decapsKM, decapsK, X86_64.abi, VG.X86_64.argRegs, kem768m, kem768w, kem768,
    Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, Params.dkMatrixLen,
    Params.matrixLen, mlKem768]

theorem matPub : ∀ s₁ s₂, (bodyK (MatrixOf mlKem768)).pre s₁ → (bodyK (MatrixOf mlKem768)).pre s₂ →
    (bodyK (MatrixOf mlKem768)).pub s₁ s₂ → (decapsKM kem768m.L).pub s₁ s₂ := by
  intro s₁ s₂ _ _ h
  sig_pub [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
    X86_64.abi, VG.X86_64.argRegs] at h
  obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
  obtain ⟨h₁, h₂⟩ := List.append_inj' hb (by simp only [leakRho, List.length_map, Scrubbed.bytesAt_length])
  exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj h₁, map_toNat_inj h₂⟩

/-- The code that reads `Â` meets the body's contract for `Â` given, in
constant time: its precondition need not be shown to hold of any state. -/
theorem matC (v : Sample4Impl) :
    (∀ s, (bodyK (MatrixOf mlKem768)).pre s → ∃ t s', Exec isa (kemDecapsMat kem768w v.callee) s t s' ∧
      target.abiPreserved s s' ∧ (bodyK (MatrixOf mlKem768)).post s s') ∧
    ConstantTime isa (bodyK (MatrixOf mlKem768)).pre (bodyK (MatrixOf mlKem768)).pub
      (kemDecapsMat kem768w v.callee) := by
  rw [← kemDecapsMat_m]
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_⟩
  · obtain ⟨t, s', e, a, q⟩ := kemDecapsMat_correct kpke768m v dm768
      (by s4_ctl v <;> first | exact kpke768m.dec.ctl | exact kpke768m.enc.ctl) s (matPre s hs)
    exact ⟨t, s', e, a, matPost s s' hs q⟩
  · exact kemDecapsMat_ct kpke768m v dm768 s₁ s₂ t₁ t₂ s₁' s₂' (matPre _ h₁) (matPre _ h₂)
      (matPub _ _ h₁ h₂ hp) e₁ e₂

/-! ## The flag -/

/-- The flag word at `rdi + 7008`. -/
abbrev flagW (s : State) : Nat := (s.mem.readW (s.gpr .rdi + 7008) 64).toNat

theorem testWord_run (s : State) (hin : InRegions (s.rd ++ s.wr) (s.gpr .rdi + 7008) 8) :
    ∃ u, execBlock isa (testWord 7008 1) s = some (u, [.addr (s.gpr .rdi + 7008)]) ∧ Same s u ∧
      eval .ae u = some (decide (1 ≤ flagW s)) := by
  have ea : s.ea { base := .rdi, disp := ((7008 : Nat) : Int) } = s.gpr .rdi + 7008 := rfl
  refine ⟨?u, ?h1, ⟨?h2, ?h3, ?h4, ?h5, ?h6⟩, ?h7⟩
  case h1 =>
    simp only [execBlock, testWord, reduceExec, readSrc, ea, addrs, srcAddrs, State.load64, hin, ↓reduceIte]
    rfl
  case h3 => rfl
  case h4 => rfl
  case h5 => rfl
  case h6 => rfl
  case h2 =>
    intro r hr
    simp only [gpr_arithFlags, gpr_setReg, hr, ↓reduceIte]
  case h7 =>
    simp only [eval, cf_arithFlags, gpr_setReg, ↓reduceIte, Option.map_some]
    have e : ((BitVec.ofNat 32 1).signExtend 64).toNat = 1 := rfl
    simp only [e, Option.some.injEq]
    simp only [← decide_not, Nat.not_lt]

/-- `ρ` of the key at `rdi`. -/
abbrev rhoOf (s : State) : List Byte := dkRho mlKem768 (bytesAt s.mem (s.gpr .rdi) 2400)
/-- The bytes after the key at `rdi`. -/
abbrev tailOf (s : State) : List Byte := bytesAt s.mem (s.gpr .rdi + 2400) 4616

theorem bodyPre_mono {P Q : List Byte → List Byte → Prop} {s : State} (h : (bodyK P).pre s)
    (hq : P (rhoOf s) (tailOf s) → Q (rhoOf s) (tailOf s)) : (bodyK Q).pre s := by
  sig_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
    X86_64.abi, VG.X86_64.argRegs] at h ⊢
  iterate 20 (refine ⟨h.1, ?_⟩; replace h := h.2)
  exact hq h

/-- From the body's precondition: the flag word is readable, and `P` holds. -/
theorem bodyPre_flag {P : List Byte → List Byte → Prop} {s : State} (h : (bodyK P).pre s) :
    InRegions (s.rd ++ s.wr) (s.gpr .rdi + 7008) 8 ∧ P (rhoOf s) (tailOf s) := by
  sig_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
    X86_64.abi, VG.X86_64.argRegs, Params.dkMatrixLen, Params.dkLen, Params.matrixLen, mlKem768] at h
  refine ⟨⟨_, List.mem_append_left _ (by rw [h.2.1]; exact List.mem_cons_self ..), ?_⟩, ?_⟩
  · simp only [Region.Contains]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have h1 : (7008 : BitVec 64).toNat = 7008 := rfl
    omega
  · iterate 20 (replace h := h.2)
    exact h

/-- Byte `4608 + i` of the bytes after the key is byte `i` of the flag word. -/
theorem tail_byte (s : State) {i : Nat} (hi : i < 8) :
    (tailOf s)[4608 + i]? = some (s.mem (s.gpr .rdi + 7008 + BitVec.ofNat 64 i)) := by
  rw [tailOf, bytesAt, List.getElem?_map, List.getElem?_range (by omega_using [hi]), Option.map_some,
    BitVec.add_assoc, BitVec.add_assoc]
  refine congrArg (fun a => some (s.mem (s.gpr .rdi + a))) (BitVec.eq_of_toNat_eq ?_)
  have e₁ : (7008 : BitVec 64).toNat = 7008 := rfl
  have e₂ : (2400 : BitVec 64).toNat = 2400 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, e₁, e₂]
  omega_using [hi]

theorem zeroW (a : Addr) : Mem.readW (fun _ => 0) a 64 = 0 := by
  rw [Mem.readW, read_zero]
  have z (w : Nat) : (0 : BitVec w).toNat = 0 := BitVec.toNat_zero
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, z, Nat.zero_mod])

/-- Where the flag after the matrix is zero, the flag word is. -/
theorem flagW_zero {s : State} (h : MatrixFlagZero mlKem768 (tailOf s)) : flagW s = 0 := by
  have e : s.mem.readW (s.gpr .rdi + 7008) 64 = Mem.readW (fun _ => 0) (s.gpr .rdi + 7008) 64 :=
    Mem.readW_congr fun i hi => by
      have hb := tail_byte s (i := i) (by omega_using [hi])
      have hz : (tailOf s)[4608 + i]? = some 0 := by
        rw [← List.getElem?_drop]
        simp only [MatrixFlagZero, Params.matrixLen, mlKem768] at h
        rw [h, List.getElem?_replicate, ite_eq_left (by omega_using [hi])]
      rw [hb] at hz
      exact Option.some.inj hz
  rw [flagW, e, zeroW]
  rfl

/-- States with the same bytes after the key, at the same `rdi`, have the same flag word. -/
theorem flagW_eq {s s' : State} (hr : s.gpr .rdi = s'.gpr .rdi) (h : tailOf s = tailOf s') :
    flagW s = flagW s' := by
  rw [flagW, flagW, ← hr, Mem.readW_congr fun i hi => ?_]
  have h₁ := tail_byte s (i := i) (by omega_using [hi])
  have h₂ := tail_byte s' (i := i) (by omega_using [hi])
  rw [h, h₂, ← hr] at h₁
  exact (Option.some.inj h₁).symm

/-- Two runs with the same public data under the body's contract have the
same `rdi` and the same bytes after the key. -/
theorem bodyPub {P : List Byte → List Byte → Prop} {s s' : State} (h : (bodyK P).pub s s') :
    s.gpr .rdi = s'.gpr .rdi ∧ tailOf s = tailOf s' := by
  sig_pub [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
    X86_64.abi, VG.X86_64.argRegs] at h
  obtain ⟨-, hb, hdi, -⟩ := h
  exact ⟨hdi, map_toNat_inj (List.append_inj' hb
    (by simp only [leakRho, List.length_map, Scrubbed.bytesAt_length])).2⟩

/-! ## The body -/

/-- The body with 16-bit polynomials: `Â` read from `dk` where the flag is
set, sampled where it is not. -/
theorem onWord_verified (v : Sample4Impl) (hsat : ∃ s, (bodyK (MatrixGiven mlKem768)).pre s) :
    Verified target (onWord 7008 1 (kemDecapsMat kem768w v.callee) (decaps v.callee))
      (bodyK (MatrixGiven mlKem768)) := by
  have h₂ := Scrubbed.decapsMatrixBody_verified argRegions (decaps_verified v) hsat
  have run (s : State) (hs : (bodyK (MatrixGiven mlKem768)).pre s) := testWord_run s (bodyPre_flag hs).1
  refine Verified.entryBranchC (k₁ := bodyK (MatrixOf mlKem768)) (k₂ := bodyK (MatrixGiven mlKem768))
    (p := fun s => decide (1 ≤ flagW s)) (fun s => [.addr (s.gpr .rdi + 7008)]) (matC v) ⟨h₂.1, h₂.2.1⟩
    (fun s hs => ?_) ?_ hsat
  · obtain ⟨u, e, hS, ev⟩ := run s hs
    refine ⟨u, e, ev, fun hp => ⟨(pre_same hS).mpr (bodyPre_mono hs fun hg => ?_),
        fun s' a q => ⟨hS.abi a, (post_same hS).mp q⟩⟩,
      fun _ => ⟨(pre_same hS).mpr hs, fun s' a q => ⟨hS.abi a, (post_same hS).mp q⟩⟩⟩
    rcases hg with hz | hm
    · rw [flagW_zero hz] at hp
      exact absurd hp (by decide)
    · exact hm
  · intro s s' u u' hs hs' hq e e'
    obtain ⟨u₀, e₀, hS, -⟩ := run s hs
    obtain ⟨u₀', e₀', hS', -⟩ := run s' hs'
    rw [e₀] at e; rw [e₀'] at e'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e')
    obtain ⟨hr, ht⟩ := bodyPub hq
    exact ⟨by rw [hr], by rw [flagW_eq hr ht], fun _ => (pub_same hS hS').mpr hq,
      fun _ => (pub_same hS hS').mpr hq⟩

/-- `vg_mlkem768_decaps_matrix`'s body, for any implementation. -/
theorem decapsM_verified (v : Sample4Impl) (hsat : ∃ s, (bodyK (MatrixGiven mlKem768)).pre s) :
    Verified target (Impl.MlKem.X86_64.decapsM v.callee) (bodyK (MatrixGiven mlKem768)) := by
  unfold Impl.MlKem.X86_64.decapsM
  split
  · exact onWord_verified v hsat
  · exact Scrubbed.decapsMatrixBody_verified argRegions (decaps_verified v) hsat

/-- The body writes `rsp` nowhere. -/
theorem decapsM_spSafe (v : Sample4Impl) :
    (Impl.MlKem.X86_64.decapsM v.callee).all (fun i => !isa.writesSp i) = true := by
  unfold Impl.MlKem.X86_64.decapsM
  split
  · have h₁ : (kemDecapsMat kem768w v.callee).all (fun i => !isa.writesSp i) = true := by
      s4_sp v <;> first | exact kpke768.dec.sp | exact kpke768.enc.sp
    simp only [onWord, Code.iteCold, Code.all, h₁, decaps_spSafe v, Bool.and_true]
    rfl
  · exact decaps_spSafe v

/-- The body's calls and frames use at most 32 bytes of stack. -/
theorem decapsM_xd (v : Sample4Impl) : (Impl.MlKem.X86_64.decapsM v.callee).x86_64Depth ≤ 32 := by
  have h := v.sides.decapsM
  rw [X86_64.Scrub.calleeSide_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

end VG.Proof.MlKem.X86_64.DecapsMat
