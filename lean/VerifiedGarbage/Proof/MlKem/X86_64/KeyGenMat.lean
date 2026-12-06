module

public import VerifiedGarbage.Proof.MlKem.X86_64.KgH16Mat
public import VerifiedGarbage.Proof.MlKem.X86_64.DecapsMat
public import VerifiedGarbage.Proof.MlKem.MatrixWiden
public import VerifiedGarbage.Proof.MlKem.X86_64.Sample4Impl
public import VerifiedGarbage.Impl.MlKem.X86_64.Matrix
import VerifiedGarbage.Proof.MlKem.X86_64.Top768
import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
import VerifiedGarbage.Proof.Framework.X86_64.WidenArg
meta import VerifiedGarbage.Proof.MlKem.X86_64.KgH16Mat
meta import VerifiedGarbage.Proof.MlKem.X86_64.DecapsMat
meta import VerifiedGarbage.Proof.MlKem.MatrixWiden
meta import VerifiedGarbage.Proof.MlKem.X86_64.Sample4Impl
meta import VerifiedGarbage.Impl.MlKem.X86_64.Matrix
meta import VerifiedGarbage.Proof.MlKem.X86_64.Top768
meta import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
meta import VerifiedGarbage.Proof.Framework.X86_64.WidenArg

/-!
# ML-KEM-768 on x86-64: key generation keeping the matrix after the key

`keyGenM c` (`Impl/MlKem/X86_64/Matrix.lean`) is, for an implementation that
hashes `ek` in the rows, key generation that copies `Â` after the key and
sets the flag after it (`kemKeyGenH16M`, `KgH16Mat.lean`), proven for
`kem768m`, ML-KEM-768 with the 4616 bytes of the matrix and the flag in `dk`;
for any other, `keygen`, which leaves those bytes as they were. Either way
the bytes after the key on return are a function of `ρ` and of the bytes
there on entry (`kgFsel`), as `Scrubbed.keyGenMatrixWriteBodyContract` states.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.KeyGenMat

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86_64.DecapsMat (kem768m kemWf768m)

/-- The bytes after the key that `keyGenM c` leaves, of `ρ` and of those
there on entry: `Â` and the flag where it keeps them and every `SampleNTT`
succeeds, those on entry otherwise. -/
def kgFsel (c : Callee4) : List Byte → List Byte → List Byte :=
  match c.batchHM16, c.batchP16 with
  | some _, some _ => kgF 3
  | _, _ => fun _ B => B

/-- The body's contract, with the bytes after the key `F` of `ρ` and those
on entry. -/
abbrev bodyKG (F : List Byte → List Byte → List Byte) : Contract isa :=
  Scrubbed.keyGenMatrixWriteBodyContract X86_64.abi 32 F

/-- The code does not depend on the bytes after the key. -/
theorem kemKeyGenH16M_m (c : Callee4) (b : Nat → Prog isa) (p : Prog isa) :
    kemKeyGenH16M kem768m c b p = kemKeyGenH16M kem768w c b p := rfl

/-! ## The checks for `kem768m` -/

theorem kgWf768m : KeyGen.KgWf kem768m.L := by kem_wf kemWf768m

theorem kgH16Wf768m : KeyGenH.KgH16Wf kem768m :=
  { kgWf768m.toKgWfB with
    k3 := by decide, ek := by decide, pr := by decide +kernel, se := by decide +kernel, nt := by decide +kernel,
    hz := by decide +kernel, c0 := by decide +kernel, sd0 := by decide +kernel, sm0 := by decide +kernel,
    cP := by decide +kernel, cp := by decide +kernel, sd := by decide +kernel, sm := by decide +kernel,
    rw := by decide +kernel, flg := by decide +kernel, tS := by decide +kernel, tC := by decide +kernel,
    tH := by decide +kernel }

theorem kgMWf768m : KeyGenH.KgMWf kem768m := by kem_wf

/-- The taint checks of the pieces, which do not depend on the bytes after the key. -/
theorem kgH16T768m : KeyGenH.KgH16T kem768m where
  zT := kgH16T768.zT
  cT := kgH16T768.cT
  sT := kgH16T768.sT
  pT := kgH16T768.pT

private theorem kgRows768m {M : KMul} : KgRowsOk (kgRep M) kem768m.L M := ⟨kgRows768.ntt, kgRows768.row⟩

/-! ## The body's contract, from the one its proof is written against -/

theorem keyGenImpM (hsat : ∃ s, (bodyKG (kgF 3)).pre s) : (keyGenKM kem768m.L).Implies (bodyKG (kgF 3)) where
  pre := by
    sig_implies_pre [Scrubbed.keyGenMatrixWriteBodyContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf,
      keyGenKM, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem768m, kem768w, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen,
      Params.ekLen, Params.dkLen, Params.ctLen, Params.dkMatrixLen, Params.matrixLen, mlKem768]
  post := by
    intro s s' _ h
    sig_post [Scrubbed.keyGenMatrixWriteBodyContract, Scrubbed.keyGenMatrixWritePost, Scrubbed.keyGenPost,
      Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, X86_64.abi, VG.X86_64.argRegs]
    obtain ⟨h₁, h₂⟩ := h
    refine ⟨h₁, h₂, fun _ => ?_⟩
    have e : bytesAt s'.mem (s.gpr .rdx + 2400) 4616 =
        kgF 3 (keyGenRho mlKem768 (bytesAt s.mem (s.gpr .rdi) 32)) (bytesAt s.mem (s.gpr .rdx + 2400) 4616) := h₂
    rw [e]
    exact matrixLeft_kgF mlKem768 _ _
  pub := by
    intro s₁ s₂ _ _ h
    sig_pub [Scrubbed.keyGenMatrixWriteBodyContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf,
      X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
    obtain ⟨h₁, -⟩ := List.append_inj' hb (by simp only [leakRho, List.length_map, Scrubbed.bytesAt_length])
    exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj h₁⟩
  sat := hsat

/-! ## The body -/

/-- The body writes `rsp` nowhere. -/
theorem keyGenM_spSafe (v : Sample4Impl) :
    (Impl.MlKem.X86_64.keyGenM v.callee).all (fun i => !isa.writesSp i) = true := by
  unfold Impl.MlKem.X86_64.keyGenM
  match hb : v.callee.batchHM16, hpb : v.callee.batchP16 with
  | some b, some p =>
    have B := v.batchHM16 b hb
    have P := v.batchP16 p hpb
    kgh_sp v b p B P kgRows768
  | none, _ => exact keyGenSel_sp v (fun _ c S => by s16_sp v c S kpke768) (by s4_sp v)
  | some _, none => exact keyGenSel_sp v (fun _ c S => by s16_sp v c S kpke768) (by s4_sp v)

/-- The body's calls and frames use at most 32 bytes of stack. -/
theorem keyGenM_xd (v : Sample4Impl) : (Impl.MlKem.X86_64.keyGenM v.callee).x86_64Depth ≤ 32 := by
  have h := v.sides.keyGenM
  rw [X86_64.Scrub.calleeSide_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- `keygen`, which leaves the bytes after the key as they were. -/
theorem keyGenSelM_verified (v : Sample4Impl) (hsat : ∃ s, (bodyKG fun _ B => B).pre s)
    (hsp : (kemKeyGenSel kem768w v.callee).all (fun i => !isa.writesSp i) = true)
    (hxd : (kemKeyGenSel kem768w v.callee).x86_64Depth ≤ 32) :
    Verified target (kemKeyGenSel kem768w v.callee) (bodyKG fun _ B => B) :=
  Scrubbed.keyGenMatrixWriteBody_verified argRegions
    (keyGenSel_verified (n := kem768w.L.scr) (Nat.le_refl _) kpke768 v kg16Wf768 kgWf768 keyGenImp768
      (fun _ c S => by s16_ctl v c S kpke768) (by s4_ctl v))
    (fun _ h s => by rw [abi_args_length h (by decide) s]; decide)
    (fun _ _ _ _ he => frame_reserved (SpSafe.of_all hsp) hxd (by decide) he) hsat

/-- `vg_mlkem768_keygen_matrix`'s body, for any implementation. -/
theorem keyGenM_verified (v : Sample4Impl) (hsat : ∃ s, (bodyKG fun _ B => B).pre s) :
    Verified target (Impl.MlKem.X86_64.keyGenM v.callee) (bodyKG (kgFsel v.callee)) := by
  have hsp := keyGenM_spSafe v
  have hxd := keyGenM_xd v
  unfold Impl.MlKem.X86_64.keyGenM at hsp hxd ⊢
  unfold kgFsel
  revert hsp hxd
  match hb : v.callee.batchHM16, hpb : v.callee.batchP16 with
  | some b, some p =>
    intro _ _
    have B := v.batchHM16 b hb
    have P := v.batchP16 p hpb
    have hctl : ctlOk (kemKeyGenH16M kem768w v.callee b p) = true := by kgh_ctl v b p B P kgRows768
    show Verified target (kemKeyGenH16M kem768w v.callee b p) (bodyKG (kgF 3))
    rw [← kemKeyGenH16M_m]
    exact Verified.of_correct
      (kemKeyGenH16M_correct v kgRows768m kgH16Wf768m kgMWf768m hb hpb (by rw [kemKeyGenH16M_m]; exact hctl))
      (kemKeyGenH16M_ct v kgRows768m kgH16Wf768m kgMWf768m kgH16T768m hb hpb) (keyGenImpM hsat)
  | none, _ => exact keyGenSelM_verified v hsat
  | some _, none => exact keyGenSelM_verified v hsat

end VG.Proof.MlKem.X86_64.KeyGenMat
