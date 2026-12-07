module

public import VerifiedGarbage.Proof.MlKem.X86_64.KgH16Mat
public import VerifiedGarbage.Proof.MlKem.X86_64.KgMat
public import VerifiedGarbage.Proof.MlKem.X86_64.Narrow
public import VerifiedGarbage.Proof.MlKem1024.X86_64.Top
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
meta import VerifiedGarbage.Proof.MlKem.X86_64.KgMat
meta import VerifiedGarbage.Proof.MlKem.X86_64.Narrow
meta import VerifiedGarbage.Proof.MlKem1024.X86_64.Top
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
# ML-KEM on x86-64: key generation keeping the matrix after the key

`keyGenM c` and `keyGen1024M c` (`Impl/MlKem/X86_64/Matrix.lean`) are key
generation that copies `Â` after the key and sets the flag after it
(`keepMat`, `KgMat.lean`) wherever the implementation samples it as 16-bit
polynomials (`keyGenKeeps`), and `keygen`, which leaves those bytes as they
were, otherwise. Either way the bytes after the key on return are a function
of `ρ` and of the bytes there on entry (`kgFsel`), as
`Scrubbed.keyGenMatrixWriteBodyContract` and
`Scrubbed.keyGenMatrix1024WriteBodyContract` state.

The proofs are those of `KgMat.lean` and `KgH16Mat.lean`, for any parameter
set, run for `kem768m` and `kem1024m` (`DecapsMat.lean`), the layouts with
the `512 k² + 8` bytes of the matrix and the flag in `dk`, which the code
does not depend on. ML-KEM-1024's, as its key generation's, against the
first `scr16` bytes of `scratch` (`keyGen16M_narrow`), which is all its
code writes there.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.KeyGenMat

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86_64.DecapsMat (kem768m kemWf768m kpke768m kem1024m kpke1024m kemWf1024mn)

/-! ## For any parameter set -/

/-- The bytes after the key that key generation keeping `Â` where it `keeps`
leaves, of `ρ` and of those there on entry: `Â` and the flag where it keeps
them and every `SampleNTT` succeeds, those on entry otherwise. -/
def kgFsel (k : Nat) (keeps : Bool) : List Byte → List Byte → List Byte :=
  if keeps then kgF k else fun _ B => B

theorem kgFsel_true (k : Nat) : kgFsel k true = kgF k := rfl
theorem kgFsel_false (k : Nat) : kgFsel k false = fun _ B => B := rfl

theorem keyGenKM_pre {L : Kem} {n : Nat} (hn : n ≤ L.scr) {s : State} (hs : (keyGenKM L).pre s) :
    (keyGenKM (narrowL L n)).pre
      (s.withRegions s.rd [⟨s.gpr .rsi, L.ekLen⟩, ⟨s.gpr .rdx, L.dkLen + L.dkX⟩, ⟨s.gpr .rcx, n⟩]) :=
  keyGenK_pre hn hs

/-- `keyGenKM` of the first `n` bytes of `scratch`, widened to all of it. -/
theorem keyGenKM_widen {L : Kem} {n : Nat} (hn : n ≤ L.scr) {c : Prog isa}
    (h : Verified target c (keyGenKM (narrowL L n))) (hsat : ∃ s, (keyGenKM L).pre s) :
    Verified target c (keyGenKM L) :=
  X86_64.Verified.widen h (fun s => [⟨s.gpr .rsi, L.ekLen⟩, ⟨s.gpr .rdx, L.dkLen + L.dkX⟩, ⟨s.gpr .rcx, n⟩])
    (fun _ hs => keyGenKM_pre hn hs) (fun _ hs => by rw [hs.2.1]; exact prefix3 hn)
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) hsat

/-- Key generation with 16-bit polynomials keeping `Â`, against the contract
of `K` with the first `n` bytes of `scratch`. -/
theorem keyGen16M_narrow {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (W16 : KeyGen16.Kg16Wf (narrowK K n)) (WM : KeyGenM.KgMWf (narrowK K n) (KeyGen16.restWs (narrowK K n)))
    {m : String} {c : Prog isa} (hs : v.callee.s16 = some (m, c))
    (hctl : ctlOk (kemKeyGen16M K v.callee (m, c)) = true) (hsat : ∃ s, (keyGenKM K.L).pre s) :
    Verified target (kemKeyGen16M K v.callee (m, c)) (keyGenKM (narrowL K.L n)) :=
  Verified.of_correct (kemKeyGen16M_correct (K := narrowK K n) (hK.narrow n) v W16 WM hs hctl)
    (kemKeyGen16M_ct (K := narrowK K n) (hK.narrow n) v W16 WM hs)
    (.refl (hsat.elim fun _ hs => ⟨_, keyGenKM_pre hn hs⟩))

/-- Key generation with 16-bit polynomials keeping `Â` leaves `scratch` from
its `n`-th byte on as it was. -/
theorem keyGen16M_keep {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (W16 : KeyGen16.Kg16Wf (narrowK K n)) (WM : KeyGenM.KgMWf (narrowK K n) (KeyGen16.restWs (narrowK K n)))
    {m : String} {c : Prog isa} (hs : v.callee.s16 = some (m, c))
    (hctl : ctlOk (kemKeyGen16M K v.callee (m, c)) = true) (hsp : SpSafe (kemKeyGen16M K v.callee (m, c)))
    (hd : (kemKeyGen16M K v.callee (m, c)).x86_64Depth ≤ 32) {s : State} (hp : (keyGenKM K.L).pre s)
    {t : List Leak} {s' : State} (he : Exec isa (kemKeyGenSelM K v.callee) s t s') {i : Nat} (hi : n ≤ i)
    (hil : i < K.L.scr) : s'.mem (s.gpr .rcx + BitVec.ofNat 64 i) = s.mem (s.gpr .rcx + BitVec.ofNat 64 i) := by
  unfold kemKeyGenSelM at he
  rw [hs] at he
  obtain ⟨-, hwr, -, -, -, -, d5, d6, -, -, -, -, -, -, -, b4, -, -, -, o4⟩ := id hp
  refine verified_keepTail (keyGen16M_narrow hn hK v W16 WM hs hctl ⟨s, hp⟩) hsp hd (keyGenKM_pre hn hp)
    (by rw [hwr]; exact prefix3 hn) he o4 (fun r hr => ?_) b4 hi hil
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr d5
  · exact .inr d6
  · exact .inl rfl

/-! ## ML-KEM-768 -/

/-- The body's contract, with the bytes after the key `F` of `ρ` and those
on entry. -/
abbrev bodyKG (F : List Byte → List Byte → List Byte) : Contract isa :=
  Scrubbed.keyGenMatrixWriteBodyContract X86_64.abi 32 F

/-- The code does not depend on the bytes after the key. -/
theorem kemKeyGenH16M_m (c : Callee4) (b : Nat → Prog isa) (p : Prog isa) :
    kemKeyGenH16M kem768m c b p = kemKeyGenH16M kem768w c b p := rfl

theorem kemKeyGen16M_m (c : Callee4) (p : String × Prog isa) :
    kemKeyGen16M kem768m c p = kemKeyGen16M kem768w c p := rfl

theorem kemKeyGen16M_m1024 (c : Callee4) (p : String × Prog isa) :
    kemKeyGen16M kem1024m c p = kemKeyGen16M VG.Impl.MlKem1024.X86_64.kem1024w c p := rfl

theorem kgWf768m : KeyGen.KgWf kem768m.L := by kem_wf kemWf768m

theorem kg16Wf768m : KeyGen16.Kg16Wf kem768m := by kem_wf kemWf768m

theorem kgH16Wf768m : KeyGenH.KgH16Wf kem768m :=
  { kgWf768m.toKgWfB with
    k3 := by decide, ek := by decide, pr := by decide +kernel, se := by decide +kernel, nt := by decide +kernel,
    hz := by decide +kernel, c0 := by decide +kernel, sd0 := by decide +kernel, sm0 := by decide +kernel,
    cP := by decide +kernel, cp := by decide +kernel, sd := by decide +kernel, sm := by decide +kernel,
    rw := by decide +kernel, flg := by decide +kernel, tS := by decide +kernel, tC := by decide +kernel,
    tH := by decide +kernel }

theorem kgMWf768m : KeyGenM.KgMWf kem768m (KeyGenH.tailWs kem768m.L) := by kem_wf

theorem kgMWf768s : KeyGenM.KgMWf kem768m (KeyGen16.restWs kem768m) := by kem_wf

/-- The taint checks of the pieces, which do not depend on the bytes after the key. -/
theorem kgH16T768m : KeyGenH.KgH16T kem768m where
  zT := kgH16T768.zT
  cT := kgH16T768.cT
  sT := kgH16T768.sT
  pT := kgH16T768.pT

private theorem kgRows768m {M : KMul} : KgRowsOk (kgRep M) kem768m.L M := ⟨kgRows768.ntt, kgRows768.row⟩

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

/-- The body writes `rsp` nowhere. -/
theorem keyGenM_spSafe (v : Sample4Impl) :
    (Impl.MlKem.X86_64.keyGenM v.callee).all (fun i => !isa.writesSp i) = true := by
  unfold Impl.MlKem.X86_64.keyGenM
  match hb : v.callee.batchHM16, hpb : v.callee.batchP16 with
  | some b, some p =>
    have B := v.batchHM16 b hb
    have P := v.batchP16 p hpb
    kgh_sp v b p B P kgRows768
  | none, _ | some _, none =>
    unfold kemKeyGenSelM
    match hs : v.callee.s16 with
    | some (_, c) => have S := v.s16 _ c hs; s16_sp v c S kpke768
    | none => s4_sp v

/-- The body's calls and frames use at most 32 bytes of stack. -/
theorem keyGenM_xd (v : Sample4Impl) : (Impl.MlKem.X86_64.keyGenM v.callee).x86_64Depth ≤ 32 := by
  have h := v.sides.keyGenM
  rw [X86_64.Scrub.calleeSide_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- `vg_mlkem768_keygen_matrix`'s body, for any implementation. -/
theorem keyGenM_verified (v : Sample4Impl) (hsat : ∃ s, (bodyKG fun _ B => B).pre s) :
    Verified target (Impl.MlKem.X86_64.keyGenM v.callee) (bodyKG (kgFsel 3 (keyGenKeeps v.callee))) := by
  have hsp := keyGenM_spSafe v
  have hxd := keyGenM_xd v
  unfold Impl.MlKem.X86_64.keyGenM at hsp hxd ⊢
  revert hsp hxd
  match hb : v.callee.batchHM16, hpb : v.callee.batchP16 with
  | some b, some p =>
    intro _ _
    dsimp only
    have hk : keyGenKeeps v.callee = true := by unfold keyGenKeeps; rw [hb, hpb]
    rw [hk, kgFsel_true]
    have B := v.batchHM16 b hb
    have P := v.batchP16 p hpb
    have hctl : ctlOk (kemKeyGenH16M kem768w v.callee b p) = true := by kgh_ctl v b p B P kgRows768
    rw [← kemKeyGenH16M_m]
    exact Verified.of_correct
      (kemKeyGenH16M_correct v kgRows768m kgH16Wf768m kgMWf768m hb hpb (by rw [kemKeyGenH16M_m]; exact hctl))
      (kemKeyGenH16M_ct v kgRows768m kgH16Wf768m kgMWf768m kgH16T768m hb hpb) (keyGenImpM hsat)
  | none, _ | some _, none =>
    intro hsp hxd
    dsimp only at hsp hxd ⊢
    have hk : keyGenKeeps v.callee = v.callee.s16.isSome := by unfold keyGenKeeps; rw [hb, hpb]
    rw [hk]
    unfold kemKeyGenSelM at hsp hxd ⊢
    revert hsp hxd
    match hs : v.callee.s16 with
    | some (m, c) =>
      intro _ _
      dsimp only
      rw [Option.isSome_some, kgFsel_true, ← kemKeyGen16M_m]
      have S := v.s16 m c hs
      exact Verified.of_correct (kemKeyGen16M_correct kpke768m v kg16Wf768m kgMWf768s hs
          (by rw [kemKeyGen16M_m]; s16_ctl v c S kpke768))
        (kemKeyGen16M_ct kpke768m v kg16Wf768m kgMWf768s hs) (keyGenImpM hsat)
    | none =>
      intro hsp hxd
      dsimp only at hsp hxd ⊢
      rw [Option.isSome_none, kgFsel_false]
      exact Scrubbed.keyGenMatrixWriteBody_verified argRegions
        (Verified.of_correct (kemKeyGen_correct v kgWf768 (by s4_ctl v)) (kemKeyGen_ct v kgWf768) keyGenImp768)
        (fun _ h s => by rw [abi_args_length h (by decide) s]; decide)
        (fun _ _ _ _ he => frame_reserved (SpSafe.of_all hsp) hxd (by decide) he) hsat

/-! ## ML-KEM-1024 -/

open VG.Proof.MlKem1024.X86_64 (scr16 kpke1024 kgWf1024 keyGenImp1024 mat1024_ctl mat1024_sp mat1024_xd)
open VG.Impl.MlKem1024.X86_64 (kem1024w)

/-- The body's contract, with the bytes after the key `F` of `ρ` and those
on entry. -/
abbrev bodyKG1024 (F : List Byte → List Byte → List Byte) : Contract isa :=
  Scrubbed.keyGenMatrix1024WriteBodyContract X86_64.abi 32 F

theorem kg16Wf1024m : KeyGen16.Kg16Wf (narrowK kem1024m scr16) := by kem_wf kemWf1024mn

theorem kgMWf1024m : KeyGenM.KgMWf (narrowK kem1024m scr16) (KeyGen16.restWs (narrowK kem1024m scr16)) := by kem_wf

theorem keyGen16M_1024_ctl (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    ctlOk (kemKeyGen16M kem1024w v.callee (m, c)) = true := by
  s16_ctl v c S kpke1024
  all_goals exact mat1024_ctl v m S

theorem keyGen16M_1024_sp (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    (kemKeyGen16M kem1024w v.callee (m, c)).all (fun i => !isa.writesSp i) = true := by
  s16_sp v c S kpke1024
  all_goals exact mat1024_sp v m S

theorem keyGenImpM1024 (hsat : ∃ s, (bodyKG1024 (kgF 4)).pre s) :
    (keyGenKM kem1024m.L).Implies (bodyKG1024 (kgF 4)) where
  pre := by
    sig_implies_pre [Scrubbed.keyGenMatrix1024WriteBodyContract, Spec.MlKem1024.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, keyGenKM, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem1024m, kem1024w,
      VG.Impl.MlKem1024.X86_64.kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen,
      Params.ekLen, Params.dkLen, Params.ctLen, Params.dkMatrixLen, Params.matrixLen, mlKem1024]
  post := by
    intro s s' _ h
    sig_post [Scrubbed.keyGenMatrix1024WriteBodyContract, Scrubbed.keyGenMatrix1024WritePost, Scrubbed.keyGen1024Post,
      Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, X86_64.abi, VG.X86_64.argRegs]
    obtain ⟨h₁, h₂⟩ := h
    refine ⟨h₁, h₂, fun _ => ?_⟩
    have e : bytesAt s'.mem (s.gpr .rdx + 3168) 8200 =
        kgF 4 (keyGenRho mlKem1024 (bytesAt s.mem (s.gpr .rdi) 32)) (bytesAt s.mem (s.gpr .rdx + 3168) 8200) := h₂
    rw [e]
    exact matrixLeft_kgF mlKem1024 _ _
  pub := by
    intro s₁ s₂ _ _ h
    sig_pub [Scrubbed.keyGenMatrix1024WriteBodyContract, Spec.MlKem1024.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
    obtain ⟨h₁, -⟩ := List.append_inj' hb (by simp only [leakRho, List.length_map, Scrubbed.bytesAt_length])
    exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj h₁⟩
  sat := hsat

/-- The body writes `rsp` nowhere. -/
theorem keyGen1024M_spSafe (v : Sample4Impl) :
    (Impl.MlKem.X86_64.keyGen1024M v.callee).all (fun i => !isa.writesSp i) = true := by
  unfold Impl.MlKem.X86_64.keyGen1024M kemKeyGenSelM
  match hs : v.callee.s16 with
  | some (m, c) => exact keyGen16M_1024_sp v m (v.s16 m c hs)
  | none => s4_sp v

/-- The body's calls and frames use at most 32 bytes of stack. -/
theorem keyGen1024M_xd (v : Sample4Impl) : (Impl.MlKem.X86_64.keyGen1024M v.callee).x86_64Depth ≤ 32 := by
  have h := v.sides.keyGen1024M
  rw [X86_64.Scrub.calleeSide_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- `vg_mlkem1024_keygen_matrix`'s body, for any implementation. -/
theorem keyGen1024M_verified (v : Sample4Impl) (hsat : ∃ s, (bodyKG1024 fun _ B => B).pre s) :
    Verified target (Impl.MlKem.X86_64.keyGen1024M v.callee) (bodyKG1024 (kgFsel 4 v.callee.s16.isSome)) := by
  have hsp := keyGen1024M_spSafe v
  have hxd := keyGen1024M_xd v
  unfold Impl.MlKem.X86_64.keyGen1024M kemKeyGenSelM at hsp hxd ⊢
  revert hsp hxd
  match hs : v.callee.s16 with
  | some (m, c) =>
    intro _ _
    dsimp only
    rw [Option.isSome_some, kgFsel_true, ← kemKeyGen16M_m1024]
    have S := v.s16 m c hs
    have hk := keyGenImpM1024 hsat
    exact Verified.of_implies (keyGenKM_widen (n := scr16) (by decide)
      (keyGen16M_narrow (by decide) kpke1024m v kg16Wf1024m kgMWf1024m hs
        (by rw [kemKeyGen16M_m1024]; exact keyGen16M_1024_ctl v m S) hk.sat_left)
      hk.sat_left) hk
  | none =>
    intro hsp hxd
    dsimp only at hsp hxd ⊢
    rw [Option.isSome_none, kgFsel_false]
    exact Scrubbed.keyGenMatrix1024WriteBody_verified argRegions
      (Verified.of_correct (kemKeyGen_correct v kgWf1024 (by s4_ctl v)) (kemKeyGen_ct v kgWf1024) keyGenImp1024)
      (fun _ h s => by rw [abi_args_length h (by decide) s]; decide)
      (fun _ _ _ _ he => frame_reserved (SpSafe.of_all hsp) hxd (by decide) he) hsat

end VG.Proof.MlKem.X86_64.KeyGenMat
