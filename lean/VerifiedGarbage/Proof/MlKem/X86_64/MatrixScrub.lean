module

public import VerifiedGarbage.Impl.MlKem.X86_64.Matrix
public import VerifiedGarbage.Proof.Framework.X86_64.WidenArg
public import VerifiedGarbage.Proof.MlKem.MatrixWiden
public import VerifiedGarbage.Proof.MlKem.X86_64.CallWipe
public import VerifiedGarbage.Proof.MlKem.X86_64.DecapsMat
public import VerifiedGarbage.Proof.MlKem.X86_64.KemScrub
public import VerifiedGarbage.Proof.MlKem.X86_64.KgH16CT
public import VerifiedGarbage.Proof.MlKem.X86_64.KgMat
public import VerifiedGarbage.Proof.MlKem.X86_64.Narrow
public import VerifiedGarbage.Proof.MlKem.X86_64.Sample4Impl
public import VerifiedGarbage.Proof.MlKem1024.X86_64.Top
import VerifiedGarbage.Proof.Framework.Cold
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.EntryBranch
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.MlKem.Scrubbed
import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
import VerifiedGarbage.Proof.MlKem.X86_64.KgAvx2
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.MlKem.X86_64.Top768
meta import VerifiedGarbage.Impl.MlKem.X86_64.Matrix
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
meta import VerifiedGarbage.Proof.Framework.X86_64.WidenArg
meta import VerifiedGarbage.Proof.MlKem.MatrixWiden
meta import VerifiedGarbage.Proof.MlKem.X86_64.DecapsMat
meta import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
meta import VerifiedGarbage.Proof.MlKem.X86_64.KgMat
meta import VerifiedGarbage.Proof.MlKem.X86_64.Narrow
meta import VerifiedGarbage.Proof.MlKem.X86_64.Sample4Impl
meta import VerifiedGarbage.Proof.MlKem.X86_64.Top768
meta import VerifiedGarbage.Proof.MlKem1024.X86_64.Top

/-!
# ML-KEM on x86-64: key generation hashing `ek` in the rows, keeping `Â` after the key

`kemKeyGenH16M` and ML-KEM-1024's `kemKeyGenH1024M`
(`Impl/MlKem/X86_64/Matrix.lean`) are `kemKeyGenH16With` and
`kemKeyGenH1024With` with `lastRow` (`KgMat.lean`) as their last piece: the
rows leave `Â` after the key as 16-bit polynomials (`MatB16`), which the tail
does not write (`tail_okP`, its writes `tailWs`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open KeyGen (rhoK)

open KeyGen KeyGenM KeyGenH KeyGenH16 in
theorem kemKeyGenH16M_correct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul)
    (W : KgH16Wf K) (WM : KgMWf K (tailWs K.L)) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) {p : Prog isa}
    (hpb : v.callee.batchP16 = some p) (hctl : ctlOk (kemKeyGenH16M K v.callee b p) = true) (σ : State)
    (hp : (keyGenKM K.L).pre σ) :
    ∃ t s', Exec isa (kemKeyGenH16M K v.callee b p) σ t s' ∧ abiPreserved σ s' ∧ (keyGenKM K.L).post σ s' := by
  have Wb := W.toKgWfB
  have k3 := W.k3
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok Wb hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (gRho_ok v.keccak v.hkeccak Wb hp h₁ h15) fun s₂ ⟨h₂, h15'⟩ =>
      WP.seq (WP.mono (prfs_ok Wb hp v W.ns h₂ (MatB16.zero _ r13_bases _ h15')) fun s₃ h₃ =>
        WP.seq (WP.mono (ses_ok Wb hp v.arith W.ns h₃) fun s₄ h₄ =>
          WP.seq (WP.mono (rowsThen_ok W hp v hK hb hpb (fun _ h₉ =>
              lastM_ok Wb WM W.r2 W.tl v.callee (by rw [k3]) (by rw [k3]) hp hK v.keccak v.hkeccak h₉) h₄) fun s₆ h₆ =>
            WP.mono (topEpi_ok h₆.top (h₆.hin Wb hp)) fun s₇ ⟨hr, hg, hm⟩ =>
              (⟨hg, post_ofM Wb h₆ hr hm⟩ : gprPreserved σ s₇ ∧ (keyGenKM K.L).post σ s₇))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

open KeyGen KeyGenM KeyGenH KeyGenH16 in
theorem kemKeyGenH16M_ct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) (W : KgH16Wf K)
    (WM : KgMWf K (tailWs K.L)) (T : KgH16T K) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) {p : Prog isa}
    (hpb : v.callee.batchP16 = some p) :
    ConstantTime isa (keyGenKM K.L).pre (keyGenKM K.L).pub (kemKeyGenH16M K v.callee b p) := by
  have Wb := W.toKgWfB
  have k3 := W.k3
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemKeyGenH16M kemKeyGenH16With
  refine RelCT.seq (relInv (I' := fun σ s => KC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok Wb hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KA K.L σ s ∧ MatB16 K.L.k (kA K) (rhoK K.L σ) 0 s)
    (fun σ s hp hs => WP.mono (gRho_ok v.keccak v.hkeccak Wb hp hs.1 hs.2) fun _ h => ⟨h.1, MatB16.zero _ r13_bases _ h.2⟩)
    (gRho_tr Wb v.keccak v.hkeccak)) ?_
  refine RelCT.seq (prfs_tr Wb v W.ns) ?_
  refine RelCT.seq (ses_tr Wb v W.ns) ?_
  refine RelCT.seq (rowsThen_tr W T v hK hb hpb (Q := KEndM K.L)
    (fun _ _ hp hs => lastM_ok Wb WM W.r2 W.tl v.callee (by rw [k3]) (by rw [k3]) hp hK v.keccak v.hkeccak hs)
    (lastM_tr Wb WM W.r2 W.tl v.callee hK T.toKgHT v.keccak v.hkeccak)) ?_
  exact RelCT.mono epi_trM (fun _ _ h => h) fun _ _ _ => trivial

open KeyGen KeyGenM KeyGenH KeyGenH16 in
theorem kemKeyGenH8M_correct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul)
    (W : KgH8Wf K) (WM : KgMWf K (tailWs K.L)) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    (hctl : ctlOk (kemKeyGenH8M K v.callee b) = true) (σ : State) (hp : (keyGenKM K.L).pre σ) :
    ∃ t s', Exec isa (kemKeyGenH8M K v.callee b) σ t s' ∧ abiPreserved σ s' ∧ (keyGenKM K.L).post σ s' := by
  have Wb := W.toKgWfB
  have k3 := W.k3
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok Wb hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (gRho_ok v.keccak v.hkeccak Wb hp h₁ h15) fun s₂ ⟨h₂, h15'⟩ =>
      WP.seq (WP.mono (sixThen_ok W hp v hK hb (fun _ h₉ =>
          lastM_ok Wb WM W.r2 W.tl v.callee (by rw [k3]) (by rw [k3]) hp hK v.keccak v.hkeccak h₉) (h₂.ke h15')) fun s₃ h₃ =>
        WP.mono (topEpi_ok h₃.top (h₃.hin Wb hp)) fun s₄ ⟨hr, hg, hm⟩ =>
          (⟨hg, post_ofM Wb h₃ hr hm⟩ : gprPreserved σ s₄ ∧ (keyGenKM K.L).post σ s₄))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

open KeyGen KeyGenM KeyGenH KeyGenH16 in
theorem kemKeyGenH8M_ct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) (W : KgH8Wf K)
    (WM : KgMWf K (tailWs K.L)) (T : KgH8T K) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) :
    ConstantTime isa (keyGenKM K.L).pre (keyGenKM K.L).pub (kemKeyGenH8M K v.callee b) := by
  have Wb := W.toKgWfB
  have k3 := W.k3
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemKeyGenH8M kemKeyGenH8With
  refine RelCT.seq (relInv (I' := fun σ s => KC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok Wb hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := KE K 0 0)
    (fun σ s hp hs => WP.mono (gRho_ok v.keccak v.hkeccak Wb hp hs.1 hs.2) fun _ h => h.1.ke h.2)
    (gRho_tr Wb v.keccak v.hkeccak)) ?_
  refine RelCT.seq (sixThen_tr W T v hK hb (Q := KEndM K.L)
    (fun _ _ hp hs => lastM_ok Wb WM W.r2 W.tl v.callee (by rw [k3]) (by rw [k3]) hp hK v.keccak v.hkeccak hs)
    (lastM_tr Wb WM W.r2 W.tl v.callee hK T.toKgHT v.keccak v.hkeccak)) ?_
  exact RelCT.mono epi_trM (fun _ _ h => h) fun _ _ _ => trivial

open KeyGen KeyGenM KeyGenH KeyGenH16 in
theorem kemKeyGenH1024M_correct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul)
    (W : KgH1024Wf K) (WM : KgMWf K (tailWs K.L)) {m : String} {c : Prog isa} (S : S16Ok c)
    {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) (hctl : ctlOk (kemKeyGenH1024M K v.callee (m, c) b) = true)
    (σ : State) (hp : (keyGenKM K.L).pre σ) :
    ∃ t s', Exec isa (kemKeyGenH1024M K v.callee (m, c) b) σ t s' ∧ abiPreserved σ s' ∧ (keyGenKM K.L).post σ s' := by
  have Wb := W.toKgWfB
  have k4 := W.k4
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok Wb hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (gRho_ok v.keccak v.hkeccak Wb hp h₁ h15) fun s₂ ⟨h₂, h15'⟩ =>
      WP.seq (WP.mono (first8_ok W hp v.callee.s8 S ⟨h₂, MatB16.zero _ r13_bases _ h15'⟩) fun s₃ h₃ =>
        WP.seq (WP.mono (prfs_ok Wb hp v W.ns h₃.1 h₃.2) fun s₄ h₄ =>
          WP.seq (WP.mono (ses_ok Wb hp v.arith W.ns h₄) fun s₅ h₅ =>
            WP.seq (WP.mono (rows4Then_ok W hp v hK hb (fun _ h₉ =>
                lastM_ok Wb WM W.r3 W.tl v.callee (by rw [k4]) (by rw [k4]) hp hK v.keccak v.hkeccak h₉) h₅) fun s₆ h₆ =>
              WP.mono (topEpi_ok h₆.top (h₆.hin Wb hp)) fun s₇ ⟨hr, hg, hm⟩ =>
                (⟨hg, post_ofM Wb h₆ hr hm⟩ : gprPreserved σ s₇ ∧ (keyGenKM K.L).post σ s₇)))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

open KeyGen KeyGenM KeyGenH KeyGenH16 in
theorem kemKeyGenH1024M_ct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul)
    (W : KgH1024Wf K) (WM : KgMWf K (tailWs K.L)) (T : KgH1024T K) {m : String} {c : Prog isa}
    (S : S16Ok c) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) :
    ConstantTime isa (keyGenKM K.L).pre (keyGenKM K.L).pub (kemKeyGenH1024M K v.callee (m, c) b) := by
  have Wb := W.toKgWfB
  have k4 := W.k4
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemKeyGenH1024M kemKeyGenH1024With
  refine RelCT.seq (relInv (I' := fun σ s => KC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok Wb hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := KBk K 0)
    (fun σ s hp hs => WP.mono (gRho_ok v.keccak v.hkeccak Wb hp hs.1 hs.2) fun _ h => ⟨h.1, MatB16.zero _ r13_bases _ h.2⟩)
    (gRho_tr Wb v.keccak v.hkeccak)) ?_
  refine RelCT.seq (first8_tr W v.callee.s8 S) ?_
  refine RelCT.seq (RelCT.mono (prfs_tr Wb v W.ns)
    (fun _ _ ⟨p₁, p₂, h₁, h₂, h, k₁, k₂⟩ => ⟨p₁, p₂, h₁, h₂, h, ⟨k₁.a, k₁.m⟩, k₂.a, k₂.m⟩) fun _ _ h => h) ?_
  refine RelCT.seq (ses_tr Wb v W.ns) ?_
  refine RelCT.seq (rows4Then_tr W T v hK hb (Q := KEndM K.L)
    (fun _ _ hp hs => lastM_ok Wb WM W.r3 W.tl v.callee (by rw [k4]) (by rw [k4]) hp hK v.keccak v.hkeccak hs)
    (lastM_tr Wb WM W.r3 W.tl v.callee hK T.toKgHT v.keccak v.hkeccak)) ?_
  exact RelCT.mono epi_trM (fun _ _ h => h) fun _ _ _ => trivial

end VG.Proof.MlKem.X86_64

end

/-!
# ML-KEM on x86-64: key generation keeping the matrix after the key

`keyGenM c` and `keyGen1024M c` (`Impl/MlKem/X86_64/Matrix.lean`) are key
generation that samples `Â` to its place after the key and sets the flag
after it (`lastRow`, `KgMat.lean`) wherever the implementation has the
matrix's fragments that hash `ek` (`keyGenKeeps`, `keyGen1024Keeps`), and
`keygen`, which leaves those bytes as they were, otherwise. Either way the
bytes after the key on return are a function of `ρ` and of the bytes there on
entry (`kgFsel`), as `Scrubbed.keyGenMatrixWriteBodyContract` and
`Scrubbed.keyGenMatrix1024WriteBodyContract` state.

The proofs are those above, for any parameter set, run for `kem768km` and
`kem1024km`, the layouts with the `512 k² + 8` bytes of the matrix and the
flag in `dk`, which the code does not depend on, against the first `scrKg768`
and `scrKg1024` bytes of `scratch`, which is all the code writes there.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.KeyGenMat

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86_64.DecapsMat (kem768m kem1024m)

/-! ## For any parameter set -/

/-- The bytes after the key that key generation keeping `Â` where it `keeps`
leaves, of `ρ` and of those there on entry: `Â` and the flag where it keeps
them (zeros where a `SampleNTT` fails), those on entry otherwise. -/
def kgFsel (k : Nat) (keeps : Bool) : List Byte → List Byte → List Byte :=
  if keeps then fun ρ _ => kgF k ρ else fun _ B => B

theorem kgFsel_true (k : Nat) : kgFsel k true = fun ρ _ => kgF k ρ := rfl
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

/-- ML-KEM-768's key generation keeping `Â`, against the contract of `K` with
the first `n` bytes of `scratch`. -/
theorem keyGenH16M_narrow {K : Kem16} {V : KgRep} {n : Nat} (hn : n ≤ K.L.scr) (v : Sample4Impl)
    (hK : KgRowsOk V (narrowL K.L n) v.callee.mul) (W : KeyGenH.KgH16Wf (narrowK K n))
    (WM : KeyGenM.KgMWf (narrowK K n) (KeyGenH.tailWs (narrowL K.L n))) (T : KeyGenH.KgH16T (narrowK K n))
    {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) {p : Prog isa} (hpb : v.callee.batchP16 = some p)
    (hctl : ctlOk (kemKeyGenH16M K v.callee b p) = true) (hsat : ∃ s, (keyGenKM K.L).pre s) :
    Verified target (kemKeyGenH16M K v.callee b p) (keyGenKM (narrowL K.L n)) :=
  Verified.of_correct (kemKeyGenH16M_correct (K := narrowK K n) v hK W WM hb hpb hctl)
    (kemKeyGenH16M_ct (K := narrowK K n) v hK W WM T hb hpb)
    (.refl (hsat.elim fun _ hs => ⟨_, keyGenKM_pre hn hs⟩))

/-- With eight Keccak states. -/
theorem keyGenH8M_narrow {K : Kem16} {V : KgRep} {n : Nat} (hn : n ≤ K.L.scr) (v : Sample4Impl)
    (hK : KgRowsOk V (narrowL K.L n) v.callee.mul) (W : KeyGenH.KgH8Wf (narrowK K n))
    (WM : KeyGenM.KgMWf (narrowK K n) (KeyGenH.tailWs (narrowL K.L n))) (T : KeyGenH.KgH8T (narrowK K n))
    {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    (hctl : ctlOk (kemKeyGenH8M K v.callee b) = true) (hsat : ∃ s, (keyGenKM K.L).pre s) :
    Verified target (kemKeyGenH8M K v.callee b) (keyGenKM (narrowL K.L n)) :=
  Verified.of_correct (kemKeyGenH8M_correct (K := narrowK K n) v hK W WM hb hctl)
    (kemKeyGenH8M_ct (K := narrowK K n) v hK W WM T hb)
    (.refl (hsat.elim fun _ hs => ⟨_, keyGenKM_pre hn hs⟩))

/-- Code verified against the first `n` bytes of `scratch` leaves the bytes after them as they were. -/
theorem keyGenKM_keep {L : Kem} {n : Nat} (hn : n ≤ L.scr) {c : Prog isa} (h : Verified target c (keyGenKM (narrowL L n)))
    (hsp : SpSafe c) (hd : c.x86_64Depth ≤ 32) {s : State} (hp : (keyGenKM L).pre s) {t : List Leak} {s' : State}
    (he : Exec isa c s t s') {i : Nat} (hi : n ≤ i) (hil : i < L.scr) :
    s'.mem (s.gpr .rcx + BitVec.ofNat 64 i) = s.mem (s.gpr .rcx + BitVec.ofNat 64 i) := by
  obtain ⟨-, hwr, -, -, -, -, d5, d6, -, -, -, -, -, -, -, b4, -, -, -, o4⟩ := id hp
  refine verified_keepTail h hsp hd (keyGenKM_pre hn hp) (by rw [hwr]; exact prefix3 hn) he o4 (fun r hr => ?_) b4 hi hil
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr d5
  · exact .inr d6
  · exact .inl rfl

/-- ML-KEM-1024's key generation hashing the key in the matrix's fragments,
keeping `Â`, against the contract of `K` with the first `n` bytes of `scratch`. -/
theorem keyGenH1024M_narrow {K : Kem16} {V : KgRep} {n : Nat} (hn : n ≤ K.L.scr) (v : Sample4Impl)
    (hK : KgRowsOk V (narrowL K.L n) v.callee.mul) (W : KeyGenH.KgH1024Wf (narrowK K n))
    (WM : KeyGenM.KgMWf (narrowK K n) (KeyGenH.tailWs (narrowL K.L n))) (T : KeyGenH.KgH1024T (narrowK K n))
    {m : String} {c : Prog isa} (S : S16Ok c) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    (hctl : ctlOk (kemKeyGenH1024M K v.callee (m, c) b) = true) (hsat : ∃ s, (keyGenKM K.L).pre s) :
    Verified target (kemKeyGenH1024M K v.callee (m, c) b) (keyGenKM (narrowL K.L n)) :=
  Verified.of_correct (kemKeyGenH1024M_correct (K := narrowK K n) v hK W WM S hb hctl)
    (kemKeyGenH1024M_ct (K := narrowK K n) v hK W WM T S hb)
    (.refl (hsat.elim fun _ hs => ⟨_, keyGenKM_pre hn hs⟩))

/-! ## ML-KEM-768 -/

/-- The body's contract, with the bytes after the key `F` of `ρ` and those
on entry. -/
abbrev bodyKG (F : List Byte → List Byte → List Byte) : Contract isa :=
  Scrubbed.keyGenMatrixWriteBodyContract X86_64.abi 32 F

/-- `kem768k`, with the 4616 bytes of `Â` and the flag after the key. -/
def kem768km : Kem16 := { kem768k with L := kem768m.L }

/-- `kem768k8`, with those. -/
def kem768k8m : Kem16 := { kem768k8 with L := kem768m.L }

theorem kemKeyGenH8M_m (c : Callee4) (b : Nat → Prog isa) : kemKeyGenH8M kem768k8m c b = kemKeyGenH8M kem768k8 c b := rfl

/-- The code does not depend on the bytes after the key. -/
theorem kemKeyGenH16M_m (c : Callee4) (b : Nat → Prog isa) (p : Prog isa) :
    kemKeyGenH16M kem768km c b p = kemKeyGenH16M kem768k c b p := rfl

/-- The bytes of `scratch` that key generation keeping `Â` writes. -/
abbrev scrKg768 : Nat := 21504

theorem kemWf768mn : KemWf (narrowL kem768km.L scrKg768) := by kem_wf

theorem kgWf768mn : KeyGen.KgWfB (narrowL kem768km.L scrKg768) := by kem_wf kemWf768mn

theorem kgH16Wf768mn : KeyGenH.KgH16Wf (narrowK kem768km scrKg768) :=
  { kgWf768mn with
    k3 := by decide, ns := by kgh_wf, c0 := by decide +kernel, sd0 := by decide +kernel, sm0 := by decide +kernel,
    hz := by decide +kernel, cP := by decide +kernel, nt := by kgh_wf, r0 := by kgh_wf, f1 := by kgh_wf,
    r1 := by kgh_wf, f2 := ⟨by kgh_wf, by decide +kernel⟩, r2 := by kgh_wf, tl := by kgh_wf }

theorem kgMWf768mn : KeyGenM.KgMWf (narrowK kem768km scrKg768) (KeyGenH.tailWs (narrowL kem768km.L scrKg768)) :=
  { dx := by decide, tm := by decide +kernel, zr := by decide +kernel, fl := by decide +kernel, zrT := by decide +kernel,
    flT := by decide +kernel, flE := by decide +kernel, flD := by decide +kernel, flM := by decide +kernel,
    oT := ⟨_, by taint_decide⟩, zT := ⟨_, by taint_decide⟩ }

theorem kgH8Wf768mn : KeyGenH.KgH8Wf (narrowK kem768k8m scrKg768) :=
  { kgWf768mn with
    k3 := by decide, sd := by decide +kernel, sk := by decide +kernel, a := by decide +kernel, b := by decide +kernel,
    ak := by decide +kernel, bk := by decide +kernel, aB := by decide +kernel, bA := by decide +kernel, q := by decide +kernel,
    qk := by decide +kernel, c := by decide +kernel, hz := by decide +kernel, nt := by kgh_wf, r0 := by kgh_wf, r1 := by kgh_wf,
    f2 := ⟨by kgh_wf, by decide +kernel⟩, r2 := by kgh_wf, tl := by kgh_wf }

theorem kgMWf768k8 : KeyGenM.KgMWf (narrowK kem768k8m scrKg768) (KeyGenH.tailWs (narrowL kem768km.L scrKg768)) :=
  { dx := by decide, tm := by decide +kernel, zr := by decide +kernel, fl := by decide +kernel, zrT := by decide +kernel,
    flT := by decide +kernel, flE := by decide +kernel, flD := by decide +kernel, flM := by decide +kernel,
    oT := ⟨_, by taint_decide⟩, zT := ⟨_, by taint_decide⟩ }

theorem kgH8T768mn : KeyGenH.KgH8T (narrowK kem768k8m scrKg768) where
  zT := ⟨_, by taint_decide⟩
  sT := ⟨_, by taint_decide⟩
  c2 := ⟨_, by taint_decide⟩
  y2 := ⟨_, by taint_decide⟩

/-- The taint checks of the pieces of key generation hashing `ek` in the matrix's fragments. -/
theorem kgH16T768mn : KeyGenH.KgH16T (narrowK kem768km scrKg768) where
  zT := ⟨_, by taint_decide⟩
  sT := ⟨_, by taint_decide⟩
  c1 := ⟨_, by taint_decide⟩
  c2 := ⟨_, by taint_decide⟩
  pT := ⟨_, by taint_decide⟩
  y2 := ⟨_, by taint_decide⟩

private theorem kgRows768mn {M : KMul} : KgRowsOk Z.kgRep (narrowL kem768km.L scrKg768) M := ⟨kgRows768.ntt, kgRows768.row⟩

private theorem kgRows768k8 {M : KMul} : KgRowsOk Z.kgRep kem768k8.L M := ⟨kgRows768.ntt, kgRows768.row⟩

/-- `kgRows768`, for the layout keeping `Â`. -/
private theorem kgRows768k {M : KMul} : KgRowsOk Z.kgRep kem768k.L M := ⟨kgRows768.ntt, kgRows768.row⟩

theorem keyGenH16M_ctl (v : Sample4Impl) {b : Nat → Prog isa} (B : ∀ m ≤ 3, BatchHMOk16 m (b m)) {p : Prog isa}
    (P : BatchPOk16 p) : ctlOk (kemKeyGenH16M kem768k v.callee b p) = true := by kgh_ctl v b p B P kgRows768k

theorem six_ctl {A : Arith} (hA : ArithOk A) (cm : Bool) : ctlOk (KeyGenH16.six kem768k8 A cm) = true := by
  cases cm
  all_goals repeat' (first
    | with_reducible exact hA.cbd16.ctl | decide +kernel
    | (code_whnf; with_reducible apply ctlOk_seq) | (code_whnf; with_reducible apply ctlOk_call) | rfl)

theorem six_sp {A : Arith} (hA : ArithOk A) (cm : Bool) :
    (KeyGenH16.six kem768k8 A cm).all (fun i => !isa.writesSp i) = true := by
  cases cm
  all_goals repeat' (first
    | with_reducible exact hA.cbd16.sp | exact Code.all_of_spTest (by decide +kernel)
    | (code_whnf; with_reducible apply all_seq) | (code_whnf; with_reducible apply all_call) | rfl)

seal KeyGenH16.six in
theorem keyGenH8M_ctl (v : Sample4Impl) {b : Nat → Prog isa} (B : ∀ m ≤ 3, BatchHMOk16 m (b m)) :
    ctlOk (kemKeyGenH8M kem768k8 v.callee b) = true := by
  kgh_ctl v b b B B kgRows768k8
  all_goals exact six_ctl v.arith _

seal KeyGenH16.six in
/-- Neither key generation writes `rsp`. -/
theorem keyGenMB_sp (v : Sample4Impl) {b : Nat → Prog isa} (B : ∀ m ≤ 3, BatchHMOk16 m (b m)) {p : Prog isa}
    (P : BatchPOk16 p) :
    (if v.callee.s8 = true then kemKeyGenH8M kem768k8 v.callee b else kemKeyGenH16M kem768k v.callee b p).all
      (fun i => !isa.writesSp i) = true := by
  split
  · kgh_sp v b b B B kgRows768k8
    all_goals exact six_sp v.arith _
  · kgh_sp v b p B P kgRows768k

/-- Key generation with eight Keccak states, against its contract with `scratch` narrowed to what it writes. -/
theorem keyGenM_n8 (v : Sample4Impl) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    (hsat : ∃ s, (keyGenKM kem768km.L).pre s) : Verified target (kemKeyGenH8M kem768k8 v.callee b) (keyGenKM (narrowL kem768km.L scrKg768)) := by
  rw [← kemKeyGenH8M_m]
  exact keyGenH8M_narrow (K := kem768k8m) (by decide) v kgRows768mn kgH8Wf768mn kgMWf768k8 kgH8T768mn hb
    (by rw [kemKeyGenH8M_m]; exact keyGenH8M_ctl v (v.batchHM16 b hb)) hsat

/-- Key generation with four Keccak states, against its contract with `scratch` narrowed to what it writes. -/
theorem keyGenM_n16 (v : Sample4Impl) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) {p : Prog isa}
    (hpb : v.callee.batchP16 = some p) (hsat : ∃ s, (keyGenKM kem768km.L).pre s) :
    Verified target (kemKeyGenH16M kem768k v.callee b p) (keyGenKM (narrowL kem768km.L scrKg768)) := by
  rw [← kemKeyGenH16M_m]
  exact keyGenH16M_narrow (by decide) v kgRows768mn kgH16Wf768mn kgMWf768mn kgH16T768mn hb hpb
    (by rw [kemKeyGenH16M_m]; exact keyGenH16M_ctl v (v.batchHM16 b hb) (v.batchP16 p hpb)) hsat

/-- Either of the two (`Impl.MlKem.X86_64.keyGenM`). -/
theorem keyGenM_n (v : Sample4Impl) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) {p : Prog isa}
    (hpb : v.callee.batchP16 = some p) (hsat : ∃ s, (keyGenKM kem768km.L).pre s) :
    Verified target (if v.callee.s8 = true then kemKeyGenH8M kem768k8 v.callee b else kemKeyGenH16M kem768k v.callee b p)
      (keyGenKM (narrowL kem768km.L scrKg768)) := by
  split
  exacts [keyGenM_n8 v hb hsat, keyGenM_n16 v hb hpb hsat]

theorem keyGenImpM (hsat : ∃ s, (bodyKG fun ρ _ => kgF 3 ρ).pre s) :
    (keyGenKM kem768km.L).Implies (bodyKG fun ρ _ => kgF 3 ρ) where
  pre := by
    sig_implies_pre [Scrubbed.keyGenMatrixWriteBodyContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf,
      keyGenKM, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem768km, kem768m, kem768w, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen,
      Params.ekLen, Params.dkLen, Params.ctLen, Params.dkMatrixLen, Params.matrixLen, mlKem768]
  post := by
    intro s s' _ h
    sig_post [Scrubbed.keyGenMatrixWriteBodyContract, Scrubbed.keyGenMatrixWritePost, Scrubbed.keyGenPost,
      Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, X86_64.abi, VG.X86_64.argRegs]
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨h₁, h₂, fun hr => ?_⟩
    have e : bytesAt s'.mem (s.gpr .rdx + 2400) 4616 =
        kgF 3 (keyGenRho mlKem768 (bytesAt s.mem (s.gpr .rdi) 32)) := h₂
    rw [e]
    exact matrixLeft_kgF mlKem768 _ (h₃ hr)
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
  | some b, some p => exact keyGenMB_sp v (v.batchHM16 b hb) (v.batchP16 p hpb)
  | none, _ => s4_sp v
  | some _, none => s4_sp v

/-- The body's calls and frames use at most 32 bytes of stack. -/
theorem keyGenM_xd (v : Sample4Impl) : (Impl.MlKem.X86_64.keyGenM v.callee).x86_64Depth ≤ 32 := by
  have h := v.sides.keyGenM
  rw [X86_64.Scrub.calleeSide_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- Key generation keeping `Â` leaves `scratch` from its `scrKg768`-th byte on
as it was. -/
theorem keyGenM_keep (v : Sample4Impl) (hk : keyGenKeeps v.callee = true) {s : State}
    (hp : (keyGenKM kem768km.L).pre s) {t : List Leak} {s' : State}
    (he : Exec isa (Impl.MlKem.X86_64.keyGenM v.callee) s t s') {i : Nat} (hi : scrKg768 ≤ i) (hil : i < 26624) :
    s'.mem (s.gpr .rcx + BitVec.ofNat 64 i) = s.mem (s.gpr .rcx + BitVec.ofNat 64 i) := by
  have hsp := keyGenM_spSafe v
  have hxd := keyGenM_xd v
  unfold Impl.MlKem.X86_64.keyGenM at he hsp hxd
  unfold keyGenKeeps at hk
  revert he hsp hxd hk
  match hb : v.callee.batchHM16, hpb : v.callee.batchP16 with
  | some b, some p =>
    intro _ he hsp hxd
    exact keyGenKM_keep (L := kem768km.L) (by decide) (keyGenM_n v hb hpb ⟨s, hp⟩) (SpSafe.of_all hsp) hxd hp he hi hil
  | none, _ => intro hk; exact absurd hk (by simp)
  | some _, none => intro hk; exact absurd hk (by simp)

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
    rw [show keyGenKeeps v.callee = true by unfold keyGenKeeps; rw [hb, hpb]; rfl, kgFsel_true]
    have hk := keyGenImpM hsat
    exact Verified.of_implies (keyGenKM_widen (n := scrKg768) (by decide) (keyGenM_n v hb hpb hk.sat_left) hk.sat_left) hk
  | none, _ | some _, none =>
    intro hsp hxd
    dsimp only at hsp hxd ⊢
    rw [show keyGenKeeps v.callee = false by unfold keyGenKeeps; rw [hb]; first | rfl | (rw [hpb]; rfl), kgFsel_false]
    exact Scrubbed.keyGenMatrixWriteBody_verified argRegions
      (Verified.of_correct (kemKeyGen_correct v kgWf768 (by s4_ctl v)) (kemKeyGen_ct v kgWf768) keyGenImp768)
      (fun _ h s => by rw [abi_args_length h (by decide) s]; decide)
      (fun _ _ _ _ he => frame_reserved (SpSafe.of_all hsp) hxd (by decide) he) hsat

/-! ## ML-KEM-1024 -/

open VG.Proof.MlKem1024.X86_64 (kpke1024 kgWf1024 keyGenImp1024)
open VG.Impl.MlKem1024.X86_64 (kem1024w)

/-- The body's contract, with the bytes after the key `F` of `ρ` and those
on entry. -/
abbrev bodyKG1024 (F : List Byte → List Byte → List Byte) : Contract isa :=
  Scrubbed.keyGenMatrix1024WriteBodyContract X86_64.abi 32 F

/-- `kem1024k`, with the 8200 bytes of `Â` and the flag after the key. -/
def kem1024km : Kem16 := { kem1024k with L := kem1024m.L }

/-- The code does not depend on the bytes after the key. -/
theorem kemKeyGenH1024M_m (c : Callee4) (p : String × Prog isa) (b : Nat → Prog isa) :
    kemKeyGenH1024M kem1024km c p b = kemKeyGenH1024M kem1024k c p b := rfl

/-- The bytes of `scratch` that key generation keeping `Â` writes. -/
abbrev scrKg1024 : Nat := 24576

theorem kgNtt1024_ct (M : KMul) :
    ConstantTime isa (kgNttK Z.kgRep 4).pre (kgNttK Z.kgRep 4).pub (M.kgNtt kem1024w.L) := by
  cases M
  all_goals exact RelCT.constantTime (Q := fun _ _ => True) (RelCT.mono
    (RelCT.taintRegs (τ := X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp])
      (fun x y h => X86_64.Taint.agree_ofRegs fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2])
      [] (by taint_decide)) (fun _ _ h => h) fun _ _ _ => trivial)

theorem kgNtt1024_correct (M : KMul) (hc : ctlOk (M.kgNtt kem1024w.L) = true) (s : State) (hp : (kgNttK Z.kgRep 4).pre s) :
    ∃ t s', Exec isa (M.kgNtt kem1024w.L) s t s' ∧ abiPreserved s s' ∧ (kgNttK Z.kgRep 4).post s s' := by
  have h : WP isa (M.kgNtt kem1024w.L) s fun s' => gprPreserved s s' ∧ (kgNttK Z.kgRep 4).post s s' := by
    cases M with
    | avx2 => exact Y.wp_kgNtt (by decide) (by decide) hp
    | avx512 => exact Z.wp_kgNtt (by decide) (by decide) hp
  obtain ⟨t, s', he, hg, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_ctl hc he hg, hq⟩

theorem kgRow1024_ct (M : KMul) :
    ConstantTime isa (kgRowK Z.kgRep 4).pre (kgRowK Z.kgRep 4).pub (M.kgRow kem1024w.L) := by
  cases M
  all_goals exact RelCT.constantTime (Q := fun _ _ => True) (RelCT.mono
    (RelCT.taintRegs (τ := X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp])
      (fun x y h => X86_64.Taint.agree_ofRegs fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2])
      [] (by taint_decide)) (fun _ _ h => h) fun _ _ _ => trivial)

theorem kgRow1024_correct (M : KMul) (hc : ctlOk (M.kgRow kem1024w.L) = true) (s : State) (hp : (kgRowK Z.kgRep 4).pre s) :
    ∃ t s', Exec isa (M.kgRow kem1024w.L) s t s' ∧ abiPreserved s s' ∧ (kgRowK Z.kgRep 4).post s s' := by
  have h : WP isa (M.kgRow kem1024w.L) s fun s' => gprPreserved s s' ∧ (kgRowK Z.kgRep 4).post s s' := by
    cases M with
    | avx2 => exact Y.wp_kgRow (by decide) (by decide) hp
    | avx512 => exact Z.wp_kgRow (by decide) (by decide) hp
  obtain ⟨t, s', he, hg, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_ctl hc he hg, hq⟩

/-- The halves of K-PKE key generation of ML-KEM-1024, safe to call. -/
theorem kgRows1024 {M : KMul} : KgRowsOk Z.kgRep kem1024w.L M where
  ntt := calleeOk_of (kgNtt1024_correct M) (kgNtt1024_ct M) (by cases M <;> lit_decide)
  row := calleeOk_of (kgRow1024_correct M) (kgRow1024_ct M) (by cases M <;> lit_decide)

theorem kgRows1024mn {M : KMul} : KgRowsOk Z.kgRep (narrowL kem1024km.L scrKg1024) M := ⟨kgRows1024.ntt, kgRows1024.row⟩

theorem kemWf1024kn : KemWf (narrowL kem1024km.L scrKg1024) := by kem_wf

theorem kgWf1024mn : KeyGen.KgWfB (narrowL kem1024km.L scrKg1024) := by kem_wf kemWf1024kn

theorem kgH1024Wf1024m : KeyGenH.KgH1024Wf (narrowK kem1024km scrKg1024) :=
  { kgWf1024mn with
    k4 := by decide, q4 := by decide +kernel, o8 := by decide +kernel, ns := by kgh_wf, hz := by decide +kernel, nt := by kgh_wf,
    r0 := by kgh_wf, r1 := by kgh_wf, f2 := by kgh_wf, f3 := by kgh_wf, r2 := by kgh_wf, f4 := ⟨by kgh_wf, by decide +kernel⟩, r3 := by kgh_wf,
    tl := by kgh_wf }

theorem kgMWf1024h : KeyGenM.KgMWf (narrowK kem1024km scrKg1024) (KeyGenH.tailWs (narrowL kem1024km.L scrKg1024)) :=
  { dx := by decide, tm := by decide +kernel, zr := by decide +kernel, fl := by decide +kernel, zrT := by decide +kernel,
    flT := by decide +kernel, flE := by decide +kernel, flD := by decide +kernel, flM := by decide +kernel,
    oT := ⟨_, by taint_decide⟩, zT := ⟨_, by taint_decide⟩ }

/-- The taint checks of the pieces of key generation hashing `ek` in the matrix's fragments. -/
theorem kgH1024T1024m : KeyGenH.KgH1024T (narrowK kem1024km scrKg1024) where
  zT := ⟨_, by taint_decide⟩
  sT := ⟨_, by taint_decide⟩
  c2 := ⟨_, by taint_decide⟩
  c3 := ⟨_, by taint_decide⟩
  c4 := ⟨_, by taint_decide⟩
  y4 := ⟨_, by taint_decide⟩

/-- `kgRows1024`, for the layout keeping `Â`. -/
private theorem kgRows1024k {M : KMul} : KgRowsOk Z.kgRep kem1024k.L M := ⟨kgRows1024.ntt, kgRows1024.row⟩

theorem first8_ctl (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    ctlOk (KeyGenH16.first8 kem1024k v.callee.s8 (m, c) v.callee.cmp) = true := by
  generalize v.callee.s8 = s8
  cases s8
  · s16_ctl v c S kpke1024
  · exact (by decide +kernel : ∀ cm, ctlOk (oct16 4 0 (KeyGenH16.kP kem1024k 0) kem1024k.oW cm) = true) _

theorem first8_sp (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    (KeyGenH16.first8 kem1024k v.callee.s8 (m, c) v.callee.cmp).all (fun i => !isa.writesSp i) = true := by
  generalize v.callee.s8 = s8
  cases s8
  · s16_sp v c S kpke1024
  · generalize v.callee.cmp = cm
    exact (Code.all_of_spTest (by cases cm <;> decide +kernel) :
      (oct16 4 0 (KeyGenH16.kP kem1024k 0) kem1024k.oW cm).all (fun i => !isa.writesSp i) = true)

theorem keyGenH1024M_ctl (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) {b : Nat → Prog isa}
    (B : ∀ m ≤ 3, BatchHMOk16 m (b m)) : ctlOk (kemKeyGenH1024M kem1024k v.callee (m, c) b) = true := by
  kgh_ctl v b c B S kgRows1024k
  all_goals exact first8_ctl v m S

theorem keyGenH1024M_sp (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) {b : Nat → Prog isa}
    (B : ∀ m ≤ 3, BatchHMOk16 m (b m)) :
    (kemKeyGenH1024M kem1024k v.callee (m, c) b).all (fun i => !isa.writesSp i) = true := by
  kgh_sp v b c B S kgRows1024k
  all_goals exact first8_sp v m S

/-- Key generation keeping `Â`, against its contract with `scratch` narrowed to what it writes. -/
theorem keyGen1024M_n (v : Sample4Impl) {m : String} {c : Prog isa} (hs : v.callee.s16 = some (m, c)) {b : Nat → Prog isa}
    (hb : v.callee.batchHM16 = some b) (hsat : ∃ s, (keyGenKM kem1024km.L).pre s) :
    Verified target (kemKeyGenH1024M kem1024k v.callee (m, c) b) (keyGenKM (narrowL kem1024km.L scrKg1024)) := by
  have S := v.s16 m c hs
  rw [← kemKeyGenH1024M_m]
  exact keyGenH1024M_narrow (by decide) v kgRows1024mn kgH1024Wf1024m kgMWf1024h kgH1024T1024m S hb
    (by rw [kemKeyGenH1024M_m]; exact keyGenH1024M_ctl v m S (v.batchHM16 b hb)) hsat

theorem keyGenImpM1024 (hsat : ∃ s, (bodyKG1024 fun ρ _ => kgF 4 ρ).pre s) :
    (keyGenKM kem1024km.L).Implies (bodyKG1024 fun ρ _ => kgF 4 ρ) where
  pre := by
    sig_implies_pre [Scrubbed.keyGenMatrix1024WriteBodyContract, Spec.MlKem1024.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, keyGenKM, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem1024km, kem1024m, kem1024w,
      VG.Impl.MlKem1024.X86_64.kem1024, Kem.ekLen, Kem.dkLen, Kem.ctLen,
      Params.ekLen, Params.dkLen, Params.ctLen, Params.dkMatrixLen, Params.matrixLen, mlKem1024]
  post := by
    intro s s' _ h
    sig_post [Scrubbed.keyGenMatrix1024WriteBodyContract, Scrubbed.keyGenMatrix1024WritePost, Scrubbed.keyGen1024Post,
      Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, X86_64.abi, VG.X86_64.argRegs]
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨h₁, h₂, fun hr => ?_⟩
    have e : bytesAt s'.mem (s.gpr .rdx + 3168) 8200 =
        kgF 4 (keyGenRho mlKem1024 (bytesAt s.mem (s.gpr .rdi) 32)) := h₂
    rw [e]
    exact matrixLeft_kgF mlKem1024 _ (h₃ hr)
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
  unfold Impl.MlKem.X86_64.keyGen1024M
  match hs : v.callee.s16, hb : v.callee.batchHM16 with
  | some (m, c), some b => exact keyGenH1024M_sp v m (v.s16 m c hs) (v.batchHM16 b hb)
  | some _, none => s4_sp v
  | none, _ => s4_sp v

/-- The body's calls and frames use at most 32 bytes of stack. -/
theorem keyGen1024M_xd (v : Sample4Impl) : (Impl.MlKem.X86_64.keyGen1024M v.callee).x86_64Depth ≤ 32 := by
  have h := v.sides.keyGen1024M
  rw [X86_64.Scrub.calleeSide_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- Key generation keeping `Â` leaves `scratch` from its `scrKg1024`-th byte on
as it was. -/
theorem keyGen1024M_keep (v : Sample4Impl) (hk : keyGen1024Keeps v.callee = true) {s : State}
    (hp : (keyGenKM kem1024km.L).pre s) {t : List Leak} {s' : State}
    (he : Exec isa (Impl.MlKem.X86_64.keyGen1024M v.callee) s t s') {i : Nat} (hi : scrKg1024 ≤ i) (hil : i < 36352) :
    s'.mem (s.gpr .rcx + BitVec.ofNat 64 i) = s.mem (s.gpr .rcx + BitVec.ofNat 64 i) := by
  have hsp := keyGen1024M_spSafe v
  have hxd := keyGen1024M_xd v
  unfold Impl.MlKem.X86_64.keyGen1024M at he hsp hxd
  unfold keyGen1024Keeps at hk
  revert he hsp hxd hk
  match hs : v.callee.s16, hb : v.callee.batchHM16 with
  | some (m, c), some b =>
    intro _ he hsp hxd
    exact keyGenKM_keep (L := kem1024km.L) (by decide) (keyGen1024M_n v hs hb ⟨s, hp⟩) (SpSafe.of_all hsp) hxd hp he hi hil
  | none, _ => intro hk; exact absurd hk (by simp)
  | some _, none => intro hk; exact absurd hk (by simp)

/-- `vg_mlkem1024_keygen_matrix`'s body, for any implementation. -/
theorem keyGen1024M_verified (v : Sample4Impl) (hsat : ∃ s, (bodyKG1024 fun _ B => B).pre s) :
    Verified target (Impl.MlKem.X86_64.keyGen1024M v.callee) (bodyKG1024 (kgFsel 4 (keyGen1024Keeps v.callee))) := by
  have hsp := keyGen1024M_spSafe v
  have hxd := keyGen1024M_xd v
  unfold Impl.MlKem.X86_64.keyGen1024M at hsp hxd ⊢
  revert hsp hxd
  match hs : v.callee.s16, hb : v.callee.batchHM16 with
  | some (m, c), some b =>
    intro _ _
    dsimp only
    rw [show keyGen1024Keeps v.callee = true by unfold keyGen1024Keeps; rw [hs, hb]; rfl, kgFsel_true]
    have hk := keyGenImpM1024 hsat
    exact Verified.of_implies (keyGenKM_widen (n := scrKg1024) (by decide) (keyGen1024M_n v hs hb hk.sat_left) hk.sat_left) hk
  | none, _ | some _, none =>
    intro hsp hxd
    dsimp only at hsp hxd ⊢
    rw [show keyGen1024Keeps v.callee = false by unfold keyGen1024Keeps; rw [hs]; first | rfl | (rw [hb]; rfl), kgFsel_false]
    exact Scrubbed.keyGenMatrix1024WriteBody_verified argRegions
      (Verified.of_correct (kemKeyGen_correct v kgWf1024 (by s4_ctl v)) (kemKeyGen_ct v kgWf1024) keyGenImp1024)
      (fun _ h s => by rw [abi_args_length h (by decide) s]; decide)
      (fun _ _ _ _ he => frame_reserved (SpSafe.of_all hsp) hxd (by decide) he) hsat

end VG.Proof.MlKem.X86_64.KeyGenMat

end

/-!
# ML-KEM's key generation and decapsulation with a longer `dk`, on x86-64

`vg_mlkem768_keygen_matrix` keeps `Â` after the key where its body can
(`KeyGenMat.keyGenM_verified`), and `vg_mlkem768_decaps_matrix` reads it
there (`DecapsMat.decapsM_verified`); each is its body, then a wipe of
`scratch` (`Verified.callWipe'`). `vg_mlkem1024_keygen_matrix` and
`vg_mlkem1024_decaps_matrix` are the same code for ML-KEM-1024
(`KeyGenMat.keyGen1024M_verified`, `DecapsMat.decaps1024M_verified`). Where
the code writes only the first bytes of `scratch` (`scrKg768`, `scrKg1024`,
`scr768`, 25632), the wipe covers only those, as `encaps`'s does
(`CallWipe.lean`): the bytes after them are as they were (`decapsM_tail`,
`keyGen1024M_tail`, `decaps1024M_tail`), the branch that reads `Â` writing
only those (`kemDecapsMat_narrow768`, `kemDecapsMat_narrow1024`) and the
one that samples it as `decaps` (`run_narrowArg`, `decaps_written`,
`decaps1024_written`).
-/

-- separate module: the registration file imports it, and its proofs need none of `KemScrub`'s evaluation

@[expose] public section

namespace VG.Proof.MlKem.X86_64.MatrixScrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64 VG.Impl.CallWipe.X86_64
open VG.Proof.MlKem.X86_64.KemScrub
open VG.Proof.Zeroize.X86_64 (ZeroizeImpl)
open VG.Proof.MlKem.Scrubbed (vs4 wipe4)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.MlKem (MatrixOf MatrixGiven MatrixFlagZero leakRho dkRho keyGenRho mlKem768 mlKem1024)

/-! ## States satisfying the preconditions -/

/-- A state satisfying `keygen_matrix`'s precondition, with keys of `ekLen`
and `dkLen` bytes and `scr` bytes of working space. -/
def keyGenMatrixSat (ekLen dkLen scr : Nat) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x20000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 64⟩]
  wr := [⟨0x2000, ekLen⟩, ⟨0x20000, dkLen⟩, ⟨0x10000, scr⟩]

/-- A state satisfying `decaps_matrix`'s precondition, with keys of `dkLen`
bytes, ciphertexts of `ctLen` bytes and `scr` bytes of working space. -/
def decapsMatrixSat (dkLen ctLen scr : Nat) : State where
  gpr r := match r with
    | .rdi => 0x20000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x20000, dkLen⟩, ⟨0x2000, ctLen⟩]
  wr := [⟨0x3000, 32⟩, ⟨0x10000, scr⟩]

/-! ## What the postconditions read -/

theorem keyGenMatrixWriteOut (stack w : Nat) (F : List Byte → List Byte → List Byte) :
    Scrub.PostOut (Scrubbed.keyGenMatrixWriteContract X86_64.abi stack w F)
      (Spec.MlKem.keyGenMatrixSig.retBits 64) :=
  Scrub.postOut_of_local Scrub.ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.keyGenMatrixWritePost, Scrubbed.keyGenPost] at h ⊢
    obtain ⟨⟨h1, ht, hl⟩, h2⟩ := h
    have e : bytesAt m₁ (c + 2400) 4616 = bytesAt m₂ (c + 2400) 4616 :=
      bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)
    refine ⟨⟨?_, ?_, fun hx => ?_⟩, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    · rw [← bytesAt_agree0 hb.2.1 (by decide) (n := 1184) (by decide),
        ← bytesAt_agree0 hb.2.2.1 (by decide) (n := 2400) (by decide)]
      exact h1
    · rw [← e]
      exact ht
    · rw [← e]
      exact hl hx

theorem decapsMatrixOut (stack w : Nat) :
    Scrub.PostOut (Scrubbed.decapsMatrixContract X86_64.abi stack w)
      (Spec.MlKem.decapsMatrixSig.retBits 64) :=
  Scrub.postOut_of_local Scrub.ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.decapsPost] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide)]
    exact h1

/-! ## ML-KEM-768 -/

/-- What key generation keeping `Â` with the implementation `v` writes of `scratch`. -/
def writtenKg768 (v : Sample4Impl) : List (String × Nat) :=
  if Impl.MlKem.X86_64.keyGenKeeps v.callee then [("scratch", KeyGenMat.scrKg768)] else []

theorem keyGenM_written (v : Sample4Impl) (s : State) (t : List Leak) (s' : State)
    (hs : (KeyGenMat.bodyKG (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee))).pre s)
    (he : Exec isa (Impl.MlKem.X86_64.keyGenM v.callee) s t s') :
    Sig.writtenWithin (X86_64.abi.withConsts []) Spec.MlKem.keyGenMatrixSig (writtenKg768 v) s s' := by
  have hp := (KeyGenMat.keyGenImpM ⟨s, hs⟩).pre s hs
  unfold writtenKg768
  by_cases hk : Impl.MlKem.X86_64.keyGenKeeps v.callee = true
  · rw [ite_eq_left hk]
    simp [Sig.writtenWithin, X86_64.abi, VG.X86_64.argRegs, Abi.withConsts, Spec.MlKem.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, Sig.words, Param.words, ArgWord.bits, Sig.arrays]
    intro i h1 h2
    exact KeyGenMat.keyGenM_keep v hk hp he h1 (by simp only [Elem.size] at h2; exact h2)
  · rw [ite_eq_right hk]
    simp [Sig.writtenWithin]

theorem wipedKg768_le (c : Impl.MlKem.X86_64.Callee4) : Impl.MlKem.X86_64.wipedKg768 c ≤ 26624 := by
  unfold Impl.MlKem.X86_64.wipedKg768; split <;> decide

/-- `vg_mlkem768_keygen_matrix`'s body, with the bytes of `scratch` from
`wipedKg768` on unchanged. -/
theorem keyGenM_tail (v : Sample4Impl) (hsat : ∃ s, (KeyGenMat.bodyKG fun _ B => B).pre s) :
    Verified X86_64.target (Impl.MlKem.X86_64.keyGenM v.callee) (Spec.MlKem.keyGenMatrixSig.contract abi
      (pre := fun _seed _ek dk _scratch m => MatrixFlagZero mlKem768 (bytesAt m (dk + 2400) 4616))
      (post := tail4 (Impl.MlKem.X86_64.wipedKg768 v.callee) 26624
        (Scrubbed.keyGenMatrixWritePost (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee)) abi.ptrBits))
      (writeArgs := true) (stack := 32)
      (leak := some fun seed _ek dk _scratch m =>
        leakRho (keyGenRho mlKem768 (bytesAt m seed 32)) ++ leakRho (bytesAt m (dk + 2400) 4616))) :=
  Verified.tail_of_written (KeyGenMat.keyGenM_verified v hsat) (by decide) (keyGenM_written v)
    (tail4_of _ (fun _ _ _ _ => by
        simp [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.arrays, Elem.size])
      (by
        by_cases hc : Impl.MlKem.X86_64.keyGenKeeps v.callee <;>
          simp [Impl.MlKem.X86_64.wipedKg768, writtenKg768, hc]))

/-- `vg_mlkem768_keygen_matrix` before the cleanup of its registers and
stack: its body (`keyGenM_tail`), then a wipe of the part of `scratch` it
writes. -/
theorem keyGenMatrixWW (v : Sample4Impl) (z : ZeroizeImpl) :
    Verified X86_64.target (Impl.MlKem.X86_64.keyGenMW v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrixWriteContract X86_64.abi 56 (Impl.MlKem.X86_64.wipedKg768 v.callee)
        (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee))) :=
  Verified.callWipeTail' (ps₁ := Spec.MlKem.keyGenMatrixSig.params.dropLast) (ps₂ := []) (i := 3)
    (keyGenM_tail v ⟨keyGenMatrixSat 1184 7016 26624, by
      sig_pre [Scrubbed.keyGenMatrixWriteBodyContract, Spec.MlKem.keyGenMatrixSig,
        Spec.MlKem.keyGenMatrixSigOf, Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen,
        Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩)
    z.verified (by decide) (by decide) rfl rfl (by unfold Impl.MlKem.X86_64.wipedKg768; split <;> decide)
    (by unfold Impl.MlKem.X86_64.wipedKg768; split <;> decide) (by decide) (KeyGenMat.keyGenM_spSafe v)
    (KeyGenMat.keyGenM_xd v) z.spSafe z.noMx (by rw [z.xd]) (by decide)
    (by
      intro vs m₁ m₂ hlen hb h
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
        Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ at h
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : bytesAt m₁ (c + 2400) 4616 = bytesAt m₂ (c + 2400) 4616 :=
        bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)
      rw [← e]
      exact h)
    (tail4_local _ (fun _ _ _ _ => by
        simp [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil, Elem.size])
      (by decide)
      (by
        intro vs m₁ m₂ m' x hlen hb h
        obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
        simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
          Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
          Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ m' x at h
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₂ m' x
        dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.keyGenMatrixWritePost, Scrubbed.keyGenPost] at h ⊢
        have e : bytesAt m₁ (c + 2400) 4616 = bytesAt m₂ (c + 2400) 4616 :=
          bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)
        rw [← bytesAt_agree0 hb.1 (by decide) (n := 32) (by decide),
          show a + 32 = a + BitVec.ofNat 64 32 from rfl,
          ← bytesAt_agree hb.1 (by decide) (o := 32) (n := 32) (by decide), ← e]
        exact h))
    (tail4_out _ (fun _ _ _ _ => by
        simp [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil, Elem.size])
      (wipedKg768_le _) (by decide)
      (by
        intro vs m m₁ m₂ x hlen hpw hb h
        obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
        simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
          Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
          Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768, List.getD_cons_succ, List.getD_cons_zero] at hb
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
        dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.keyGenMatrixWritePost, Scrubbed.keyGenPost] at h ⊢
        have hdk := hb.2.2.1 (pw_disj hpw (i := 2) (j := 3) (by decide) (Nat.lt_succ_self _) rfl)
        have e : bytesAt m₁ (c + 2400) 4616 = bytesAt m₂ (c + 2400) 4616 :=
          bytesAt_agree hdk (by decide) (o := 2400) (n := 4616) (by decide)
        rw [← bytesAt_agree0 (hb.2.1 (pw_disj hpw (i := 1) (j := 3) (by decide) (Nat.lt_succ_self _) rfl)) (by decide) (n := 1184) (by decide),
          ← bytesAt_agree0 hdk (by decide) (n := 2400) (by decide), ← e]
        exact h))
    (wipedTail4 _ _ _)
    ⟨keyGenMatrixSat 1184 7016 26624, by
      sig_pre [Scrubbed.keyGenMatrixWriteContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf,
        Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩
    (by
      intro vs m₁ m₂ hlen hb
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
        Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
      change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₁ =
        Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      have e : bytesAt m₁ (c + 2400) 4616 = bytesAt m₂ (c + 2400) 4616 :=
        bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)
      rw [bytesAt_agree0 hb.1 (by decide) (n := 32) (by decide), e])

theorem keyGenMW_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.keyGenMW v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  callWipe_spSafe (KeyGenMat.keyGenM_spSafe v) z.spSafe

/-- `vg_mlkem768_keygen_matrix` as emitted writes `rsp` nowhere. -/
theorem keyGenMatrix_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.keyGenM (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (keyGenMW_spSafe v z)

/-- Decapsulation reading `Â` where `dk` holds it writes `scratch` within
`writtenEnc768`: where it reads `Â`, within the first `scr768` bytes
(`kemDecapsMat_narrow768`); where it samples it, as `decaps`, on `dk`
narrowed to the key (`run_narrowArg`). -/
theorem decapsM_written (v : Sample4Impl) (s : State) (t : List Leak) (s' : State)
    (hs : (DecapsMat.bodyK (MatrixGiven mlKem768)).pre s)
    (he : Exec isa (Impl.MlKem.X86_64.decapsM v.callee) s t s') :
    Sig.writtenWithin (X86_64.abi.withConsts []) Spec.MlKem.decapsMatrixSig (writtenEnc768 v) s s' := by
  have hsp := DecapsMat.decapsM_spSafe v
  have hxd := DecapsMat.decapsM_xd v
  unfold Impl.MlKem.X86_64.decapsM Impl.MlKem.X86_64.decapsMWith at he hsp hxd
  unfold writtenEnc768
  match hm : v.callee.s16, hb : v.callee.batchH16 with
  | none, _ => simp [Sig.writtenWithin]
  | some _, none => simp [Sig.writtenWithin]
  | some (m, c), some b =>
    simp only [hm, Option.isSome_some, ite_true] at he hsp hxd
    simp [Sig.writtenWithin, X86_64.abi, VG.X86_64.argRegs, Abi.withConsts, Spec.MlKem.decapsMatrixSig,
      Spec.MlKem.decapsMatrixSigOf, Sig.words, Param.words, ArgWord.bits, Sig.arrays]
    intro i h1 h2
    simp only [Elem.size] at h2
    obtain ⟨u, eb, hS, ev⟩ := DecapsMat.testWord_run _ s (DecapsMat.flag768.flag hs).1
    simp only [Impl.MlKem.X86_64.onWord] at he hsp hxd
    have hF : Impl.MlKem.X86_64.kem768w.flagAt = 7008 := rfl
    rw [hF] at he hsp hxd
    obtain ⟨_, _, _, a, e, -⟩ := Exec.seq_inv he
    · have x := Exec.block_eq (T := X86_64.target) a
      rw [eb] at x
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj x)
      rw [← hS.mem, ← hS.gpr .rcx (by decide)]
      simp only [Code.iteCold, Code.all, Bool.and_eq_true] at hsp
      cases (VG.Exec.iteCold_iff (M := isa)).mp e with
      | iteT hc e₁ =>
        have hp : decide (1 ≤ DecapsMat.flagW 7008 s) = true := Option.some.inj (ev.symm.trans hc)
        have hu : (DecapsMat.bodyK (MatrixOf mlKem768)).pre u :=
          (DecapsMat.flag768.pre_same _ hS).mpr (DecapsMat.flag768.mono hs fun hg => by
            rcases hg with hz | hm'
            · rw [DecapsMat.flagW_zero DecapsMat.flag768.hF DecapsMat.flag768.hl hz] at hp
              exact absurd hp (by decide)
            · exact hm')
        have hk := DecapsMat.matPre u hu
        obtain ⟨-, hwr, -, -, -, -, d5, -, -, -, -, -, -, -, b4, -, -, -, o4⟩ := id hk.1
        refine verified_keepTail (DecapsMat.kemDecapsMat_narrow768 v ⟨u, hk⟩) (SpSafe.of_all hsp.2.1.2)
          (by simp only [Code.x86_64Depth, Code.iteCold, Nat.max_le] at hxd; exact hxd.2.1.2)
          (DecapsMat.decapsKM_pre (by decide) hk) (by rw [hwr]; exact prefix2 (by decide)) e₁ o4
          (fun r hr => ?_) b4 h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact .inr d5
        · exact .inl rfl
      | iteF _ e₂ =>
        have hu : (DecapsMat.bodyK (MatrixGiven mlKem768)).pre u := (DecapsMat.flag768.pre_same _ hS).mpr hs
        have hp : ∀ vs m, Curry.apply (Spec.MlKem.decapsMatrixSig.words 64)
            (fun dk _ct _key _scratch m =>
              MatrixGiven mlKem768 (dkRho mlKem768 (bytesAt m dk 2400)) (bytesAt m (dk + 2400) 4616)) vs m →
            Curry.apply (Proof.MlKem.decapsSig.words 64) (fun _ _ _ _ _ => True) vs m :=
          fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial
        obtain ⟨s₁, f, rfl, -⟩ := argRegions.run_narrowArg (ps₁ := []) (nm := "dk") (w := false) (e := .u8)
          (n := 2400) (n' := 7016)
          (ps₂ := [("ct", .array false .u8 1088), ("key", .array true .u8 32), ("scratch", .array true .u64 3328)])
          (ret := some .u32) (by decide) Scrubbed.allArrays_nil (decaps_verified v) hp hu e₂
        have hW := decaps_written v _ _ _ (argRegions.pre_narrowArg (ps₁ := []) (n := 2400) (n' := 7016)
          (by decide) Scrubbed.allArrays_nil hp hu) f
        unfold writtenEnc768 at hW
        simp only [hm, hb, Option.isSome_some, Bool.and_self, ite_true] at hW
        simp [Sig.writtenWithin, X86_64.abi, VG.X86_64.argRegs, Abi.withConsts, Proof.MlKem.decapsSig,
          Sig.words, Param.words, ArgWord.bits, Sig.arrays] at hW
        have := hW i h1 (by simpa only [Elem.size] using h2)
        exact this

/-- `vg_mlkem768_decaps_matrix`'s body, with the bytes of `scratch` from
`wipedEnc768` on unchanged. -/
theorem decapsM_tail (v : Sample4Impl) (hsat : ∃ s, (DecapsMat.bodyK (MatrixGiven mlKem768)).pre s) :
    Verified X86_64.target (Impl.MlKem.X86_64.decapsM v.callee) (Spec.MlKem.decapsMatrixSig.contract abi
      (pre := fun dk _ct _key _scratch m =>
        MatrixGiven mlKem768 (dkRho mlKem768 (bytesAt m dk 2400)) (bytesAt m (dk + 2400) 4616))
      (post := tail4 (Impl.MlKem.X86_64.wipedEnc768 v.callee) 26624 (Scrubbed.decapsPost abi.ptrBits))
      (writeArgs := true) (stack := 32)
      (leak := some fun dk _ct _key _scratch m =>
        leakRho (dkRho mlKem768 (bytesAt m dk 2400)) ++ leakRho (bytesAt m (dk + 2400) 4616))) :=
  Verified.tail_of_written (DecapsMat.decapsM_verified v hsat) (by decide) (decapsM_written v)
    (tail4_of _ (fun _ _ _ _ => by
        simp [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.arrays, Elem.size])
      (by
        by_cases hc : (v.callee.s16.isSome && v.callee.batchH16.isSome) = true <;>
          simp only [Impl.MlKem.X86_64.wipedEnc768, writtenEnc768, hc, ite_true, ite_false,
            List.mem_singleton, List.not_mem_nil, or_true, or_false, Bool.false_eq_true]))

/-- `vg_mlkem768_decaps_matrix` before the cleanup of its registers and
stack: its body (`decapsM_tail`), then a wipe of the part of `scratch`
it writes. -/
theorem decapsMatrixW (v : Sample4Impl) (z : ZeroizeImpl) :
    Verified X86_64.target (Impl.MlKem.X86_64.decapsMW v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrixContract X86_64.abi 56 (Impl.MlKem.X86_64.wipedEnc768 v.callee)) :=
  Verified.callWipeTail' (ps₁ := Spec.MlKem.decapsMatrixSig.params.dropLast) (ps₂ := []) (i := 3)
    (decapsM_tail v ⟨decapsMatrixSat 7016 1088 26624, by
      sig_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
        Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact .inl (Scrubbed.flagZero_zeros _ _ _ rfl) | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩)
    z.verified (by decide) (by decide) rfl rfl (by unfold Impl.MlKem.X86_64.wipedEnc768; split <;> decide)
    (by unfold Impl.MlKem.X86_64.wipedEnc768; split <;> decide) (by decide) (DecapsMat.decapsM_spSafe v)
    (DecapsMat.decapsM_xd v) z.spSafe z.noMx (by rw [z.xd]) (by decide)
    (by
      intro vs m₁ m₂ hlen hb h
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
        Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ at h
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e := bytesAt_agree hb.1 (by decide) (o := 2400) (n := 4616) (by decide)
      rw [show BitVec.ofNat 64 2400 = (2400 : Addr) from rfl] at e
      rw [← bytesAt_agree0 hb.1 (by decide) (n := 2400) (by decide), ← e]
      exact h)
    (tail4_local _ (fun _ _ _ _ => by
        simp [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil, Elem.size])
      (by decide)
      (by
        intro vs m₁ m₂ m' x hlen hb h
        obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
        simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
          Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
          Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ m' x at h
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₂ m' x
        dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.decapsPost] at h ⊢
        rw [← bytesAt_agree0 hb.1 (by decide) (n := 2400) (by decide),
          ← bytesAt_agree0 hb.2.1 (by decide) (n := 1088) (by decide)]
        exact h))
    (tail4_out _ (fun _ _ _ _ => by
        simp [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil, Elem.size])
      (wipedEnc768_le _) (by decide)
      (by
        intro vs m m₁ m₂ x hlen hpw hb h
        obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
        simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
          List.getD_cons_succ, List.getD_cons_zero, Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen,
          Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
        dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.decapsPost] at h ⊢
        rw [← bytesAt_agree0 (hb.2.2.1 (pw_disj hpw (i := 2) (j := 3) (by decide) (Nat.lt_succ_self _) rfl)) (by decide) (n := 32) (by decide)]
        exact h))
    (wipedTail4 _ _ _)
    ⟨decapsMatrixSat 7016 1088 26624, by
      sig_pre [Scrubbed.decapsMatrixContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
        Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact .inl (Scrubbed.flagZero_zeros _ _ _ rfl) | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩
    (by
      intro vs m₁ m₂ hlen hb
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
        Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
      change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₁ =
        Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      have e := bytesAt_agree hb.1 (by decide) (o := 2400) (n := 4616) (by decide)
      rw [show BitVec.ofNat 64 2400 = (2400 : Addr) from rfl] at e
      rw [bytesAt_agree0 hb.1 (by decide) (n := 2400) (by decide), e])

theorem decapsMW_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.decapsMW v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  callWipe_spSafe (DecapsMat.decapsM_spSafe v) z.spSafe

/-- `vg_mlkem768_decaps_matrix` as emitted writes `rsp` nowhere. -/
theorem decapsMatrix_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.decapsM (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (decapsMW_spSafe v z)

/-- `keyGenMatrix_wiped` without its frame record. -/
theorem keyGenMatrix_wiped.body (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGenM.body (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrixWriteContract X86_64.abi 56 (Impl.MlKem.X86_64.wipedKg768 v.callee)
        (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee))) 32 := by
  rcases wipedKg768_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrixWriteApi (Impl.MlKem.X86_64.wipedKg768 v.callee)
        (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee)))
      { code := Impl.MlKem.X86_64.keyGenMW v.callee v.suffix z.name z.code
        verified := keyGenMatrixWW v z
        spSafe := keyGenMW_spSafe v z } _ (keyGenMatrixWriteOut _ _ _)
      (by unfold Impl.MlKem.X86_64.keyGenMW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGenM) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcxj)
  · exact verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrixWriteApi (Impl.MlKem.X86_64.wipedKg768 v.callee)
        (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee)))
      { code := Impl.MlKem.X86_64.keyGenMW v.callee v.suffix z.name z.code
        verified := keyGenMatrixWW v z
        spSafe := keyGenMW_spSafe v z } _ (keyGenMatrixWriteOut _ _ _)
      (by unfold Impl.MlKem.X86_64.keyGenMW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGenM) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx)

/-- `keyGenMatrix_scrubbed`, with the bytes of `scratch` it zeroes and those
after the key. -/
theorem keyGenMatrix_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGenM (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrixWriteContract X86_64.abi 72 (Impl.MlKem.X86_64.wipedKg768 v.callee)
        (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee))) 32 := by
  have hf : (Impl.MlKem.X86_64.keyGenMW v.callee v.suffix z.name z.code).x86_64Depth ≤ 56 ∧
      (UpperLock.inames (Impl.MlKem.X86_64.keyGenMW v.callee v.suffix z.name z.code)).isEmpty = true := by
    rcases wipedKg768_cases v.callee with e | e
    · exact fill_facts (by unfold Impl.MlKem.X86_64.keyGenMW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGenM) (z_side v z)) stub_rcxj
    · exact fill_facts (by unfold Impl.MlKem.X86_64.keyGenMW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGenM) (z_side v z)) stub_rcx
  exact goFramed_scrubKs (c := Impl.MlKem.X86_64.keyGenMW v.callee v.suffix z.name z.code) (n := 56) (keyGenMatrix_wiped.body v z)
    (keyGenMatrixWriteOut _ _ _) (keyGenMW_spSafe v z) hf.1 (Nat.le_refl _) hf.2
    (hsat := by
      exact ⟨keyGenMatrixSat 1184 7016 26624, by
        sig_pre [Scrubbed.keyGenMatrixWriteContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf,
          Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
          Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768, X86_64.abi, VG.X86_64.argRegs]
        sig_and_intros
        all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩)

/-- `Spec.MlKem.keyGenMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem keyGenMatrix_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGenM (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.keyGenMatrixApi.contract X86_64.abi 72) 32 :=
  Scrubbed.keyGenMatrixWrite_spec (keyGenMatrix_wiped v z) id

/-- What it leaves in `scratch` and after the key is public. -/
theorem keyGenMatrix_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.keyGenMatrixOut.Of X86_64.abi (Impl.MlKem.X86_64.Fn.keyGenM (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.keyGenMatrixApi.contract X86_64.abi 72) :=
  Scrubbed.keyGenMatrixWrite_public (keyGenMatrix_wiped v z)

/-- `decapsMatrix_wiped` without its frame record. -/
theorem decapsMatrix_wiped.body (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decapsM.body (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrixContract X86_64.abi 56 (Impl.MlKem.X86_64.wipedEnc768 v.callee)) 32 := by
  rcases wipedEnc768_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.decapsMatrixApi (Impl.MlKem.X86_64.wipedEnc768 v.callee))
      { code := Impl.MlKem.X86_64.decapsMW v.callee v.suffix z.name z.code
        verified := decapsMatrixW v z
        spSafe := decapsMW_spSafe v z } _ (decapsMatrixOut _ _)
      (by unfold Impl.MlKem.X86_64.decapsMW; exact callWipe_fillE _ e _ _ (body_side z v.sides.decapsM) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcxz)
  · exact verifiedScrubbedAllFill (api := Scrubbed.decapsMatrixApi (Impl.MlKem.X86_64.wipedEnc768 v.callee))
      { code := Impl.MlKem.X86_64.decapsMW v.callee v.suffix z.name z.code
        verified := decapsMatrixW v z
        spSafe := decapsMW_spSafe v z } _ (decapsMatrixOut _ _)
      (by unfold Impl.MlKem.X86_64.decapsMW; exact callWipe_fillE _ e _ _ (body_side z v.sides.decapsM) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx)

/-- `decapsMatrix_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decapsM (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrixContract X86_64.abi 72 (Impl.MlKem.X86_64.wipedEnc768 v.callee)) 32 := by
  have hf : (Impl.MlKem.X86_64.decapsMW v.callee v.suffix z.name z.code).x86_64Depth ≤ 56 ∧
      (UpperLock.inames (Impl.MlKem.X86_64.decapsMW v.callee v.suffix z.name z.code)).isEmpty = true := by
    rcases wipedEnc768_cases v.callee with e | e
    · exact fill_facts (by unfold Impl.MlKem.X86_64.decapsMW; exact callWipe_fillE _ e _ _ (body_side z v.sides.decapsM) (z_side v z)) stub_rcxz
    · exact fill_facts (by unfold Impl.MlKem.X86_64.decapsMW; exact callWipe_fillE _ e _ _ (body_side z v.sides.decapsM) (z_side v z)) stub_rcx
  exact goFramed_scrubKs (c := Impl.MlKem.X86_64.decapsMW v.callee v.suffix z.name z.code) (n := 56) (decapsMatrix_wiped.body v z)
    (decapsMatrixOut _ _) (decapsMW_spSafe v z) hf.1 (Nat.le_refl _) hf.2
    (hsat := by
      exact ⟨decapsMatrixSat 7016 1088 26624, by
        sig_pre [Scrubbed.decapsMatrixContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
          Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
          Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768, X86_64.abi, VG.X86_64.argRegs]
        sig_and_intros
        all_goals first | exact .inl (Scrubbed.flagZero_zeros _ _ _ rfl) | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩)

/-- `Spec.MlKem.decapsMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem decapsMatrix_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decapsM (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.decapsMatrixApi.contract X86_64.abi 72) 32 :=
  Scrubbed.decapsMatrix_spec (decapsMatrix_wiped v z) id

/-- What it leaves in `scratch` is public. -/
theorem decapsMatrix_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.decapsMatrixOut.Of X86_64.abi (Impl.MlKem.X86_64.Fn.decapsM (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.decapsMatrixApi.contract X86_64.abi 72) :=
  Scrubbed.decapsMatrix_public (decapsMatrix_wiped v z)

/-! ## ML-KEM-1024 -/

open VG.Proof.MlKem1024.X86_64 (writtenDec decaps1024_written decaps1024_verified)

/-- What key generation keeping `Â` with the implementation `v` writes of `scratch`. -/
def writtenKg1024 (v : Sample4Impl) : List (String × Nat) :=
  if Impl.MlKem.X86_64.keyGen1024Keeps v.callee then [("scratch", KeyGenMat.scrKg1024)] else []

theorem keyGen1024M_written (v : Sample4Impl) (s : State) (t : List Leak) (s' : State)
    (hs : (KeyGenMat.bodyKG1024 (KeyGenMat.kgFsel 4 (Impl.MlKem.X86_64.keyGen1024Keeps v.callee))).pre s)
    (he : Exec isa (Impl.MlKem.X86_64.keyGen1024M v.callee) s t s') :
    Sig.writtenWithin (X86_64.abi.withConsts []) Spec.MlKem1024.keyGenMatrixSig (writtenKg1024 v) s s' := by
  have hp := (KeyGenMat.keyGenImpM1024 ⟨s, hs⟩).pre s hs
  unfold writtenKg1024
  by_cases hk : Impl.MlKem.X86_64.keyGen1024Keeps v.callee = true
  · rw [ite_eq_left hk]
    simp [Sig.writtenWithin, X86_64.abi, VG.X86_64.argRegs, Abi.withConsts, Spec.MlKem1024.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, Sig.words, Param.words, ArgWord.bits, Sig.arrays]
    intro i h1 h2
    exact KeyGenMat.keyGen1024M_keep v hk hp he h1 (by simp only [Elem.size] at h2; exact h2)
  · rw [ite_eq_right hk]
    simp [Sig.writtenWithin]

theorem wipedKg1024_le (c : Impl.MlKem.X86_64.Callee4) : Impl.MlKem.X86_64.wipedKg1024 c ≤ 36352 := by
  unfold Impl.MlKem.X86_64.wipedKg1024; split <;> decide

/-- Decapsulation reading `Â` where `dk` holds it writes `scratch` within
`writtenDec`: where it reads `Â`, within the first 25632 bytes
(`kemDecapsMat_narrow1024`); where it samples it, as `decaps`, on `dk`
narrowed to the key (`run_narrowArg`). -/
theorem decaps1024M_written (v : Sample4Impl) (s : State) (t : List Leak) (s' : State)
    (hs : (DecapsMat.bodyK1024 (MatrixGiven mlKem1024)).pre s)
    (he : Exec isa (Impl.MlKem.X86_64.decaps1024M v.callee) s t s') :
    Sig.writtenWithin (X86_64.abi.withConsts []) Spec.MlKem1024.decapsMatrixSig (writtenDec v) s s' := by
  have hsp := DecapsMat.decaps1024M_spSafe v
  have hxd := DecapsMat.decaps1024M_xd v
  unfold Impl.MlKem.X86_64.decaps1024M Impl.MlKem.X86_64.decapsMWith at he hsp hxd
  unfold writtenDec
  match hm : v.callee.s16, hb : v.callee.batchH16 with
  | none, _ => simp [Sig.writtenWithin]
  | some _, none => simp [Sig.writtenWithin]
  | some (m, c), some b =>
    simp only [hm, Option.isSome_some, ite_true] at he hsp hxd
    simp [Sig.writtenWithin, X86_64.abi, VG.X86_64.argRegs, Abi.withConsts, Spec.MlKem1024.decapsMatrixSig,
      Spec.MlKem.decapsMatrixSigOf, Sig.words, Param.words, ArgWord.bits, Sig.arrays]
    intro i h1 h2
    simp only [Elem.size] at h2
    obtain ⟨u, eb, hS, ev⟩ := DecapsMat.testWord_run _ s (DecapsMat.flag1024.flag hs).1
    simp only [Impl.MlKem.X86_64.onWord] at he hsp hxd
    have hF : Impl.MlKem1024.X86_64.kem1024w.flagAt = 11360 := rfl
    rw [hF] at he hsp hxd
    obtain ⟨_, _, _, a, e, -⟩ := Exec.seq_inv he
    · have x := Exec.block_eq (T := X86_64.target) a
      rw [eb] at x
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj x)
      rw [← hS.mem, ← hS.gpr .rcx (by decide)]
      simp only [Code.iteCold, Code.all, Bool.and_eq_true] at hsp
      cases (VG.Exec.iteCold_iff (M := isa)).mp e with
      | iteT hc e₁ =>
        have hp : decide (1 ≤ DecapsMat.flagW 11360 s) = true := Option.some.inj (ev.symm.trans hc)
        have hu : (DecapsMat.bodyK1024 (MatrixOf mlKem1024)).pre u :=
          (DecapsMat.flag1024.pre_same _ hS).mpr (DecapsMat.flag1024.mono hs fun hg => by
            rcases hg with hz | hm'
            · rw [DecapsMat.flagW_zero DecapsMat.flag1024.hF DecapsMat.flag1024.hl hz] at hp
              exact absurd hp (by decide)
            · exact hm')
        have hk := DecapsMat.matPre1024 u hu
        obtain ⟨-, hwr, -, -, -, -, d5, -, -, -, -, -, -, -, b4, -, -, -, o4⟩ := id hk.1
        refine verified_keepTail (DecapsMat.kemDecapsMat_narrow1024 v ⟨u, hk⟩) (SpSafe.of_all hsp.2.1.2)
          (by simp only [Code.x86_64Depth, Code.iteCold, Nat.max_le] at hxd; exact hxd.2.1.2)
          (DecapsMat.decapsKM_pre (by decide) hk) (by rw [hwr]; exact prefix2 (by decide)) e₁ o4
          (fun r hr => ?_) b4 h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact .inr d5
        · exact .inl rfl
      | iteF _ e₂ =>
        have hu : (DecapsMat.bodyK1024 (MatrixGiven mlKem1024)).pre u := (DecapsMat.flag1024.pre_same _ hS).mpr hs
        have hp : ∀ vs m, Curry.apply (Spec.MlKem1024.decapsMatrixSig.words 64)
            (fun dk _ct _key _scratch m =>
              MatrixGiven mlKem1024 (dkRho mlKem1024 (bytesAt m dk 3168)) (bytesAt m (dk + 3168) 8200)) vs m →
            Curry.apply (Proof.MlKem1024.decapsSig.words 64) (fun _ _ _ _ _ => True) vs m :=
          fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial
        obtain ⟨s₁, f, rfl, -⟩ := argRegions.run_narrowArg (ps₁ := []) (nm := "dk") (w := false) (e := .u8)
          (n := 3168) (n' := 11368)
          (ps₂ := [("ct", .array false .u8 1568), ("key", .array true .u8 32), ("scratch", .array true .u64 4544)])
          (ret := some .u32) (by decide) Scrubbed.allArrays_nil (decaps1024_verified v) hp hu e₂
        have hW := decaps1024_written v _ _ _ (argRegions.pre_narrowArg (ps₁ := []) (n := 3168) (n' := 11368)
          (by decide) Scrubbed.allArrays_nil hp hu) f
        unfold writtenDec at hW
        simp only [hm, hb, Option.isSome_some, Bool.and_self, ite_true] at hW
        simp [Sig.writtenWithin, X86_64.abi, VG.X86_64.argRegs, Abi.withConsts, Proof.MlKem1024.decapsSig,
          Sig.words, Param.words, ArgWord.bits, Sig.arrays] at hW
        have := hW i h1 (by simpa only [Elem.size] using h2)
        exact this

/-- `vg_mlkem1024_keygen_matrix`'s body, with the bytes of `scratch` from
`wipedKg1024` on unchanged. -/
theorem keyGen1024M_tail (v : Sample4Impl) (hsat : ∃ s, (KeyGenMat.bodyKG1024 fun _ B => B).pre s) :
    Verified X86_64.target (Impl.MlKem.X86_64.keyGen1024M v.callee) (Spec.MlKem1024.keyGenMatrixSig.contract abi
      (pre := fun _seed _ek dk _scratch m => MatrixFlagZero mlKem1024 (bytesAt m (dk + 3168) 8200))
      (post := tail4 (Impl.MlKem.X86_64.wipedKg1024 v.callee) 36352
        (Scrubbed.keyGenMatrix1024WritePost (KeyGenMat.kgFsel 4 (Impl.MlKem.X86_64.keyGen1024Keeps v.callee)) abi.ptrBits))
      (writeArgs := true) (stack := 32)
      (leak := some fun seed _ek dk _scratch m =>
        leakRho (keyGenRho mlKem1024 (bytesAt m seed 32)) ++ leakRho (bytesAt m (dk + 3168) 8200))) :=
  Verified.tail_of_written (KeyGenMat.keyGen1024M_verified v hsat) (by decide) (keyGen1024M_written v)
    (tail4_of _ (fun _ _ _ _ => by
        simp [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.arrays, Elem.size])
      (by
        by_cases hc : Impl.MlKem.X86_64.keyGen1024Keeps v.callee <;>
          simp [Impl.MlKem.X86_64.wipedKg1024, writtenKg1024, hc]))

/-- `vg_mlkem1024_decaps_matrix`'s body, with the bytes of `scratch` from
`wipedDec1024` on unchanged. -/
theorem decaps1024M_tail (v : Sample4Impl) (hsat : ∃ s, (DecapsMat.bodyK1024 (MatrixGiven mlKem1024)).pre s) :
    Verified X86_64.target (Impl.MlKem.X86_64.decaps1024M v.callee) (Spec.MlKem1024.decapsMatrixSig.contract abi
      (pre := fun dk _ct _key _scratch m =>
        MatrixGiven mlKem1024 (dkRho mlKem1024 (bytesAt m dk 3168)) (bytesAt m (dk + 3168) 8200))
      (post := tail4 (Impl.MlKem.X86_64.wipedDec1024 v.callee) 36352 (Scrubbed.decaps1024Post abi.ptrBits))
      (writeArgs := true) (stack := 32)
      (leak := some fun dk _ct _key _scratch m =>
        leakRho (dkRho mlKem1024 (bytesAt m dk 3168)) ++ leakRho (bytesAt m (dk + 3168) 8200))) :=
  Verified.tail_of_written (DecapsMat.decaps1024M_verified v hsat) (by decide) (decaps1024M_written v)
    (tail4_of _ (fun _ _ _ _ => by
        simp [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.arrays, Elem.size])
      (by
        by_cases hc : (v.callee.s16.isSome && v.callee.batchH16.isSome) = true <;>
          simp only [Impl.MlKem.X86_64.wipedDec1024, writtenDec, hc, ite_true, ite_false,
            List.mem_singleton, List.not_mem_nil, or_true, or_false, Bool.false_eq_true]))

theorem keyGenMatrix1024WriteOut (stack w : Nat) (F : List Byte → List Byte → List Byte) :
    Scrub.PostOut (Scrubbed.keyGenMatrix1024WriteContract X86_64.abi stack w F)
      (Spec.MlKem1024.keyGenMatrixSig.retBits 64) :=
  Scrub.postOut_of_local Scrub.ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.keyGenMatrix1024WritePost,
      Scrubbed.keyGen1024Post] at h ⊢
    obtain ⟨⟨h1, ht, hl⟩, h2⟩ := h
    have e : bytesAt m₁ (c + 3168) 8200 = bytesAt m₂ (c + 3168) 8200 :=
      bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)
    refine ⟨⟨?_, ?_, fun hx => ?_⟩, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    · rw [← bytesAt_agree0 hb.2.1 (by decide) (n := 1568) (by decide),
        ← bytesAt_agree0 hb.2.2.1 (by decide) (n := 3168) (by decide)]
      exact h1
    · rw [← e]
      exact ht
    · rw [← e]
      exact hl hx

theorem decapsMatrix1024Out (stack w : Nat) :
    Scrub.PostOut (Scrubbed.decapsMatrix1024Contract X86_64.abi stack w)
      (Spec.MlKem1024.decapsMatrixSig.retBits 64) :=
  Scrub.postOut_of_local Scrub.ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.decaps1024Post] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide)]
    exact h1

/-- `vg_mlkem1024_keygen_matrix` before the cleanup of its registers and
stack: its body (`keyGen1024M_tail`), then a wipe of the part of `scratch`
it writes. -/
theorem keyGenMatrix1024W (v : Sample4Impl) (z : ZeroizeImpl) :
    Verified X86_64.target (Impl.MlKem.X86_64.keyGen1024MW v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrix1024WriteContract X86_64.abi 56 (Impl.MlKem.X86_64.wipedKg1024 v.callee)
        (KeyGenMat.kgFsel 4 (Impl.MlKem.X86_64.keyGen1024Keeps v.callee))) :=
  Verified.callWipeTail' (ps₁ := Spec.MlKem1024.keyGenMatrixSig.params.dropLast) (ps₂ := []) (i := 3)
    (keyGen1024M_tail v ⟨keyGenMatrixSat 1568 11368 36352, by
      sig_pre [Scrubbed.keyGenMatrix1024WriteBodyContract, Spec.MlKem1024.keyGenMatrixSig,
        Spec.MlKem.keyGenMatrixSigOf, Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen,
        Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩)
    z.verified (by decide) (by decide) rfl rfl (by unfold Impl.MlKem.X86_64.wipedKg1024; split <;> decide)
    (by unfold Impl.MlKem.X86_64.wipedKg1024; split <;> decide) (by decide) (KeyGenMat.keyGen1024M_spSafe v)
    (KeyGenMat.keyGen1024M_xd v) z.spSafe z.noMx (by rw [z.xd]) (by decide)
    (by
      intro vs m₁ m₂ hlen hb h
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
        Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ at h
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : bytesAt m₁ (c + 3168) 8200 = bytesAt m₂ (c + 3168) 8200 :=
        bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)
      rw [← e]
      exact h)
    (tail4_local _ (fun _ _ _ _ => by
        simp [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil, Elem.size])
      (by decide)
      (by
        intro vs m₁ m₂ m' x hlen hb h
        obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
        simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
          Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
          Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ m' x at h
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₂ m' x
        dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.keyGenMatrix1024WritePost, Scrubbed.keyGen1024Post] at h ⊢
        have e : bytesAt m₁ (c + 3168) 8200 = bytesAt m₂ (c + 3168) 8200 :=
          bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)
        rw [← bytesAt_agree0 hb.1 (by decide) (n := 32) (by decide),
          show a + 32 = a + BitVec.ofNat 64 32 from rfl,
          ← bytesAt_agree hb.1 (by decide) (o := 32) (n := 32) (by decide), ← e]
        exact h))
    (tail4_out _ (fun _ _ _ _ => by
        simp [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil, Elem.size])
      (wipedKg1024_le _) (by decide)
      (by
        intro vs m m₁ m₂ x hlen hpw hb h
        obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
        simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
          Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
          Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024, List.getD_cons_succ, List.getD_cons_zero] at hb
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
        dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.keyGenMatrix1024WritePost, Scrubbed.keyGen1024Post] at h ⊢
        have hdk := hb.2.2.1 (pw_disj hpw (i := 2) (j := 3) (by decide) (Nat.lt_succ_self _) rfl)
        have e : bytesAt m₁ (c + 3168) 8200 = bytesAt m₂ (c + 3168) 8200 :=
          bytesAt_agree hdk (by decide) (o := 3168) (n := 8200) (by decide)
        rw [← bytesAt_agree0 (hb.2.1 (pw_disj hpw (i := 1) (j := 3) (by decide) (Nat.lt_succ_self _) rfl)) (by decide) (n := 1568) (by decide),
          ← bytesAt_agree0 hdk (by decide) (n := 3168) (by decide), ← e]
        exact h))
    (wipedTail4 _ _ _)
    ⟨keyGenMatrixSat 1568 11368 36352, by
      sig_pre [Scrubbed.keyGenMatrix1024WriteContract, Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf,
        Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩
    (by
      intro vs m₁ m₂ hlen hb
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
        Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
      change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₁ =
        Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      have e : bytesAt m₁ (c + 3168) 8200 = bytesAt m₂ (c + 3168) 8200 :=
        bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)
      rw [bytesAt_agree0 hb.1 (by decide) (n := 32) (by decide), e])

theorem keyGen1024MW_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.keyGen1024MW v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  callWipe_spSafe (KeyGenMat.keyGen1024M_spSafe v) z.spSafe

/-- `vg_mlkem1024_keygen_matrix` as emitted writes `rsp` nowhere. -/
theorem keyGenMatrix1024_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.keyGen1024M (level v z) v.callee v.suffix z.name z.code).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (keyGen1024MW_spSafe v z)

/-- `vg_mlkem1024_decaps_matrix` before the cleanup of its registers and
stack: its body (`decaps1024M_tail`), then a wipe of the part of `scratch`
it writes. -/
theorem decapsMatrix1024W (v : Sample4Impl) (z : ZeroizeImpl) :
    Verified X86_64.target (Impl.MlKem.X86_64.decaps1024MW v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrix1024Contract X86_64.abi 56 (Impl.MlKem.X86_64.wipedDec1024 v.callee)) :=
  Verified.callWipeTail' (ps₁ := Spec.MlKem1024.decapsMatrixSig.params.dropLast) (ps₂ := []) (i := 3)
    (decaps1024M_tail v ⟨decapsMatrixSat 11368 1568 36352, by
      sig_pre [Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
        Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact .inl (Scrubbed.flagZero_zeros _ _ _ rfl) | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩)
    z.verified (by decide) (by decide) rfl rfl (wipedDec1024_le _)
    (Nat.lt_of_le_of_lt (wipedDec1024_le _) (by decide)) (by decide) (DecapsMat.decaps1024M_spSafe v)
    (DecapsMat.decaps1024M_xd v) z.spSafe z.noMx (by rw [z.xd]) (by decide)
    (by
      intro vs m₁ m₂ hlen hb h
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
        Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ at h
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e := bytesAt_agree hb.1 (by decide) (o := 3168) (n := 8200) (by decide)
      rw [show BitVec.ofNat 64 3168 = (3168 : Addr) from rfl] at e
      rw [← bytesAt_agree0 hb.1 (by decide) (n := 3168) (by decide), ← e]
      exact h)
    (tail4_local _ (fun _ _ _ _ => by
        simp [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil, Elem.size])
      (by decide)
      (by
        intro vs m₁ m₂ m' x hlen hb h
        obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
        simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
          Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
          Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ m' x at h
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₂ m' x
        dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.decaps1024Post] at h ⊢
        rw [← bytesAt_agree0 hb.1 (by decide) (n := 3168) (by decide),
          ← bytesAt_agree0 hb.2.1 (by decide) (n := 1568) (by decide)]
        exact h))
    (tail4_out _ (fun _ _ _ _ => by
        simp [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil, Elem.size])
      (wipedDec1024_le _) (by decide)
      (by
        intro vs m m₁ m₂ x hlen hpw hb h
        obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
        simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
          List.getD_cons_succ, List.getD_cons_zero, Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen,
          Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
        change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
        dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.decaps1024Post] at h ⊢
        rw [← bytesAt_agree0 (hb.2.2.1 (pw_disj hpw (i := 2) (j := 3) (by decide) (Nat.lt_succ_self _) rfl)) (by decide) (n := 32) (by decide)]
        exact h))
    (wipedTail4 _ _ _)
    ⟨decapsMatrixSat 11368 1568 36352, by
      sig_pre [Scrubbed.decapsMatrix1024Contract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
        Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact .inl (Scrubbed.flagZero_zeros _ _ _ rfl) | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩
    (by
      intro vs m₁ m₂ hlen hb
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
        Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
      change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₁ =
        Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      have e := bytesAt_agree hb.1 (by decide) (o := 3168) (n := 8200) (by decide)
      rw [show BitVec.ofNat 64 3168 = (3168 : Addr) from rfl] at e
      rw [bytesAt_agree0 hb.1 (by decide) (n := 3168) (by decide), e])

theorem decaps1024MW_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.decaps1024MW v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  callWipe_spSafe (DecapsMat.decaps1024M_spSafe v) z.spSafe

/-- `vg_mlkem1024_decaps_matrix` as emitted writes `rsp` nowhere. -/
theorem decapsMatrix1024_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.decaps1024M (level v z) v.callee v.suffix z.name z.code).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (decaps1024MW_spSafe v z)

/-- `keyGenMatrix1024_wiped` without its frame record. -/
theorem keyGenMatrix1024_wiped.body (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen1024M.body (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrix1024WriteContract X86_64.abi 56 (Impl.MlKem.X86_64.wipedKg1024 v.callee)
        (KeyGenMat.kgFsel 4 (Impl.MlKem.X86_64.keyGen1024Keeps v.callee))) 32 := by
  rcases wipedKg1024_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrix1024WriteApi (Impl.MlKem.X86_64.wipedKg1024 v.callee)
        (KeyGenMat.kgFsel 4 (Impl.MlKem.X86_64.keyGen1024Keeps v.callee)))
      { code := Impl.MlKem.X86_64.keyGen1024MW v.callee v.suffix z.name z.code
        verified := keyGenMatrix1024W v z
        spSafe := keyGen1024MW_spSafe v z } _ (keyGenMatrix1024WriteOut _ _ _)
      (by unfold Impl.MlKem.X86_64.keyGen1024MW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGen1024M) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcxk)
  · exact verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrix1024WriteApi (Impl.MlKem.X86_64.wipedKg1024 v.callee)
        (KeyGenMat.kgFsel 4 (Impl.MlKem.X86_64.keyGen1024Keeps v.callee)))
      { code := Impl.MlKem.X86_64.keyGen1024MW v.callee v.suffix z.name z.code
        verified := keyGenMatrix1024W v z
        spSafe := keyGen1024MW_spSafe v z } _ (keyGenMatrix1024WriteOut _ _ _)
      (by unfold Impl.MlKem.X86_64.keyGen1024MW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGen1024M) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx32)

/-- `keyGenMatrix1024_scrubbed`, with the bytes of `scratch` it zeroes and those after the key. -/
theorem keyGenMatrix1024_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen1024M (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrix1024WriteContract X86_64.abi 72 (Impl.MlKem.X86_64.wipedKg1024 v.callee)
        (KeyGenMat.kgFsel 4 (Impl.MlKem.X86_64.keyGen1024Keeps v.callee))) 32 := by
  have hf : (Impl.MlKem.X86_64.keyGen1024MW v.callee v.suffix z.name z.code).x86_64Depth ≤ 56 ∧
      (UpperLock.inames (Impl.MlKem.X86_64.keyGen1024MW v.callee v.suffix z.name z.code)).isEmpty = true := by
    rcases wipedKg1024_cases v.callee with e | e
    · exact fill_facts (by unfold Impl.MlKem.X86_64.keyGen1024MW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGen1024M) (z_side v z)) stub_rcxk
    · exact fill_facts (by unfold Impl.MlKem.X86_64.keyGen1024MW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGen1024M) (z_side v z)) stub_rcx32
  exact goFramed_scrubKs (c := Impl.MlKem.X86_64.keyGen1024MW v.callee v.suffix z.name z.code) (n := 56) (keyGenMatrix1024_wiped.body v z)
    (keyGenMatrix1024WriteOut _ _ _) (keyGen1024MW_spSafe v z) hf.1 (Nat.le_refl _) hf.2
    (hsat := by
      exact ⟨keyGenMatrixSat 1568 11368 36352, by
        sig_pre [Scrubbed.keyGenMatrix1024WriteContract, Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf,
          Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
          Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
        sig_and_intros
        all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩)

/-- `Spec.MlKem1024.keyGenMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem keyGenMatrix1024_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen1024M (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.keyGenMatrixApi.contract X86_64.abi 72) 32 :=
  Scrubbed.keyGenMatrix1024Write_spec (keyGenMatrix1024_wiped v z) id

/-- What it leaves in `scratch` and after the key is public. -/
theorem keyGenMatrix1024_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.keyGenMatrixOut.Of X86_64.abi
      (Impl.MlKem.X86_64.Fn.keyGen1024M (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.keyGenMatrixApi.contract X86_64.abi 72) :=
  Scrubbed.keyGenMatrix1024Write_public (keyGenMatrix1024_wiped v z)

/-- `decapsMatrix1024_wiped` without its frame record. -/
theorem decapsMatrix1024_wiped.body (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps1024M.body (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrix1024Contract X86_64.abi 56 (Impl.MlKem.X86_64.wipedDec1024 v.callee)) 32 := by
  rcases wipedDec1024_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.decapsMatrix1024Api (Impl.MlKem.X86_64.wipedDec1024 v.callee))
      { code := Impl.MlKem.X86_64.decaps1024MW v.callee v.suffix z.name z.code
        verified := decapsMatrix1024W v z
        spSafe := decaps1024MW_spSafe v z } _ (decapsMatrix1024Out _ _)
      (by unfold Impl.MlKem.X86_64.decaps1024MW; exact callWipe_fillE _ e _ _ (body_side z v.sides.decaps1024M) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx16z)
  · exact verifiedScrubbedAllFill (api := Scrubbed.decapsMatrix1024Api (Impl.MlKem.X86_64.wipedDec1024 v.callee))
      { code := Impl.MlKem.X86_64.decaps1024MW v.callee v.suffix z.name z.code
        verified := decapsMatrix1024W v z
        spSafe := decaps1024MW_spSafe v z } _ (decapsMatrix1024Out _ _)
      (by unfold Impl.MlKem.X86_64.decaps1024MW; exact callWipe_fillE _ e _ _ (body_side z v.sides.decaps1024M) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx32)

/-- `decapsMatrix1024_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix1024_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps1024M (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrix1024Contract X86_64.abi 72 (Impl.MlKem.X86_64.wipedDec1024 v.callee)) 32 := by
  have hf : (Impl.MlKem.X86_64.decaps1024MW v.callee v.suffix z.name z.code).x86_64Depth ≤ 56 ∧
      (UpperLock.inames (Impl.MlKem.X86_64.decaps1024MW v.callee v.suffix z.name z.code)).isEmpty = true := by
    rcases wipedDec1024_cases v.callee with e | e
    · exact fill_facts (by unfold Impl.MlKem.X86_64.decaps1024MW; exact callWipe_fillE _ e _ _ (body_side z v.sides.decaps1024M) (z_side v z)) stub_rcx16z
    · exact fill_facts (by unfold Impl.MlKem.X86_64.decaps1024MW; exact callWipe_fillE _ e _ _ (body_side z v.sides.decaps1024M) (z_side v z)) stub_rcx32
  exact goFramed_scrubKs (c := Impl.MlKem.X86_64.decaps1024MW v.callee v.suffix z.name z.code) (n := 56) (decapsMatrix1024_wiped.body v z)
    (decapsMatrix1024Out _ _) (decaps1024MW_spSafe v z) hf.1 (Nat.le_refl _) hf.2
    (hsat := by
      exact ⟨decapsMatrixSat 11368 1568 36352, by
        sig_pre [Scrubbed.decapsMatrix1024Contract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
          Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
          Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
        sig_and_intros
        all_goals first | exact .inl (Scrubbed.flagZero_zeros _ _ _ rfl) | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩)

/-- `Spec.MlKem1024.decapsMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem decapsMatrix1024_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps1024M (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.decapsMatrixApi.contract X86_64.abi 72) 32 :=
  Scrubbed.decapsMatrix1024_spec (decapsMatrix1024_wiped v z) id

/-- What it leaves in `scratch` is public. -/
theorem decapsMatrix1024_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.decapsMatrixOut.Of X86_64.abi
      (Impl.MlKem.X86_64.Fn.decaps1024M (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.decapsMatrixApi.contract X86_64.abi 72) :=
  Scrubbed.decapsMatrix1024_public (decapsMatrix1024_wiped v z)

end VG.Proof.MlKem.X86_64.MatrixScrub
