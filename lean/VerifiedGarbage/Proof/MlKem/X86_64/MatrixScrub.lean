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
`kemKeyGenH1024With` with `keepMat` (`KgMat.lean`) after the tail, where
every `SampleNTT` succeeded: the rows leave `Â` in `scratch` as 16-bit
polynomials (`MatB16`), which the tail does not write (`tail_okP`, its
writes `tailWs`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open KeyGen (rhoK kgDkX)

namespace KeyGenH

open KeyGen KeyGenM KeyGenH16

variable {K : Kem16}

section
variable {V : KgRep} {M : KMul} (W : KgWfB K.L) (WM : KgMWf K (tailWs K.L)) {i e hd : Nat} (F : RowWf K i e)
  (hi : i + 1 = K.L.k) (he : e = K.L.k * K.L.k) (T : TailWf K hd)
include W WM F hi he T

/-- The last row, the tail and `keepMat`, if every `SampleNTT` succeeded. -/
theorem lastM_ok {σ : State} (hp : (keyGenK K.L).pre σ) (hK : KgRowsOk V K.L M)
    {kc : Impl.Sha3.X86_64.Stream.Callee} (P : Proof.Sha3.X86_64.Permutation)
    (hKc : P.callee = kc) {s : State} (h₅ : KH K V σ i e hd s) :
    WP isa (ifOk (.seq (rowAt K M i) (.seq (tail K kc hd) (keepMat K)))) s (KEndM K.L σ) := by
  obtain hf := F.flg
  simp only [Bool.and_eq_true] at hf
  obtain ⟨hkc, hr⟩ := keepAll_spec hf.1
  refine ifOk_ok (fun s₆ hP hne => ?_) fun s₆ hP h0 => ?_
  · have ho := r15_ok h₅.mat.r15 hne
    obtain h₆ := h₅.keep W hp hP.b (hP.cs .r15 (by decide)) hkc hr hf.2
    refine WP.seq (WP.mono (row_ok W hp F hK h₆ ho) fun s₇ h₇ => ?_)
    rw [hi] at h₇
    refine WP.seq (WP.mono (tail_okP W hp T P hKc h₇ ho) fun s₈ ⟨hf₈, hP₈⟩ => ?_)
    obtain L₇ := h₇.kc.lay W hp
    obtain ho' : allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k) := by rw [← he]; exact ho
    exact keepMat_ok W WM hp hf₈ ho' fun e' he' =>
      L₇.keepPoly16 hP₈.b (WM.tm e' he')
        (h₇.mat.mat e' (by rw [he]; exact he') _ (aHat_eq ho' (div_lt_k he') (mod_lt_k he')))
  · have h₆ := h₅.keep W hp hP.b (hP.cs .r15 (by decide)) hkc hr hf.2
    obtain ho := r15_no h₅.mat.r15 h0
    obtain ho' : ¬ allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k) := by rw [← he]; exact ho
    exact KEndM.of_fail h₆.kc (by rw [← he]; exact h₆.mat.r15) ho'

omit hi he in
theorem lastIfM_tr (hK : KgRowsOk V K.L M) (Tt : KgHT K) {kc : Impl.Sha3.X86_64.Stream.Callee}
    (P : Proof.Sha3.X86_64.Permutation) (hP : P.callee = kc) :
    RelCT isa (R K.L (KH K V · i e hd)) (ifOk (.seq (rowAt K M i) (.seq (tail K kc hd) (keepMat K))))
      fun _ _ => True := by
  obtain ⟨_, tM⟩ := WM.mT
  exact ifOk_tr (fun _ _ h => r15_eq h)
    (RelCT.seq (rowL_tr W F hK) (RelCT.seq (tail_trLR W T Tt P hP) (trK W tM)))
    fun _ _ _ => trivial

end

end KeyGenH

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
      WP.seq (WP.mono (prfs_ok Wb hp v W.ns h₂ (MatB16.zero _ _ _ h15')) fun s₃ h₃ =>
        WP.seq (WP.mono (ses_ok Wb hp v.arith W.ns h₃) fun s₄ h₄ =>
          WP.seq (WP.mono (rowsThen_ok W hp v hK hb hpb (fun _ h₉ =>
              lastM_ok Wb WM W.r2 (by rw [k3]) (by rw [k3]) W.tl hp hK v.keccak v.hkeccak h₉) h₄) fun s₆ h₆ =>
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
  refine RelCT.seq (relInv (I' := fun σ s => KA K.L σ s ∧ MatB16 K.L.k K.oA (rhoK K.L σ) 0 s)
    (fun σ s hp hs => WP.mono (gRho_ok v.keccak v.hkeccak Wb hp hs.1 hs.2) fun _ h => ⟨h.1, MatB16.zero _ _ _ h.2⟩)
    (gRho_tr Wb v.keccak v.hkeccak)) ?_
  refine RelCT.seq (prfs_tr Wb v W.ns) ?_
  refine RelCT.seq (ses_tr Wb v W.ns) ?_
  refine RelCT.seq (rowsThen_tr W T v hK hb hpb (Q := KEndM K.L)
    (fun _ _ hp hs => lastM_ok Wb WM W.r2 (by rw [k3]) (by rw [k3]) W.tl hp hK v.keccak v.hkeccak hs)
    (lastIfM_tr Wb WM W.r2 W.tl hK T.toKgHT v.keccak v.hkeccak)) ?_
  exact RelCT.mono epi_trM (fun _ _ h => h) fun _ _ _ => trivial

open KeyGen KeyGenM KeyGenH KeyGenH16 KeyGen16 in
theorem kemKeyGenH1024M_correct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul)
    (W : KgH1024Wf K) (WK : Kg16Wf K) (WM : KgMWf K (tailWs K.L)) {m : String} {c : Prog isa} (S : S16Ok c)
    {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) (hctl : ctlOk (kemKeyGenH1024M K v.callee (m, c) b) = true)
    (σ : State) (hp : (keyGenKM K.L).pre σ) :
    ∃ t s', Exec isa (kemKeyGenH1024M K v.callee (m, c) b) σ t s' ∧ abiPreserved σ s' ∧ (keyGenKM K.L).post σ s' := by
  have Wb := W.toKgWfB
  have k4 := W.k4
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok Wb hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (gRho_ok v.keccak v.hkeccak Wb hp h₁ h15) fun s₂ ⟨h₂, h15'⟩ =>
      WP.seq (WP.mono (first8_ok W WK hp v.callee.s8 S ⟨h₂, MatB16.zero _ _ _ h15'⟩) fun s₃ h₃ =>
        WP.seq (WP.mono (prfs_ok Wb hp v W.ns h₃.1 h₃.2) fun s₄ h₄ =>
          WP.seq (WP.mono (ses_ok Wb hp v.arith W.ns h₄) fun s₅ h₅ =>
            WP.seq (WP.mono (rows4Then_ok W hp v hK hb (fun _ h₉ =>
                lastM_ok Wb WM W.r3 (by rw [k4]) (by rw [k4]) W.tl hp hK v.keccak v.hkeccak h₉) h₅) fun s₆ h₆ =>
              WP.mono (topEpi_ok h₆.top (h₆.hin Wb hp)) fun s₇ ⟨hr, hg, hm⟩ =>
                (⟨hg, post_ofM Wb h₆ hr hm⟩ : gprPreserved σ s₇ ∧ (keyGenKM K.L).post σ s₇)))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

open KeyGen KeyGenM KeyGenH KeyGenH16 KeyGen16 in
theorem kemKeyGenH1024M_ct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul)
    (W : KgH1024Wf K) (WK : Kg16Wf K) (WM : KgMWf K (tailWs K.L)) (T : KgH1024T K) {m : String} {c : Prog isa}
    (S : S16Ok c) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) :
    ConstantTime isa (keyGenKM K.L).pre (keyGenKM K.L).pub (kemKeyGenH1024M K v.callee (m, c) b) := by
  have Wb := W.toKgWfB
  have k4 := W.k4
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemKeyGenH1024M kemKeyGenH1024With
  refine RelCT.seq (relInv (I' := fun σ s => KC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok Wb hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := KB16 K 0)
    (fun σ s hp hs => WP.mono (gRho_ok v.keccak v.hkeccak Wb hp hs.1 hs.2) fun _ h => ⟨h.1, MatB16.zero _ _ _ h.2⟩)
    (gRho_tr Wb v.keccak v.hkeccak)) ?_
  refine RelCT.seq (first8_tr W WK v.callee.s8 S) ?_
  refine RelCT.seq (RelCT.mono (prfs_tr Wb v W.ns)
    (fun _ _ ⟨p₁, p₂, h₁, h₂, h, k₁, k₂⟩ => ⟨p₁, p₂, h₁, h₂, h, ⟨k₁.a, k₁.m⟩, k₂.a, k₂.m⟩) fun _ _ h => h) ?_
  refine RelCT.seq (ses_tr Wb v W.ns) ?_
  refine RelCT.seq (rows4Then_tr W T v hK hb (Q := KEndM K.L)
    (fun _ _ hp hs => lastM_ok Wb WM W.r3 (by rw [k4]) (by rw [k4]) W.tl hp hK v.keccak v.hkeccak hs)
    (lastIfM_tr Wb WM W.r3 W.tl hK T.toKgHT v.keccak v.hkeccak)) ?_
  exact RelCT.mono epi_trM (fun _ _ h => h) fun _ _ _ => trivial

end VG.Proof.MlKem.X86_64

end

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
theorem keyGen16M_narrow {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul)
    (W16 : KeyGen16.Kg16Wf (narrowK K n)) (WM : KeyGenM.KgMWf (narrowK K n) (KeyGen16.restWs (narrowK K n)))
    {m : String} {c : Prog isa} (hs : v.callee.s16 = some (m, c))
    (hctl : ctlOk (kemKeyGen16M K v.callee (m, c)) = true) (hsat : ∃ s, (keyGenKM K.L).pre s) :
    Verified target (kemKeyGen16M K v.callee (m, c)) (keyGenKM (narrowL K.L n)) :=
  Verified.of_correct (kemKeyGen16M_correct (K := narrowK K n) v (hK.narrow n) W16 WM hs hctl)
    (kemKeyGen16M_ct (K := narrowK K n) v (hK.narrow n) W16 WM hs)
    (.refl (hsat.elim fun _ hs => ⟨_, keyGenKM_pre hn hs⟩))

/-- Key generation with 16-bit polynomials keeping `Â` leaves `scratch` from
its `n`-th byte on as it was. -/
theorem keyGen16M_keep {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul)
    (W16 : KeyGen16.Kg16Wf (narrowK K n)) (WM : KeyGenM.KgMWf (narrowK K n) (KeyGen16.restWs (narrowK K n)))
    {m : String} {c : Prog isa} (hs : v.callee.s16 = some (m, c))
    (hctl : ctlOk (kemKeyGen16M K v.callee (m, c)) = true) (hsp : SpSafe (kemKeyGen16M K v.callee (m, c)))
    (hd : (kemKeyGen16M K v.callee (m, c)).x86_64Depth ≤ 32) {s : State} (hp : (keyGenKM K.L).pre s)
    {t : List Leak} {s' : State} (he : Exec isa (kemKeyGenSelM K v.callee) s t s') {i : Nat} (hi : n ≤ i)
    (hil : i < K.L.scr) : s'.mem (s.gpr .rcx + BitVec.ofNat 64 i) = s.mem (s.gpr .rcx + BitVec.ofNat 64 i) := by
  unfold kemKeyGenSelM at he
  rw [hs] at he
  obtain ⟨-, hwr, -, -, -, -, d5, d6, -, -, -, -, -, -, -, b4, -, -, -, o4⟩ := id hp
  refine verified_keepTail (keyGen16M_narrow hn v hK W16 WM hs hctl ⟨s, hp⟩) hsp hd (keyGenKM_pre hn hp)
    (by rw [hwr]; exact prefix3 hn) he o4 (fun r hr => ?_) b4 hi hil
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr d5
  · exact .inr d6
  · exact .inl rfl

/-- `keyGen16M_keep`, for key generation hashing the key in the matrix's fragments. -/
theorem keyGenH16M_keep {K : Kem16} {V : KgRep} {n : Nat} (hn : n ≤ K.L.scr) (v : Sample4Impl)
    (hK : KgRowsOk V (narrowL K.L n) v.callee.mul) (W : KeyGenH.KgH16Wf (narrowK K n))
    (WM : KeyGenM.KgMWf (narrowK K n) (KeyGenH.tailWs (narrowL K.L n))) (T : KeyGenH.KgH16T (narrowK K n))
    {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) {p : Prog isa} (hpb : v.callee.batchP16 = some p)
    (hctl : ctlOk (kemKeyGenH16M K v.callee b p) = true) (hsp : SpSafe (kemKeyGenH16M K v.callee b p))
    (hd : (kemKeyGenH16M K v.callee b p).x86_64Depth ≤ 32) {s : State} (hp : (keyGenKM K.L).pre s)
    {t : List Leak} {s' : State} (he : Exec isa (kemKeyGenH16M K v.callee b p) s t s') {i : Nat} (hi : n ≤ i)
    (hil : i < K.L.scr) : s'.mem (s.gpr .rcx + BitVec.ofNat 64 i) = s.mem (s.gpr .rcx + BitVec.ofNat 64 i) := by
  obtain ⟨-, hwr, -, -, -, -, d5, d6, -, -, -, -, -, -, -, b4, -, -, -, o4⟩ := id hp
  refine verified_keepTail (Verified.of_correct (kemKeyGenH16M_correct (K := narrowK K n) v hK W WM hb hpb hctl)
      (kemKeyGenH16M_ct (K := narrowK K n) v hK W WM T hb hpb) (.refl ⟨_, keyGenKM_pre hn hp⟩))
    hsp hd (keyGenKM_pre hn hp) (by rw [hwr]; exact prefix3 hn) he o4 (fun r hr => ?_) b4 hi hil
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr d5
  · exact .inr d6
  · exact .inl rfl

/-- ML-KEM-1024's key generation hashing the key in the matrix's fragments,
keeping `Â`, against the contract of `K` with the first `n` bytes of `scratch`. -/
theorem keyGenH1024M_narrow {K : Kem16} {V : KgRep} {n : Nat} (hn : n ≤ K.L.scr) (v : Sample4Impl)
    (hK : KgRowsOk V (narrowL K.L n) v.callee.mul) (W : KeyGenH.KgH1024Wf (narrowK K n))
    (WK : KeyGen16.Kg16Wf (narrowK K n))
    (WM : KeyGenM.KgMWf (narrowK K n) (KeyGenH.tailWs (narrowL K.L n))) (T : KeyGenH.KgH1024T (narrowK K n))
    {m : String} {c : Prog isa} (S : S16Ok c) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    (hctl : ctlOk (kemKeyGenH1024M K v.callee (m, c) b) = true) (hsat : ∃ s, (keyGenKM K.L).pre s) :
    Verified target (kemKeyGenH1024M K v.callee (m, c) b) (keyGenKM (narrowL K.L n)) :=
  Verified.of_correct (kemKeyGenH1024M_correct (K := narrowK K n) v hK W WK WM S hb hctl)
    (kemKeyGenH1024M_ct (K := narrowK K n) v hK W WK WM T S hb)
    (.refl (hsat.elim fun _ hs => ⟨_, keyGenKM_pre hn hs⟩))

/-- `keyGen16M_keep`, for ML-KEM-1024's key generation hashing the key in the matrix's fragments. -/
theorem keyGenH1024M_keep {K : Kem16} {V : KgRep} {n : Nat} (hn : n ≤ K.L.scr) (v : Sample4Impl)
    (hK : KgRowsOk V (narrowL K.L n) v.callee.mul) (W : KeyGenH.KgH1024Wf (narrowK K n))
    (WK : KeyGen16.Kg16Wf (narrowK K n))
    (WM : KeyGenM.KgMWf (narrowK K n) (KeyGenH.tailWs (narrowL K.L n))) (T : KeyGenH.KgH1024T (narrowK K n))
    {m : String} {c : Prog isa} (S : S16Ok c) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    (hctl : ctlOk (kemKeyGenH1024M K v.callee (m, c) b) = true) (hsp : SpSafe (kemKeyGenH1024M K v.callee (m, c) b))
    (hd : (kemKeyGenH1024M K v.callee (m, c) b).x86_64Depth ≤ 32) {s : State} (hp : (keyGenKM K.L).pre s)
    {t : List Leak} {s' : State} (he : Exec isa (kemKeyGenH1024M K v.callee (m, c) b) s t s') {i : Nat} (hi : n ≤ i)
    (hil : i < K.L.scr) : s'.mem (s.gpr .rcx + BitVec.ofNat 64 i) = s.mem (s.gpr .rcx + BitVec.ofNat 64 i) := by
  obtain ⟨-, hwr, -, -, -, -, d5, d6, -, -, -, -, -, -, -, b4, -, -, -, o4⟩ := id hp
  refine verified_keepTail (keyGenH1024M_narrow hn v hK W WK WM T S hb hctl ⟨s, hp⟩)
    hsp hd (keyGenKM_pre hn hp) (by rw [hwr]; exact prefix3 hn) he o4 (fun r hr => ?_) b4 hi hil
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
    k3 := by decide, ns := by kgh_wf, c0 := by decide +kernel, sd0 := by decide +kernel, sm0 := by decide +kernel,
    hz := by decide +kernel, cP := by decide +kernel, nt := by kgh_wf, r0 := by kgh_wf, f1 := by kgh_wf,
    r1 := by kgh_wf, f2 := by kgh_wf, r2 := by kgh_wf, tl := by kgh_wf }

theorem kgMWf768m : KeyGenM.KgMWf kem768m (KeyGenH.tailWs kem768m.L) := by kem_wf

theorem kgMWf768s : KeyGenM.KgMWf kem768m (KeyGen16.restWs kem768m) := by kem_wf

/-- The taint checks of the pieces, which do not depend on the bytes after the key. -/
theorem kgH16T768m : KeyGenH.KgH16T kem768m where
  zT := kgH16T768.zT
  sT := kgH16T768.sT
  c1 := kgH16T768.c1
  c2 := kgH16T768.c2
  pT := kgH16T768.pT

private theorem kgRows768m {M : KMul} : KgRowsOk Z.kgRep kem768m.L M := ⟨kgRows768.ntt, kgRows768.row⟩

/-- The bytes of `scratch` that key generation with 16-bit polynomials writes. -/
abbrev scrKg768 : Nat := 24576

theorem kemWf768mn : KemWf (narrowL kem768m.L scrKg768) := by kem_wf

theorem kgWf768mn : KeyGen.KgWfB (narrowL kem768m.L scrKg768) := by kem_wf kemWf768mn

theorem kg16Wf768mn : KeyGen16.Kg16Wf (narrowK kem768m scrKg768) := by kem_wf kemWf768mn

theorem kgH16Wf768mn : KeyGenH.KgH16Wf (narrowK kem768m scrKg768) :=
  { kgWf768mn with
    k3 := by decide, ns := by kgh_wf, c0 := by decide +kernel, sd0 := by decide +kernel, sm0 := by decide +kernel,
    hz := by decide +kernel, cP := by decide +kernel, nt := by kgh_wf, r0 := by kgh_wf, f1 := by kgh_wf,
    r1 := by kgh_wf, f2 := by kgh_wf, r2 := by kgh_wf, tl := by kgh_wf }

theorem kgMWf768mn : KeyGenM.KgMWf (narrowK kem768m scrKg768) (KeyGenH.tailWs (narrowL kem768m.L scrKg768)) := by kem_wf

theorem kgMWf768sn : KeyGenM.KgMWf (narrowK kem768m scrKg768) (KeyGen16.restWs (narrowK kem768m scrKg768)) := by kem_wf

theorem kgH16T768mn : KeyGenH.KgH16T (narrowK kem768m scrKg768) where
  zT := kgH16T768.zT
  sT := kgH16T768.sT
  c1 := kgH16T768.c1
  c2 := kgH16T768.c2
  pT := kgH16T768.pT

private theorem kgRows768mn {M : KMul} : KgRowsOk Z.kgRep (narrowL kem768m.L scrKg768) M := ⟨kgRows768.ntt, kgRows768.row⟩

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

/-- Key generation keeping `Â` leaves `scratch` from its `scrKg768`-th byte on
as it was. -/
theorem keyGenM_keep (v : Sample4Impl) (hk : keyGenKeeps v.callee = true) {s : State}
    (hp : (keyGenKM kem768m.L).pre s) {t : List Leak} {s' : State}
    (he : Exec isa (Impl.MlKem.X86_64.keyGenM v.callee) s t s') {i : Nat} (hi : scrKg768 ≤ i) (hil : i < 32768) :
    s'.mem (s.gpr .rcx + BitVec.ofNat 64 i) = s.mem (s.gpr .rcx + BitVec.ofNat 64 i) := by
  have hsp := keyGenM_spSafe v
  have hxd := keyGenM_xd v
  unfold Impl.MlKem.X86_64.keyGenM at he hsp hxd
  unfold keyGenKeeps at hk
  revert he hsp hxd hk
  match hb : v.callee.batchHM16, hpb : v.callee.batchP16 with
  | some b, some p =>
    intro _ he hsp hxd
    dsimp only at he hsp hxd
    have B := v.batchHM16 b hb
    have P := v.batchP16 p hpb
    have hctl : ctlOk (kemKeyGenH16M kem768w v.callee b p) = true := by kgh_ctl v b p B P kgRows768
    rw [← kemKeyGenH16M_m] at he hsp hxd hctl
    exact keyGenH16M_keep (K := kem768m) (by decide) v kgRows768mn kgH16Wf768mn kgMWf768mn kgH16T768mn hb hpb hctl
      (SpSafe.of_all hsp) hxd hp he hi hil
  | none, _ | some _, none =>
    intro hk he hsp hxd
    dsimp only at he hsp hxd hk
    obtain ⟨⟨m, c⟩, hs⟩ := Option.isSome_iff_exists.mp hk
    have S := v.s16 m c hs
    have e : kemKeyGenSelM kem768w v.callee = kemKeyGen16M kem768m v.callee (m, c) := by
      unfold kemKeyGenSelM; rw [hs, kemKeyGen16M_m]
    rw [e] at hsp hxd
    exact keyGen16M_keep (K := kem768m) (by decide) v kpke768m kg16Wf768mn kgMWf768sn hs
      (by rw [kemKeyGen16M_m]; s16_ctl v c S kpke768) (SpSafe.of_all hsp) hxd hp he hi hil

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
      exact Verified.of_correct (kemKeyGen16M_correct v kpke768m kg16Wf768m kgMWf768s hs
          (by rw [kemKeyGen16M_m]; s16_ctl v c S kpke768))
        (kemKeyGen16M_ct v kpke768m kg16Wf768m kgMWf768s hs) (keyGenImpM hsat)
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

theorem kemKeyGenH1024M_m (c : Callee4) (p : String × Prog isa) (b : Nat → Prog isa) :
    kemKeyGenH1024M kem1024m c p b = kemKeyGenH1024M kem1024w c p b := rfl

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

theorem kgNtt1024_correct (M : KMul) (s : State) (hp : (kgNttK Z.kgRep 4).pre s) :
    ∃ t s', Exec isa (M.kgNtt kem1024w.L) s t s' ∧ abiPreserved s s' ∧ (kgNttK Z.kgRep 4).post s s' := by
  have h : WP isa (M.kgNtt kem1024w.L) s fun s' => gprPreserved s s' ∧ (kgNttK Z.kgRep 4).post s s' := by
    cases M with
    | avx2 => exact Y.wp_kgNtt (by decide) (by decide) hp
    | avx512 => exact Z.wp_kgNtt (by decide) (by decide) hp
  obtain ⟨t, s', he, hg, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_ctl (by cases M <;> lit_decide) he hg, hq⟩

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

theorem kgRow1024_correct (M : KMul) (s : State) (hp : (kgRowK Z.kgRep 4).pre s) :
    ∃ t s', Exec isa (M.kgRow kem1024w.L) s t s' ∧ abiPreserved s s' ∧ (kgRowK Z.kgRep 4).post s s' := by
  have h : WP isa (M.kgRow kem1024w.L) s fun s' => gprPreserved s s' ∧ (kgRowK Z.kgRep 4).post s s' := by
    cases M with
    | avx2 => exact Y.wp_kgRow (by decide) (by decide) hp
    | avx512 => exact Z.wp_kgRow (by decide) (by decide) hp
  obtain ⟨t, s', he, hg, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_ctl (by cases M <;> lit_decide) he hg, hq⟩

/-- The halves of K-PKE key generation of ML-KEM-1024, safe to call. -/
theorem kgRows1024 {M : KMul} : KgRowsOk Z.kgRep kem1024w.L M where
  ntt := calleeOk_of (kgNtt1024_correct M) (kgNtt1024_ct M) (by cases M <;> lit_decide)
  row := calleeOk_of (kgRow1024_correct M) (kgRow1024_ct M) (by cases M <;> lit_decide)

theorem kgRows1024mn {M : KMul} : KgRowsOk Z.kgRep (narrowL kem1024m.L scr16) M := ⟨kgRows1024.ntt, kgRows1024.row⟩

theorem kgH1024Wf1024m : KeyGenH.KgH1024Wf (narrowK kem1024m scr16) :=
  { kg16Wf1024m.toKgWfB with
    k4 := by decide, ns := by kgh_wf, hz := by decide +kernel, nt := by kgh_wf, r0 := by kgh_wf, r1 := by kgh_wf,
    f2 := by kgh_wf, f3 := by kgh_wf, r2 := by kgh_wf, f4 := by kgh_wf, r3 := by kgh_wf, tl := by kgh_wf }

theorem kgMWf1024h : KeyGenM.KgMWf (narrowK kem1024m scr16) (KeyGenH.tailWs (narrowL kem1024m.L scr16)) := by kem_wf

/-- The taint checks of the pieces of key generation hashing `ek` in the matrix's fragments. -/
theorem kgH1024T1024m : KeyGenH.KgH1024T (narrowK kem1024m scr16) where
  zT := ⟨_, by taint_decide⟩
  sT := ⟨_, by taint_decide⟩
  c2 := ⟨_, by taint_decide⟩
  c3 := ⟨_, by taint_decide⟩
  c4 := ⟨_, by taint_decide⟩

theorem first8_ctl (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    ctlOk (KeyGenH16.first8 kem1024w v.callee.s8 (m, c) v.callee.cmp) = true := by
  generalize v.callee.s8 = s8
  cases s8
  · s16_ctl v c S kpke1024
  · exact (by decide +kernel : ∀ cm, ctlOk (oct16 4 0 kem1024w.oA kem1024w.oW cm) = true) _

theorem first8_sp (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) :
    (KeyGenH16.first8 kem1024w v.callee.s8 (m, c) v.callee.cmp).all (fun i => !isa.writesSp i) = true := by
  generalize v.callee.s8 = s8
  cases s8
  · s16_sp v c S kpke1024
  · generalize v.callee.cmp = cm
    exact (Code.all_of_spTest (by cases cm <;> decide +kernel) :
      (oct16 4 0 kem1024w.oA kem1024w.oW cm).all (fun i => !isa.writesSp i) = true)

theorem keyGenH1024M_ctl (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) {b : Nat → Prog isa}
    (B : ∀ m ≤ 3, BatchHMOk16 m (b m)) : ctlOk (kemKeyGenH1024M kem1024w v.callee (m, c) b) = true := by
  kgh_ctl v b c B S kgRows1024
  all_goals exact first8_ctl v m S

theorem keyGenH1024M_sp (v : Sample4Impl) (m : String) {c : Prog isa} (S : S16Ok c) {b : Nat → Prog isa}
    (B : ∀ m ≤ 3, BatchHMOk16 m (b m)) :
    (kemKeyGenH1024M kem1024w v.callee (m, c) b).all (fun i => !isa.writesSp i) = true := by
  kgh_sp v b c B S kgRows1024
  all_goals exact first8_sp v m S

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
  match hs : v.callee.s16, hb : v.callee.batchHM16 with
  | some (m, c), some b => exact keyGenH1024M_sp v m (v.s16 m c hs) (v.batchHM16 b hb)
  | some (m, c), none => exact keyGen16M_1024_sp v m (v.s16 m c hs)
  | none, _ => s4_sp v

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
  match hs : v.callee.s16, hb : v.callee.batchHM16 with
  | some (m, c), some b =>
    intro _ _
    dsimp only
    rw [Option.isSome_some, kgFsel_true, ← kemKeyGenH1024M_m]
    have S := v.s16 m c hs
    have hk := keyGenImpM1024 hsat
    exact Verified.of_implies (keyGenKM_widen (n := scr16) (by decide)
      (keyGenH1024M_narrow (by decide) v kgRows1024mn kgH1024Wf1024m kg16Wf1024m kgMWf1024h kgH1024T1024m S hb
        (by rw [kemKeyGenH1024M_m]; exact keyGenH1024M_ctl v m S (v.batchHM16 b hb)) hk.sat_left)
      hk.sat_left) hk
  | some (m, c), none =>
    intro _ _
    dsimp only
    rw [Option.isSome_some, kgFsel_true, ← kemKeyGen16M_m1024]
    have S := v.s16 m c hs
    have hk := keyGenImpM1024 hsat
    exact Verified.of_implies (keyGenKM_widen (n := scr16) (by decide)
      (keyGen16M_narrow (by decide) v kpke1024m kg16Wf1024m kgMWf1024m hs
        (by rw [kemKeyGen16M_m1024]; exact keyGen16M_1024_ctl v m S) hk.sat_left)
      hk.sat_left) hk
  | none, _ =>
    intro hsp hxd
    dsimp only at hsp hxd ⊢
    rw [Option.isSome_none, kgFsel_false]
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
the code writes only the first bytes of `scratch` (`scr768`, `scr16`,
25632), the wipe covers only those, as `encaps`'s does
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

theorem wipedKg768_le (c : Impl.MlKem.X86_64.Callee4) : Impl.MlKem.X86_64.wipedKg768 c ≤ 32768 := by
  unfold Impl.MlKem.X86_64.wipedKg768; split <;> decide

/-- `vg_mlkem768_keygen_matrix`'s body, with the bytes of `scratch` from
`wipedKg768` on unchanged. -/
theorem keyGenM_tail (v : Sample4Impl) (hsat : ∃ s, (KeyGenMat.bodyKG fun _ B => B).pre s) :
    Verified X86_64.target (Impl.MlKem.X86_64.keyGenM v.callee) (Spec.MlKem.keyGenMatrixSig.contract abi
      (pre := fun _seed _ek dk _scratch m => MatrixFlagZero mlKem768 (bytesAt m (dk + 2400) 4616))
      (post := tail4 (Impl.MlKem.X86_64.wipedKg768 v.callee) 32768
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
    (keyGenM_tail v ⟨keyGenMatrixSat 1184 7016 32768, by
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
    ⟨keyGenMatrixSat 1184 7016 32768, by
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
  scrubKs_spSafe (keyGenMW_spSafe v z)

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
          (ps₂ := [("ct", .array false .u8 1088), ("key", .array true .u8 32), ("scratch", .array true .u64 4096)])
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
      (post := tail4 (Impl.MlKem.X86_64.wipedEnc768 v.callee) 32768 (Scrubbed.decapsPost abi.ptrBits))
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
    (decapsM_tail v ⟨decapsMatrixSat 7016 1088 32768, by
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
    ⟨decapsMatrixSat 7016 1088 32768, by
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
  scrubKs_spSafe (decapsMW_spSafe v z)

/-- `keyGenMatrix_scrubbed`, with the bytes of `scratch` it zeroes and those
after the key. -/
theorem keyGenMatrix_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGenM (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrixWriteContract X86_64.abi 56 (Impl.MlKem.X86_64.wipedKg768 v.callee)
        (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee))) 32 := by
  rcases wipedKg768_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrixWriteApi (Impl.MlKem.X86_64.wipedKg768 v.callee)
        (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee)))
      { code := Impl.MlKem.X86_64.keyGenMW v.callee v.suffix z.name z.code
        verified := keyGenMatrixWW v z
        spSafe := keyGenMW_spSafe v z } _ (keyGenMatrixWriteOut _ _ _)
      (by unfold Impl.MlKem.X86_64.keyGenMW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGenM) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcxk)
  · exact verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrixWriteApi (Impl.MlKem.X86_64.wipedKg768 v.callee)
        (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee)))
      { code := Impl.MlKem.X86_64.keyGenMW v.callee v.suffix z.name z.code
        verified := keyGenMatrixWW v z
        spSafe := keyGenMW_spSafe v z } _ (keyGenMatrixWriteOut _ _ _)
      (by unfold Impl.MlKem.X86_64.keyGenMW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGenM) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx)

/-- `Spec.MlKem.keyGenMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem keyGenMatrix_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGenM (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.keyGenMatrixApi.contract X86_64.abi 56) 32 :=
  Scrubbed.keyGenMatrixWrite_spec (keyGenMatrix_wiped v z) id

/-- What it leaves in `scratch` and after the key is public. -/
theorem keyGenMatrix_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.keyGenMatrixOut.Of X86_64.abi (Impl.MlKem.X86_64.Fn.keyGenM (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.keyGenMatrixApi.contract X86_64.abi 56) :=
  Scrubbed.keyGenMatrixWrite_public (keyGenMatrix_wiped v z)

/-- `decapsMatrix_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decapsM (level v z) v.callee v.suffix z.name z.code)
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

/-- `Spec.MlKem.decapsMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem decapsMatrix_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decapsM (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.decapsMatrixApi.contract X86_64.abi 56) 32 :=
  Scrubbed.decapsMatrix_spec (decapsMatrix_wiped v z) id

/-- What it leaves in `scratch` is public. -/
theorem decapsMatrix_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.decapsMatrixOut.Of X86_64.abi (Impl.MlKem.X86_64.Fn.decapsM (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.decapsMatrixApi.contract X86_64.abi 56) :=
  Scrubbed.decapsMatrix_public (decapsMatrix_wiped v z)

/-! ## ML-KEM-1024 -/

open VG.Proof.MlKem1024.X86_64 (scr16 written writtenDec decaps1024_written decaps1024_verified)

theorem kemKeyGenSelM_m1024 (c : Impl.MlKem.X86_64.Callee4) :
    Impl.MlKem.X86_64.kemKeyGenSelM DecapsMat.kem1024m c =
      Impl.MlKem.X86_64.kemKeyGenSelM VG.Impl.MlKem1024.X86_64.kem1024w c := rfl

/-- Key generation keeping `Â` writes `scratch` within `written`. -/
theorem keyGen1024M_written (v : Sample4Impl) (s : State) (t : List Leak) (s' : State)
    (hs : (KeyGenMat.bodyKG1024 (KeyGenMat.kgFsel 4 v.callee.s16.isSome)).pre s)
    (he : Exec isa (Impl.MlKem.X86_64.keyGen1024M v.callee) s t s') :
    Sig.writtenWithin (X86_64.abi.withConsts []) Spec.MlKem1024.keyGenMatrixSig (written v) s s' := by
  have hk := (KeyGenMat.keyGenImpM1024 ⟨s, hs⟩).pre s hs
  have hxd := KeyGenMat.keyGen1024M_xd v
  unfold Impl.MlKem.X86_64.keyGen1024M at he hxd
  rw [← kemKeyGenSelM_m1024] at he
  unfold written
  revert he hxd
  match hm : v.callee.s16, hb : v.callee.batchHM16 with
  | none, _ => intro _ _; simp [Sig.writtenWithin]
  | some (m, c), some b =>
    intro he hxd
    dsimp only at he hxd
    rw [← KeyGenMat.kemKeyGenH1024M_m] at he hxd
    have S := v.s16 m c hm
    have B := v.batchHM16 b hb
    simp [Sig.writtenWithin, X86_64.abi, VG.X86_64.argRegs, Abi.withConsts, Spec.MlKem1024.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, Sig.words, Param.words, ArgWord.bits, Sig.arrays]
    intro i h1 h2
    exact KeyGenMat.keyGenH1024M_keep (K := DecapsMat.kem1024m) (n := scr16) (by decide) v KeyGenMat.kgRows1024mn
      KeyGenMat.kgH1024Wf1024m KeyGenMat.kg16Wf1024m KeyGenMat.kgMWf1024h KeyGenMat.kgH1024T1024m S hb
      (by rw [KeyGenMat.kemKeyGenH1024M_m]; exact KeyGenMat.keyGenH1024M_ctl v m S B)
      (SpSafe.of_all (by rw [KeyGenMat.kemKeyGenH1024M_m]; exact KeyGenMat.keyGenH1024M_sp v m S B))
      hxd hk he h1 (by simp only [Elem.size] at h2; exact h2)
  | some (m, c), none =>
    intro he hxd
    dsimp only at he hxd
    have S := v.s16 m c hm
    unfold Impl.MlKem.X86_64.kemKeyGenSelM at hxd
    rw [hm] at hxd
    simp [Sig.writtenWithin, X86_64.abi, VG.X86_64.argRegs, Abi.withConsts, Spec.MlKem1024.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, Sig.words, Param.words, ArgWord.bits, Sig.arrays]
    intro i h1 h2
    exact KeyGenMat.keyGen16M_keep (K := DecapsMat.kem1024m) (n := scr16) (by decide) v DecapsMat.kpke1024m
      KeyGenMat.kg16Wf1024m KeyGenMat.kgMWf1024m hm
      (by rw [KeyGenMat.kemKeyGen16M_m1024]; exact KeyGenMat.keyGen16M_1024_ctl v m S)
      (SpSafe.of_all (by rw [KeyGenMat.kemKeyGen16M_m1024]; exact KeyGenMat.keyGen16M_1024_sp v m S))
      (by rw [KeyGenMat.kemKeyGen16M_m1024]; exact hxd) hk he h1 (by simp only [Elem.size] at h2; exact h2)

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
          (ps₂ := [("ct", .array false .u8 1568), ("key", .array true .u8 32), ("scratch", .array true .u64 6144)])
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
`wiped1024` on unchanged. -/
theorem keyGen1024M_tail (v : Sample4Impl) (hsat : ∃ s, (KeyGenMat.bodyKG1024 fun _ B => B).pre s) :
    Verified X86_64.target (Impl.MlKem.X86_64.keyGen1024M v.callee) (Spec.MlKem1024.keyGenMatrixSig.contract abi
      (pre := fun _seed _ek dk _scratch m => MatrixFlagZero mlKem1024 (bytesAt m (dk + 3168) 8200))
      (post := tail4 (Impl.MlKem.X86_64.wiped1024 v.callee) 49152
        (Scrubbed.keyGenMatrix1024WritePost (KeyGenMat.kgFsel 4 v.callee.s16.isSome) abi.ptrBits))
      (writeArgs := true) (stack := 32)
      (leak := some fun seed _ek dk _scratch m =>
        leakRho (keyGenRho mlKem1024 (bytesAt m seed 32)) ++ leakRho (bytesAt m (dk + 3168) 8200))) :=
  Verified.tail_of_written (KeyGenMat.keyGen1024M_verified v hsat) (by decide) (keyGen1024M_written v)
    (tail4_of _ (fun _ _ _ _ => by
        simp [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.arrays, Elem.size])
      (by
        by_cases hc : v.callee.s16.isSome <;>
          simp [Impl.MlKem.X86_64.wiped1024, written, hc]))

/-- `vg_mlkem1024_decaps_matrix`'s body, with the bytes of `scratch` from
`wipedDec1024` on unchanged. -/
theorem decaps1024M_tail (v : Sample4Impl) (hsat : ∃ s, (DecapsMat.bodyK1024 (MatrixGiven mlKem1024)).pre s) :
    Verified X86_64.target (Impl.MlKem.X86_64.decaps1024M v.callee) (Spec.MlKem1024.decapsMatrixSig.contract abi
      (pre := fun dk _ct _key _scratch m =>
        MatrixGiven mlKem1024 (dkRho mlKem1024 (bytesAt m dk 3168)) (bytesAt m (dk + 3168) 8200))
      (post := tail4 (Impl.MlKem.X86_64.wipedDec1024 v.callee) 49152 (Scrubbed.decaps1024Post abi.ptrBits))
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
      (Scrubbed.keyGenMatrix1024WriteContract X86_64.abi 56 (Impl.MlKem.X86_64.wiped1024 v.callee)
        (KeyGenMat.kgFsel 4 v.callee.s16.isSome)) :=
  Verified.callWipeTail' (ps₁ := Spec.MlKem1024.keyGenMatrixSig.params.dropLast) (ps₂ := []) (i := 3)
    (keyGen1024M_tail v ⟨keyGenMatrixSat 1568 11368 49152, by
      sig_pre [Scrubbed.keyGenMatrix1024WriteBodyContract, Spec.MlKem1024.keyGenMatrixSig,
        Spec.MlKem.keyGenMatrixSigOf, Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen,
        Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩)
    z.verified (by decide) (by decide) rfl rfl (by unfold Impl.MlKem.X86_64.wiped1024; split <;> decide)
    (by unfold Impl.MlKem.X86_64.wiped1024; split <;> decide) (by decide) (KeyGenMat.keyGen1024M_spSafe v)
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
      (wiped1024_le _) (by decide)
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
    ⟨keyGenMatrixSat 1568 11368 49152, by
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
  scrubKs_spSafe (keyGen1024MW_spSafe v z)

/-- `vg_mlkem1024_decaps_matrix` before the cleanup of its registers and
stack: its body (`decaps1024M_tail`), then a wipe of the part of `scratch`
it writes. -/
theorem decapsMatrix1024W (v : Sample4Impl) (z : ZeroizeImpl) :
    Verified X86_64.target (Impl.MlKem.X86_64.decaps1024MW v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrix1024Contract X86_64.abi 56 (Impl.MlKem.X86_64.wipedDec1024 v.callee)) :=
  Verified.callWipeTail' (ps₁ := Spec.MlKem1024.decapsMatrixSig.params.dropLast) (ps₂ := []) (i := 3)
    (decaps1024M_tail v ⟨decapsMatrixSat 11368 1568 49152, by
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
    ⟨decapsMatrixSat 11368 1568 49152, by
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
  scrubKs_spSafe (decaps1024MW_spSafe v z)

/-- `keyGenMatrix1024_scrubbed`, with the bytes of `scratch` it zeroes and those after the key. -/
theorem keyGenMatrix1024_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen1024M (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrix1024WriteContract X86_64.abi 56 (Impl.MlKem.X86_64.wiped1024 v.callee)
        (KeyGenMat.kgFsel 4 v.callee.s16.isSome)) 32 := by
  rcases wiped1024_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrix1024WriteApi (Impl.MlKem.X86_64.wiped1024 v.callee)
        (KeyGenMat.kgFsel 4 v.callee.s16.isSome))
      { code := Impl.MlKem.X86_64.keyGen1024MW v.callee v.suffix z.name z.code
        verified := keyGenMatrix1024W v z
        spSafe := keyGen1024MW_spSafe v z } _ (keyGenMatrix1024WriteOut _ _ _)
      (by unfold Impl.MlKem.X86_64.keyGen1024MW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGen1024M) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx16)
  · exact verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrix1024WriteApi (Impl.MlKem.X86_64.wiped1024 v.callee)
        (KeyGenMat.kgFsel 4 v.callee.s16.isSome))
      { code := Impl.MlKem.X86_64.keyGen1024MW v.callee v.suffix z.name z.code
        verified := keyGenMatrix1024W v z
        spSafe := keyGen1024MW_spSafe v z } _ (keyGenMatrix1024WriteOut _ _ _)
      (by unfold Impl.MlKem.X86_64.keyGen1024MW; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGen1024M) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx32)

/-- `Spec.MlKem1024.keyGenMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem keyGenMatrix1024_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen1024M (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.keyGenMatrixApi.contract X86_64.abi 56) 32 :=
  Scrubbed.keyGenMatrix1024Write_spec (keyGenMatrix1024_wiped v z) id

/-- What it leaves in `scratch` and after the key is public. -/
theorem keyGenMatrix1024_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.keyGenMatrixOut.Of X86_64.abi
      (Impl.MlKem.X86_64.Fn.keyGen1024M (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.keyGenMatrixApi.contract X86_64.abi 56) :=
  Scrubbed.keyGenMatrix1024Write_public (keyGenMatrix1024_wiped v z)

/-- `decapsMatrix1024_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix1024_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps1024M (level v z) v.callee v.suffix z.name z.code)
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

/-- `Spec.MlKem1024.decapsMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem decapsMatrix1024_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps1024M (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.decapsMatrixApi.contract X86_64.abi 56) 32 :=
  Scrubbed.decapsMatrix1024_spec (decapsMatrix1024_wiped v z) id

/-- What it leaves in `scratch` is public. -/
theorem decapsMatrix1024_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.decapsMatrixOut.Of X86_64.abi
      (Impl.MlKem.X86_64.Fn.decaps1024M (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.decapsMatrixApi.contract X86_64.abi 56) :=
  Scrubbed.decapsMatrix1024_public (decapsMatrix1024_wiped v z)

end VG.Proof.MlKem.X86_64.MatrixScrub
