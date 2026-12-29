module

public import VerifiedGarbage.Proof.MlDsa.X86.Sign.Pre
public import VerifiedGarbage.Proof.MlDsa.X86.Sign.Params
public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Call
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Impl.MlDsa.X86.Sign.Entry
public import VerifiedGarbage.Proof.MlDsa.KeyForm
public import VerifiedGarbage.Proof.MlDsa.Prepare
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Local
import VerifiedGarbage.Proof.MlDsa.X86.Sign.Prims
import VerifiedGarbage.Proof.MlDsa.Sign.Leak
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Verified
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.NoSp
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
import VerifiedGarbage.Proof.MlKem.X86.TopLocal
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.MlDsa.X86.Sign.Pre
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Call
meta import VerifiedGarbage.Impl.MlDsa.X86.Sign.Entry
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
meta import VerifiedGarbage.Proof.MlKem.X86.TopLocal
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# ML-DSA signing on x86 (32-bit): the entries

`vg_mldsa*_sign` and `vg_mldsa*_sign_prepared_matrix` (`Impl/MlDsa/X86/Sign/Entry.lean`)
call the core (`coreContract`) with a matrix key (`core_piece`): the second's own, and the one that
the first prepares in `scratch` (`prep_piece`), which holds the first's key, with a flag that
depends on `ρ` alone (`Made`). They are proven as the other top-level functions on x86
(`Proof/MlKem/X86/Top.lean`), in a layout of their own (`YE`: the key, of
`kl` bytes, `mu`, `rnd`, `sig`, `scratch` and 136 bytes of stack), with runs
related by the pointers, whether the key has rows (`lkE`), and what signing may leak (`EPub`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.SignEntry

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Sign
open VG.Impl.MlDsa.X86.KeyGen (setArgs callPR)
open VG.Impl.MlDsa (KeyForm signWords)
open VG.Proof.MlDsa.X86.Sign (coreContract Ok3 PS)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The size of `scratch`, in bytes. -/
abbrev scrBytes (p : Params) (kf : KeyForm) : Nat := signWords p kf * 8

/-- The entries' layout, for a key of `kl` bytes. -/
def YE (p : Params) (kl : Nat) (kf : KeyForm) : Lay :=
  ⟨[(kl, false), (64, false), (32, false), (p.sigLen, true), (scrBytes p kf, true)], 4, 136⟩

section
variable (p : Params) (s₀ : State)
/-- The encoded private key (the first `skLen` bytes of the key), `μ` and `rnd`, on entry. -/
abbrev eSk : List Byte := bytesAt s₀.mem (Buf.addr s₀ ⟨0, 0, p.skLen⟩) p.skLen
abbrev eMu : List Byte := bytesAt s₀.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64
abbrev eRnd : List Byte := bytesAt s₀.mem (Buf.addr s₀ ⟨2, 0, 32⟩) 32
end

/-- Whether the key, of the form `kf`, has rows. -/
def rowsB (p : Params) (kf : KeyForm) (s₀ : State) : Bool :=
  Proof.MlDsa.keyFlag p.skLen kf s₀.mem ((arg s₀ 0).setWidth 64) != 0

/-- Whether the key has rows, as leakage. -/
def lkE (p : Params) (kf : KeyForm) (s₀ : State) : List Byte := [if rowsB p kf s₀ then 1 else 0]

theorem rowsB_eq {p : Params} {kf : KeyForm} {s₀ s₀' : State} (h : lkE p kf s₀ = lkE p kf s₀') :
    rowsB p kf s₀ = rowsB p kf s₀' := by
  have e := (List.cons.inj h).1
  revert e
  cases rowsB p kf s₀ <;> cases rowsB p kf s₀' <;> simp

/-- Two runs with the same pointers, the same flag of the key and the same leakage. -/
def EPub (p : Params) (kf : KeyForm) (kl : Nat) (s₀ s₀' : State) : Prop :=
  TPub (YE p kl kf) (lkE p kf) s₀ s₀' ∧ signLeak p (eSk p s₀) (eMu s₀) (eRnd s₀) = signLeak p (eSk p s₀') (eMu s₀') (eRnd s₀')

/-- The pieces of the entries. -/
abbrev EP (p : Params) (kf : KeyForm) (kl : Nat) (A B : State → State → Prop) (c : Prog isa) : Prop :=
  Piece (TPre (YE p kl kf)) (EPub p kf kl) A B c

theorem liftE {p : Params} {kf : KeyForm} {kl : Nat} {A B : State → State → Prop} {c : Prog isa}
    (h : Piece (TPre (YE p kl kf)) (TPub (YE p kl kf) (lkE p kf)) A B c) : EP p kf kl A B c :=
  h.pre_mono (fun _ h => h) fun _ _ _ _ h => h.1

/-! ## The call of the core -/

section
variable {p : Params} {kf : KeyForm} {kl : Nat} {A : State → State → Prop}

/-- What the core leaves: its result and the signature, for the key, `μ` and `rnd` on entry. -/
def CoreDone (p : Params) (s₀ s : State) : Prop :=
  Outcome (fun b => signMu p b (eSk p s₀) (eMu s₀) (eRnd s₀)) (s.gpr .eax)
    (bytesAt s.mem (Buf.addr s₀ ⟨3, 0, p.sigLen⟩) p.sigLen)

theorem ye_ok (hkl : p.skLen ≤ kl) (hsk : 0 < p.skLen) (hsig : 0 < p.sigLen) (hscr : 0 < scrBytes p kf) :
    (YE p kl kf).ok ⟨0, 0, p.skLen⟩ = true ∧ (YE p kl kf).ok ⟨1, 0, 64⟩ = true ∧ (YE p kl kf).ok ⟨2, 0, 32⟩ = true ∧
      (YE p kl kf).okW ⟨3, 0, p.sigLen⟩ = true ∧ (YE p kl kf).okW ⟨4, 0, scrBytes p kf⟩ = true := by
  simp only [Lay.okW_iff, Lay.ok_iff, YE, Lay.n, Lay.alen, Lay.awr]
  simp only [List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]
  exact ⟨⟨by omega_using [], hsk, hkl⟩, ⟨by omega_using [], by omega_using [], by omega_using []⟩, ⟨by omega_using [], by omega_using [], by omega_using []⟩,
    ⟨⟨by omega_using [], hsig, by omega_using []⟩, trivial⟩, ⟨by omega_using [], hscr, by omega_using []⟩, trivial⟩

/-- `coreArgs`, for the matrix key `K`. -/
abbrev CA (p : Params) (K : Buf) : List VG.Impl.MlDsa.X86.KeyGen.Arg :=
  [.buf K, .buf bMu, .buf bRnd, .buf (bSig 0 p.sigLen), .buf (sc 0 (8 * kWords p))]

/-- Two runs agree on `ρ`. -/
theorem rho_eq (ps : PS p) {s₀ s₀' : State} (hq : EPub p kf kl s₀ s₀') : (eSk p s₀).take 32 = (eSk p s₀').take 32 :=
  have hl : ∀ s : State, 32 ≤ (eSk p s).length := fun s => by
    rw [VG.Proof.MlKem.bytesAt_length]; have := ps.hskLen; omega_using [this]
  VG.Proof.MlDsa.Sign.rho_of_leak (hl s₀) (hl s₀')
    (VG.Proof.MlDsa.Sign.signLeakT_congr p (by simp only [VG.Proof.MlKem.bytesAt_length]) hq.2)

/-- The matrix key `K` holds the private key on entry, with the flag `fl`. -/
structure Made (p : Params) (kf : KeyForm) (kl : Nat) (K : Buf) (fl : State → BitVec 64) (s₀ s : State) : Prop where
  ctx : Ctx (YE p kl kf) s₀ s
  key : MatrixSecretKey p s.mem (Buf.addr s₀ K)
  enc : bytesAt s.mem (Buf.addr s₀ K) p.skLen = eSk p s₀
  flag : matrixKeyFlag p.skLen s.mem (Buf.addr s₀ K) = fl s₀

/-- `Made` depends on the key's bytes alone. -/
theorem Made.bytes {K : Buf} {fl : State → BitVec 64} {s₀ s : State} {m : Mem} (h : Made p kf kl K fl s₀ s)
    (hK : K.len = matrixKeyBytes p p.skLen)
    (hm : ∀ i < K.len, m (Buf.addr s₀ K + BitVec.ofNat 64 i) = s.mem (Buf.addr s₀ K + BitVec.ofNat 64 i)) :
    MatrixSecretKey p m (Buf.addr s₀ K) ∧ bytesAt m (Buf.addr s₀ K) p.skLen = eSk p s₀ ∧
      matrixKeyFlag p.skLen m (Buf.addr s₀ K) = fl s₀ := by
  rw [hK] at hm
  have hb : bytesAt m (Buf.addr s₀ K) (matrixKeyBytes p p.skLen) = bytesAt s.mem (Buf.addr s₀ K) (matrixKeyBytes p p.skLen) :=
    Proof.MlKem.bytesAt_congr hm
  exact ⟨VG.Proof.MlDsa.SecretHolds.congr (k := .matrix) hb h.key,
    (VG.Proof.MlDsa.encoding_congr (k := .matrix) hb).trans h.enc, (VG.Proof.MlDsa.MatrixKey.flag_congr hm).trans h.flag⟩

theorem leak_eq {len : Nat} {m₁ m₂ : Mem} {a₁ a₂ : Addr} {l₁ l₂ : List Nat}
    (hf : matrixKeyFlag len m₁ a₁ = matrixKeyFlag len m₂ a₂) (hl : l₁ = l₂) :
    matrixKeyLeak len m₁ a₁ ++ l₁ = matrixKeyLeak len m₂ a₂ ++ l₂ := by
  unfold matrixKeyLeak; rw [hf, hl]

/-- The call of the core with the matrix key `K`. -/
theorem core_piece {n : String} {f : Prog isa} (hv : Verified X86.target f (coreContract p))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (hkl : p.skLen ≤ kl) (ps : PS p) (hkw : 8 * kWords p ≤ scrBytes p kf)
    {K : Buf} (hK : K.len = matrixKeyBytes p p.skLen) (oK : (YE p kl kf).ok K = true)
    (sg : (YE p kl kf).sep K ⟨3, 0, p.sigLen⟩ = true) (ss : (YE p kl kf).sep K ⟨4, 0, 8 * kWords p⟩ = true)
    {fl : State → BitVec 64} (hfl : ∀ s₀ s₀' s s', EPub p kf kl s₀ s₀' → Made p kf kl K fl s₀ s → Made p kf kl K fl s₀' s' →
      fl s₀ = fl s₀')
    {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (CA p K))) ht).isSome = true) :
    EP p kf kl (Made p kf kl K fl) (fun s₀ s' => Ctx (YE p kl kf) s₀ s' ∧ CoreDone p s₀ s') (callPR 4 n f (CA p K)) := by
  obtain hsk : 0 < p.skLen := by have := ps.hskLen; omega_using [this]
  obtain hsig : 0 < p.sigLen := by have := ps.hsigLen; rcases ps.hcLen with h | h | h <;> omega_using [this, h]
  obtain hscr : 0 < scrBytes p kf := by cases kf <;> simp only [scrBytes, signWords, scratchWords, matrixScratchWords] <;> omega_using []
  obtain ⟨-, o1, o2, w3, w4⟩ := ye_ok hkl hsk hsig hscr
  replace w4 : (YE p kl kf).okW ⟨4, 0, 8 * kWords p⟩ = true := by
    obtain ⟨⟨h₁, -, h₃⟩, h₄⟩ := Lay.okW_iff.mp w4 |>.imp_left Lay.ok_iff.mp
    exact Lay.okW_iff.mpr ⟨Lay.ok_iff.mpr ⟨h₁, by simp only [kWords]; omega_using [], by dsimp only at h₃ ⊢; omega_using [h₃, hkw]⟩, h₄⟩
  obtain r3 := (Lay.okW_iff.mp w3).1
  obtain r4 := (Lay.okW_iff.mp w4).1
  refine callPR_pieceK (lk := lkE p kf) (K := 96) (CA p K) [K, ⟨1, 0, 64⟩, ⟨2, 0, 32⟩]
    [⟨3, 0, p.sigLen⟩, ⟨4, 0, 8 * kWords p⟩] (fun _ _ h => h.1) ⟨hv.1, hv.2.1⟩ hsp hst (by simp [CA])
    (by simp [CA]) (by simp [CA, VG.Impl.MlDsa.X86.KeyGen.Arg.ok, oK, o1, o2, r3, r4]) (by simp [YE]) (by simp [YE])
    (by simp [oK, o1, o2]) (by simp [w3, w4]) tt (fun s₀ s hp h => h.ctx)
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, g₂, post⟩ => ?_)
  · obtain ⟨kh, -, -⟩ := ha.bytes hK (he.mem _ oK)
    obtain ⟨b₀, b₀', b₀'', b₀f⟩ := he.bufK hp (by simp [CA]) oK (K := 96) (by simp [YE])
    obtain ⟨b₁, b₁', b₁'', b₁f⟩ := he.bufK hp (by simp [CA]) o1 (K := 96) (by simp [YE])
    obtain ⟨b₂, b₂', b₂'', b₂f⟩ := he.bufK hp (by simp [CA]) o2 (K := 96) (by simp [YE])
    obtain ⟨b₃, b₃', b₃'', b₃f⟩ := he.bufK hp (by simp [CA]) r3 (K := 96) (by simp [YE])
    obtain ⟨b₄, b₄', b₄'', b₄f⟩ := he.bufK hp (by simp [CA]) r4 (K := 96) (by simp [YE])
    obtain ⟨x₁, x₂⟩ := he.selfK hp (by simp [CA]) (K := 96) (by simp [YE])
    obtain ⟨en, hE⟩ := he.espNat (M := 96) hp (by simp [YE]) (by simp [CA])
    obtain hE2 : 120 ≤ (E1 s₀).toNat := by
      rw [E1_nat s₀ hp.E0_big]; have := hp.sp; simp only [YE] at this; omega_using [this]
    obtain d03 := Buf.disj hp oK r3 sg
    obtain d04 := Buf.disj hp oK r4 ss
    obtain d13 := Buf.disj hp o1 r3 (by simp [Lay.sep, YE, Lay.awr])
    obtain d14 := Buf.disj hp o1 r4 (by simp [Lay.sep, YE, Lay.awr])
    obtain d23 := Buf.disj hp o2 r3 (by simp [Lay.sep, YE, Lay.awr])
    obtain d24 := Buf.disj hp o2 r4 (by simp [Lay.sep, YE, Lay.awr])
    obtain d34 := Buf.disj hp r3 r4 (by simp [Lay.sep, YE, Lay.awr])
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp [CA])
    obtain a₁ := he.arg 1 (by simp [CA])
    obtain a₂ := he.arg 2 (by simp [CA])
    obtain a₃ := he.arg 3 (by simp [CA])
    obtain a₄ := he.arg 4 (by simp [CA])
    have aa := he.argAddr0
    generalize e = e' at *
    sig_pre [coreContract, matrixSignContractW, matrixSignSigW, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    rw [show matrixSecretKeyWords p * 8 = K.len from hK.symm, Nat.mul_comm (kWords p) 8]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, a₂, a₃, a₄, aa, CA, List.getElem_cons_zero,
      List.getElem_cons_succ, VG.Impl.MlDsa.X86.KeyGen.Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceMul, Buf.addr, Buf.rgn, wrR, below, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at *
    and_intros
    all_goals first | exact True.intro | with_reducible assumption | omega_arith
  · obtain ⟨esp, ags⟩ := call_pubs _ hq.1 (by simp [CA, VG.Impl.MlDsa.X86.KeyGen.Arg.ok, oK, o1, o2, r3, r4]) he he'
    have hfe := hfl _ _ _ _ hq ha ha'
    obtain ⟨-, l₁, k₁⟩ := ha.bytes hK (he.mem _ oK)
    obtain ⟨-, l₁', k₂⟩ := ha'.bytes hK (he'.mem _ oK)
    have hc := ha.ctx
    have hc' := ha'.ctx
    obtain l₂ : bytesAt e.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64 = eMu s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o1)]; exact hc.roBytes hp o1 rfl
    obtain l₃ : bytesAt e.mem (Buf.addr s₀ ⟨2, 0, 32⟩) 32 = eRnd s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o2)]; exact hc.roBytes hp o2 rfl
    obtain l₂' : bytesAt e'.mem (Buf.addr s₀' ⟨1, 0, 64⟩) 64 = eMu s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o1)]; exact hc'.roBytes hp' o1 rfl
    obtain l₃' : bytesAt e'.mem (Buf.addr s₀' ⟨2, 0, 32⟩) 32 = eRnd s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o2)]; exact hc'.roBytes hp' o2 rfl
    obtain a₀ := he.arg 0 (by simp [CA])
    obtain a₁ := he.arg 1 (by simp [CA])
    obtain a₂ := he.arg 2 (by simp [CA])
    obtain a₄ := he.arg 4 (by simp [CA])
    obtain a₀' := he'.arg 0 (by simp [CA])
    obtain a₁' := he'.arg 1 (by simp [CA])
    obtain a₂' := he'.arg 2 (by simp [CA])
    obtain a₄' := he'.arg 4 (by simp [CA])
    have hl := hq.2
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [coreContract, matrixSignContractW, matrixSignSigW, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, a₀, a₁, a₂, a₄, a₀', a₁', a₂', a₄', CA, List.getElem_cons_zero,
      List.getElem_cons_succ, VG.Impl.MlDsa.X86.KeyGen.Arg.val, Buf.addr] at *
    refine ⟨esp, ?_, hq.1.ptr oK, hq.1.ptr o1, hq.1.ptr o2, ags 3 (by simp), hq.1.ptr r4⟩
    refine leak_eq (k₁.trans (hfe.trans k₂.symm)) ?_
    rw [l₁, l₂, l₃, l₁', l₂', l₃']; exact hl
  · obtain ⟨-, l₁, -⟩ := ha.bytes hK (he.mem _ oK)
    have hc := ha.ctx
    obtain l₂ : bytesAt e.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64 = eMu s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o1)]; exact hc.roBytes hp o1 rfl
    obtain l₃ : bytesAt e.mem (Buf.addr s₀ ⟨2, 0, 32⟩) 32 = eRnd s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o2)]; exact hc.roBytes hp o2 rfl
    obtain a₀ := he.arg 0 (by simp [CA])
    obtain a₁ := he.arg 1 (by simp [CA])
    obtain a₂ := he.arg 2 (by simp [CA])
    obtain a₃ := he.arg 3 (by simp [CA])
    generalize e = e' at *
    sig_post [coreContract, matrixSignContractW, matrixSignSigW, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, a₂, a₃, CA, List.getElem_cons_zero, List.getElem_cons_succ,
      VG.Impl.MlDsa.X86.KeyGen.Arg.val, g₂, sw_app, Buf.addr] at post l₁ l₂ l₃
    obtain kS : bytesAt s'.mem ((Buf.ptr s₀ (bSig 0 p.sigLen)).setWidth 64) p.sigLen =
        bytesAt s₂.mem ((Buf.ptr s₀ (bSig 0 p.sigLen)).setWidth 64) p.sigLen :=
      Proof.MlKem.bytesAt_congr (lostK (M := 96) hp h' (by simp [CA]) (by simp [YE]) m₂ r3)
    rw [← kS] at post
    refine ⟨h', ?_⟩
    unfold CoreDone
    simp only [Buf.addr]
    rw [← l₁, ← l₂, ← l₃]
    exact post

/-! ## The matrix key -/

/-- A piece with a precondition `φ` on the initial state, which it keeps. -/
theorem piece_pure {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (φ : State → Prop) (h : Piece Pre Pub A B c) :
    Piece Pre Pub (fun s₀ s => A s₀ s ∧ φ s₀) (fun s₀ s => B s₀ s ∧ φ s₀) c where
  wp s₀ s hp ha := (h.wp s₀ s hp ha.1).mono fun _ hb => ⟨hb, ha.2⟩
  ct s₀ s₀' hp hp' hq := (h.ct s₀ s₀' hp hp' hq).mono (fun _ _ ⟨a, a'⟩ => ⟨a.1, a'.1⟩) fun _ _ h => h

/-- The key on entry, of the form `kf`. -/
abbrev Holds (p : Params) (kf : KeyForm) (s₀ : State) : Prop :=
  VG.Proof.MlDsa.SecretHolds p kf s₀.mem ((arg s₀ 0).setWidth 64)

theorem eaddr0 (s₀ : State) (i l : Nat) : Buf.addr s₀ ⟨i, 0, l⟩ = (arg s₀ i).setWidth 64 := by
  simp only [Buf.addr, Buf.ptr, BitVec.add_zero]

/-- The matrix key that `vg_mldsa*_sign` prepares fits after the core's working space. -/
theorem key_fits (h3 : Ok3 p) : 8 * kWords p + matrixKeyBytes p p.skLen ≤ scrBytes p .encoded ∧ 8 * prepareScratchWords ≤ 8 * kWords p := by
  rcases h3 with rfl | rfl | rfl <;> decide

theorem okA {i o l : Nat} (hi : i < 5) (hl : 0 < l) (h : o + l ≤ (YE p kl kf).alen i) :
    (YE p kl kf).ok ⟨i, o, l⟩ = true := Lay.ok_iff.mpr ⟨hi, hl, h⟩

/-- The matrix key that `vg_mldsa*_sign` prepares. -/
theorem keyBuf_ok (h3 : Ok3 p) : (YE p kl .encoded).ok (keyBuf p) = true ∧ (YE p kl .encoded).ok (sc 0 (8 * prepareScratchWords)) = true :=
  ⟨okA (by decide) (by have := VG.Proof.MlDsa.MatrixKey.len_le p p.skLen; omega_using [this]) (key_fits h3).1,
    okA (by decide) (by decide) (by
      have := key_fits h3; show 0 + 8 * prepareScratchWords ≤ scrBytes p .encoded; omega_using [this])⟩

/-- The call that prepares the matrix key of an encoded key, whose flag depends on `ρ` alone. -/
theorem prep_piece {n : String} {f : Prog isa} (hv : Verified X86.target f (Prepare.secretContract p X86.abi 96))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (ps : PS p) (h3 : Ok3 p) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (prepArgs p))) ht).isSome = true) :
    EP p .encoded p.skLen (fun s₀ s => Ctx (YE p p.skLen .encoded) s₀ s)
      (Made p .encoded p.skLen (keyBuf p) fun s₀ => Prepare.keyF p (eSk p s₀)) (callPR 4 n f (prepArgs p)) := by
  obtain hsk : 0 < p.skLen := by have := ps.hskLen; omega_using [this]
  obtain ⟨r1, r2⟩ := keyBuf_ok (kl := p.skLen) h3
  obtain o0 : (YE p p.skLen .encoded).ok ⟨0, 0, p.skLen⟩ = true := okA (by decide) hsk (Nat.le_of_eq (Nat.zero_add _))
  obtain w1 : (YE p p.skLen .encoded).okW (keyBuf p) = true := Lay.okW_iff.mpr ⟨r1, rfl⟩
  obtain w2 : (YE p p.skLen .encoded).okW (sc 0 (8 * prepareScratchWords)) = true := Lay.okW_iff.mpr ⟨r2, rfl⟩
  refine callPR_pieceK (lk := lkE p .encoded) (K := 96) (prepArgs p) [⟨0, 0, p.skLen⟩]
    [keyBuf p, sc 0 (8 * prepareScratchWords)] (fun _ _ h => h.1) ⟨hv.1, hv.2.1⟩ hsp hst (by simp [prepArgs])
    (by simp [prepArgs]) (by simp [prepArgs, VG.Impl.MlDsa.X86.KeyGen.Arg.ok, o0, r1, r2]) (by simp [YE]) (by simp [YE])
    (by simp [o0]) (by simp [w1, w2]) tt (fun s₀ s hp h => h)
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, g₂, post⟩ => ?_)
  · obtain ⟨b₀, b₀', b₀'', b₀f⟩ := he.bufK hp (by simp [prepArgs]) o0 (K := 96) (by simp [YE])
    obtain ⟨b₁, b₁', b₁'', b₁f⟩ := he.bufK hp (by simp [prepArgs]) r1 (K := 96) (by simp [YE])
    obtain ⟨b₂, b₂', b₂'', b₂f⟩ := he.bufK hp (by simp [prepArgs]) r2 (K := 96) (by simp [YE])
    obtain ⟨x₁, x₂⟩ := he.selfK hp (by simp [prepArgs]) (K := 96) (by simp [YE])
    obtain ⟨en, hE⟩ := he.espNat (M := 96) hp (by simp [YE]) (by simp [prepArgs])
    obtain hE2 : 120 ≤ (E1 s₀).toNat := by
      rw [E1_nat s₀ hp.E0_big]; have := hp.sp; simp only [YE] at this; omega_using [this]
    obtain d01 := Buf.disj hp o0 r1 (VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩))
    obtain d02 := Buf.disj hp o0 r2 (VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩))
    obtain d12 := Buf.disj hp r1 r2 (VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inl ⟨rfl, .inr (by
      have := (key_fits h3).2; dsimp only; omega_using [this])⟩))
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp [prepArgs])
    obtain a₁ := he.arg 1 (by simp [prepArgs])
    obtain a₂ := he.arg 2 (by simp [prepArgs])
    have aa := he.argAddr0
    generalize e = e' at *
    sig_pre [Prepare.secretContract, prepareSecretKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    rw [show matrixSecretKeyWords p * 8 = matrixKeyBytes p p.skLen from rfl, Nat.mul_comm prepareScratchWords 8]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, a₂, aa, prepArgs, List.getElem_cons_zero,
      List.getElem_cons_succ, VG.Impl.MlDsa.X86.KeyGen.Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceMul, Buf.rgn, wrR, below, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at *
    and_intros
    all_goals first | exact True.intro | with_reducible assumption | omega_arith
  · obtain ⟨esp, -⟩ := call_pubs _ hq.1 (by simp [prepArgs, VG.Impl.MlDsa.X86.KeyGen.Arg.ok, o0, r1, r2]) he he'
    obtain l₁ : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.skLen⟩) p.skLen = eSk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o0)]; exact ha.roBytes hp o0 rfl
    obtain l₂ : bytesAt e'.mem (Buf.addr s₀' ⟨0, 0, p.skLen⟩) p.skLen = eSk p s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o0)]; exact ha'.roBytes hp' o0 rfl
    obtain a₀ := he.arg 0 (by simp [prepArgs])
    obtain a₁ := he.arg 1 (by simp [prepArgs])
    obtain a₂ := he.arg 2 (by simp [prepArgs])
    obtain a₀' := he'.arg 0 (by simp [prepArgs])
    obtain a₁' := he'.arg 1 (by simp [prepArgs])
    obtain a₂' := he'.arg 2 (by simp [prepArgs])
    have hl := rho_eq ps hq
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [Prepare.secretContract, prepareSecretKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, a₀, a₁, a₂, a₀', a₁', a₂', prepArgs, List.getElem_cons_zero,
      List.getElem_cons_succ, VG.Impl.MlDsa.X86.KeyGen.Arg.val, Buf.addr] at *
    refine ⟨esp, ?_, hq.1.ptr o0, hq.1.ptr r1, hq.1.ptr r2⟩
    rw [l₁, l₂]; exact congrArg leakBytes hl
  · obtain l₁ : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.skLen⟩) p.skLen = eSk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o0)]; exact ha.roBytes hp o0 rfl
    obtain a₀ := he.arg 0 (by simp [prepArgs])
    obtain a₁ := he.arg 1 (by simp [prepArgs])
    have lk : ∀ i < Prepare.keyB p .signing, s'.mem (Buf.addr s₀ (keyBuf p) + BitVec.ofNat 64 i) =
        s₂.mem (Buf.addr s₀ (keyBuf p) + BitVec.ofNat 64 i) := lostK (M := 96) hp h' (by simp [prepArgs]) (by simp [YE]) m₂ r1
    generalize e = e' at *
    sig_post [Prepare.secretContract, prepareSecretKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, prepArgs, List.getElem_cons_zero, List.getElem_cons_succ,
      VG.Impl.MlDsa.X86.KeyGen.Arg.val] at post
    rw [show bytesAt e'.mem ((Buf.ptr s₀ ⟨0, 0, p.skLen⟩).setWidth 64) p.skLen = eSk p s₀ from l₁] at post
    have post : Prepare.Prepared p .signing (eSk p s₀) s₂.mem (Buf.addr s₀ (keyBuf p)) := post
    have q := post.congr lk
    exact ⟨h', (Prepare.Prepared.secret q).2, q.1, q.2.2⟩

/-! ## The bodies -/

/-- The body of `vg_mldsa*_sign`. -/
theorem entry_piece {np n : String} {prep f : Prog isa} (hP : Verified X86.target prep (Prepare.secretContract p X86.abi 96))
    (hPsp : NoSp prep) (hPst : stackUse prep ≤ 96) (hv : Verified X86.target f (coreContract p))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (h3 : Ok3 p)
    {ht₁ ht₂ : Taint.Hint VG.X86.Taint.T}
    (t₁ : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (prepArgs p))) ht₁).isSome = true)
    (t₂ : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p .encoded))) ht₂).isSome = true) :
    EP p .encoded p.skLen (fun s₀ s => s = P0 s₀ ∧ Holds p .encoded s₀)
      (fun s₀ s' => Ctx (YE p p.skLen .encoded) s₀ s' ∧ CoreDone p s₀ s') (entryBody p .encoded np prep n f) := by
  have ps := PS.of h3
  have hf := key_fits h3
  refine ((liftE (ldsc_piece (Y := YE p p.skLen .encoded) (ht := .block []) (by kernel_rfl))).seq
    ((prep_piece hP hPsp hPst ps h3 t₁).seq (core_piece hv hsp hst (Nat.le_refl _) ps (by omega_using [hf]) rfl
      (keyBuf_ok h3).1 (VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩))
      (VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inl ⟨rfl, .inr (Nat.le_of_eq (Nat.zero_add _))⟩))
      (fun s₀ s₀' _ _ hq _ _ => ?_) t₂))).mono (fun _ _ _ h => h.1) fun _ _ _ h => h
  rw [Prepare.keyF, Prepare.keyF, ite_congr (propext (Prepare.allF_congr (rho_eq ps hq))) (fun _ => rfl) fun _ => rfl]

/-- The body of `vg_mldsa*_sign_prepared_matrix`. -/
theorem prepared_piece {n : String} {f : Prog isa} (hv : Verified X86.target f (coreContract p))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (h3 : Ok3 p) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p .matrix))) ht).isSome = true) :
    EP p .matrix (matrixKeyBytes p p.skLen) (fun s₀ s => s = P0 s₀ ∧ Holds p .matrix s₀)
      (fun s₀ s' => Ctx (YE p (matrixKeyBytes p p.skLen) .matrix) s₀ s' ∧ CoreDone p s₀ s') (entryBody p .matrix "" (.block []) n f) := by
  have ps := PS.of h3
  have hf := key_fits h3
  have hl := VG.Proof.MlDsa.MatrixKey.len_le p p.skLen
  have oK : (YE p (matrixKeyBytes p p.skLen) .matrix).ok (bSk 0 (matrixKeyBytes p p.skLen)) = true :=
    okA (by decide) (by omega_using [hl]) (Nat.le_of_eq (Nat.zero_add _))
  let fl : State → BitVec 64 := fun s₀ => matrixKeyFlag p.skLen s₀.mem ((arg s₀ 0).setWidth 64)
  refine (piece_pure (Holds p .matrix) (liftE (ldsc_piece (Y := YE p (matrixKeyBytes p p.skLen) .matrix) (ht := .block []) (by kernel_rfl)))).seq
    (Piece.seq (B := Made p .matrix (matrixKeyBytes p p.skLen) (bSk 0 (matrixKeyBytes p p.skLen)) fl) (Verify.nil_piece fun s₀ s hp h => ?_)
      (core_piece hv hsp hst (by omega_using [hl]) ps (by simp only [kWords, scrBytes, signWords, matrixScratchWords]; omega_arith) rfl oK
        (VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩))
        (VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩)) (fun s₀ s₀' s s' hq ha ha' => ?_) tt))
  · have hb := h.1.roBytes hp oK rfl
    have e0 : Buf.addr s₀ (bSk 0 (matrixKeyBytes p p.skLen)) = (arg s₀ 0).setWidth 64 := eaddr0 s₀ 0 _
    refine ⟨h.1, VG.Proof.MlDsa.SecretHolds.congr (k := .matrix) hb (by rw [e0]; exact h.2), ?_, ?_⟩
    · refine (VG.Proof.MlDsa.encoding_congr (k := .matrix) hb).trans ?_
      rw [e0, eSk, eaddr0]
    · exact (VG.Proof.MlDsa.MatrixKey.flag_congr (VG.Proof.MlDsa.MatrixKey.bytes_ptwise hb)).trans (by rw [e0])
  · have e : (fl s₀ != 0) = (fl s₀' != 0) := rowsB_eq (kf := .matrix) hq.1.2.2
    have h01 : ∀ {s₀ s : State}, Made p .matrix (matrixKeyBytes p p.skLen) (bSk 0 (matrixKeyBytes p p.skLen)) fl s₀ s →
        fl s₀ = 0 ∨ fl s₀ = 1 := fun h => h.key.imp (fun k => h.flag.symm.trans k.1) fun k => h.flag.symm.trans k.1
    rcases h01 ha with h | h <;> rcases h01 ha' with h' | h' <;> rw [h, h'] at e ⊢ <;> exact absurd e (by decide)

/-! ## The contracts -/

theorem ye_n (p : Params) (kl : Nat) (kf : KeyForm) : (YE p kl kf).n = 5 := rfl

set_option linter.unusedSimpArgs false in
theorem ePre_of {s₀ : State} (h : (signContract p X86.abi 136).pre s₀) : TPre (YE p p.skLen .encoded) s₀ := by
  sig_pre [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, d03, d04, d0g, d13, d14, d1g, d23, d24, d2g, d34, d3g, d4g, r0, r1, r2, r3, r4, rg,
    s0, s1, s2, s3, s4, sg, f0, f1, f2, f3, f4⟩ := h
  obtain hs : (⟨(E0 s₀).setWidth 64 - 136#64, 136⟩ : Region) = below (E0 s₀) 136 := by
    simp only [below]; rw [VG.X86.Taint.sub_setWidth (by omega)]
  rw [hs] at s0 s1 s2 s3 s4 sg
  obtain c5 : ∀ i, i < (YE p p.skLen .encoded).n → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := fun i hi => by
    rw [ye_n] at hi; omega_using [hi]
  obtain aw : ∀ i, (YE p p.skLen .encoded).awr i = (i == 3 || i == 4) := fun i => by
    rcases i with _ | _ | _ | _ | _ | i <;> rfl
  refine ⟨h1, by show 16 ≤ 136; decide, by rw [ye_n]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sg, ?_, by show 4 < 5; decide⟩
  · intro i hi hw
    rw [h3]
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    all_goals simp [aw] at hw
  · intro i hi hw
    rw [h4]
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    · simp [aw] at hw
    · simp [aw] at hw
    · simp [aw] at hw
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · rw [h4]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  · intro i hi j hj hne hw
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j hj with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | (simp [aw] at hw; done) | skip
    exacts [d03, d04, d13, d14, d23, d24, d03.symm, d13.symm, d23.symm, d34, d04.symm, d14.symm, d24.symm, d34.symm]
  · intro i hi
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    exacts [d0g.symm, d1g.symm, d2g.symm, d3g.symm, d4g.symm]
  · intro i hi
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    exacts [r0, r1, r2, r3, r4]
  · intro i hi
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    exacts [s0, s1, s2, s3, s4]
  · intro i hi
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    exacts [f0, f1, f2, f3, f4]

theorem ePub_of {s₀ s₀' : State} (h : (signContract p X86.abi 136).pub s₀ s₀') : EPub p .encoded p.skLen s₀ s₀' := by
  sig_pub [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, e₂, a0, a1, a2, a3, a4⟩ := h
  refine ⟨⟨e₁, fun i hi => ?_, rfl⟩, ?_⟩
  · rw [ye_n] at hi
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega_using [hi]
    exacts [a0, a1, a2, a3, a4]
  · simp only [eSk, eMu, eRnd, eaddr0]
    exact e₂

set_option linter.unusedSimpArgs false in
theorem mPre_of {s₀ : State} (h : (matrixSignContract p X86.abi 136).pre s₀) :
    TPre (YE p (matrixKeyBytes p p.skLen) .matrix) s₀ ∧ Holds p .matrix s₀ := by
  sig_pre [matrixSignContract, matrixSignSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, d03, d04, d0g, d13, d14, d1g, d23, d24, d2g, d34, d3g, d4g, r0, r1, r2, r3, r4, rg,
    s0, s1, s2, s3, s4, sg, f0, f1, f2, f3, f4, kp⟩ := h
  obtain hs : (⟨(E0 s₀).setWidth 64 - 136#64, 136⟩ : Region) = below (E0 s₀) 136 := by
    simp only [below]; rw [VG.X86.Taint.sub_setWidth (by omega)]
  rw [hs] at s0 s1 s2 s3 s4 sg
  obtain c5 : ∀ i, i < (YE p (matrixKeyBytes p p.skLen) .matrix).n → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := fun i hi => by
    rw [ye_n] at hi; omega_using [hi]
  obtain aw : ∀ i, (YE p (matrixKeyBytes p p.skLen) .matrix).awr i = (i == 3 || i == 4) := fun i => by
    rcases i with _ | _ | _ | _ | _ | i <;> rfl
  refine ⟨⟨h1, by show 16 ≤ 136; decide, by rw [ye_n]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sg, ?_, by show 4 < 5; decide⟩, kp⟩
  · intro i hi hw
    rw [h3]
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    all_goals simp [aw] at hw
  · intro i hi hw
    rw [h4]
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    · simp [aw] at hw
    · simp [aw] at hw
    · simp [aw] at hw
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · rw [h4]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  · intro i hi j hj hne hw
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j hj with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | (simp [aw] at hw; done) | skip
    exacts [d03, d04, d13, d14, d23, d24, d03.symm, d13.symm, d23.symm, d34, d04.symm, d14.symm, d24.symm, d34.symm]
  · intro i hi
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    exacts [d0g.symm, d1g.symm, d2g.symm, d3g.symm, d4g.symm]
  · intro i hi
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    exacts [r0, r1, r2, r3, r4]
  · intro i hi
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    exacts [s0, s1, s2, s3, s4]
  · intro i hi
    rcases c5 i hi with rfl | rfl | rfl | rfl | rfl
    exacts [f0, f1, f2, f3, f4]

theorem mPub_of {s₀ s₀' : State} (h : (matrixSignContract p X86.abi 136).pub s₀ s₀') :
    EPub p .matrix (matrixKeyBytes p p.skLen) s₀ s₀' := by
  sig_pub [matrixSignContract, matrixSignSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, e₂, a0, a1, a2, a3, a4⟩ := h
  obtain ⟨hf, e₂⟩ := VG.Proof.MlDsa.matrixLeak_inj e₂
  refine ⟨⟨e₁, fun i hi => ?_, ?_⟩, ?_⟩
  · rw [ye_n] at hi
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega_using [hi]
    exacts [a0, a1, a2, a3, a4]
  · have hr : rowsB p .matrix s₀ = rowsB p .matrix s₀' := congrArg (fun f : BitVec 64 => f != 0) hf
    simp only [lkE, hr]
  · simp only [eSk, eMu, eRnd, eaddr0]
    exact e₂

/-- The body of `vg_mldsa*_sign` never writes `esp`, if what it calls does not. -/
theorem entryBody_nosp (p : Params) {np n : String} {prep f : Prog isa} (hP : NoSp prep) (hsp : NoSp f) :
    NoSp (entryBody p .encoded np prep n f) :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.callPR hP) (NoSp.callPR hsp))

/-- The body of `vg_mldsa*_sign` never writes `ebp`, if what it calls does not. -/
theorem entryBody_fp (p : Params) {np n : String} {prep f : Prog isa} (hP : noFp prep = true) (hsp : noFp f = true) :
    noFp (entryBody p .encoded np prep n f) = true :=
  noFp_seq (by kernel_rfl) (noFp_seq (Fp.callPR hP) (Fp.callPR hsp))

/-- The body of `vg_mldsa*_sign_prepared_matrix` never writes `esp`, if the core does not. -/
theorem preparedBody_nosp (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) :
    NoSp (entryBody p .matrix "" (.block []) n f) :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.callPR hsp))

/-- The body of `vg_mldsa*_sign_prepared_matrix` never writes `ebp`, if the core does not. -/
theorem preparedBody_fp (p : Params) {n : String} {f : Prog isa} (hsp : noFp f = true) :
    noFp (entryBody p .matrix "" (.block []) n f) = true :=
  noFp_seq (by kernel_rfl) (noFp_seq (by kernel_rfl) (Fp.callPR hsp))

/-- `vg_mldsa*_sign` never writes `esp`, if what it calls does not. -/
theorem signEntry_nosp (p : Params) {np n : String} {prep f : Prog isa} (hP : NoSp prep) (hsp : NoSp f) :
    NoSp (signEntry p np prep n f) := NoSp.leaf (entryBody_nosp p hP hsp)

/-- `vg_mldsa*_sign_prepared_matrix` never writes `esp`, if its core does not. -/
theorem signPrepared_nosp (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) : NoSp (signPrepared p n f) :=
  NoSp.leaf (preparedBody_nosp p hsp)

/-- The two functions, leaves around their bodies. -/
theorem entry_leaf {b : Prog isa} (kf : KeyForm) (hsp : NoSp b) (hfp : noFp b = true)
    (h : EP p kf (VG.Proof.MlDsa.keySize p p.skLen kf) (fun s₀ s => s = P0 s₀ ∧ Holds p kf s₀)
      (fun s₀ s' => Ctx (YE p (VG.Proof.MlDsa.keySize p p.skLen kf) kf) s₀ s' ∧ CoreDone p s₀ s') b) :
    Piece (fun s => TPre (YE p (VG.Proof.MlDsa.keySize p p.skLen kf) kf) s ∧ Holds p kf s)
      (EPub p kf (VG.Proof.MlDsa.keySize p p.skLen kf))
      (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (CoreDone p s₀) s₀ s') (leaf b) := by
  have hb : Piece (fun s => TPre (YE p (VG.Proof.MlDsa.keySize p p.skLen kf) kf) s ∧ Holds p kf s)
      (EPub p kf (VG.Proof.MlDsa.keySize p p.skLen kf)) (fun s₀ s => s = P0 s₀)
      (fun s₀ s' => Ctx (YE p (VG.Proof.MlDsa.keySize p p.skLen kf) kf) s₀ s' ∧ CoreDone p s₀ s') b :=
    { wp := fun s₀ s h₀ ha => h.wp s₀ s h₀.1 ⟨ha, h₀.2⟩
      ct := fun s₀ s₀' h₀ h₀' hq => (h.ct s₀ s₀' h₀.1 h₀'.1 hq).mono
        (fun _ _ ⟨a, a'⟩ => ⟨⟨a, h₀.2⟩, ⟨a', h₀'.2⟩⟩) fun _ _ h => h }
  exact Piece.leaf (W (YE p (VG.Proof.MlDsa.keySize p p.skLen kf) kf)) hsp hfp
    (fun _ hp => ⟨hp.1.E0_big, by have := hp.1.sp'; omega_using [this]⟩)
    (fun _ hp => hp.1.hW) (fun _ _ _ _ hq => hq.1.1) (hb.mono (fun _ _ _ h => h)
      fun _ _ _ h => ⟨⟨h.1.frame, h.1.esp, h.1.rd, h.1.wr⟩, h.2⟩)

/-- Memory with the arguments `0`, `0x2000`, `0x3000`, `0x8000` and `0x10000` at `0x5004`. -/
def satMem : Mem := fun a =>
  if a = 0x5009 then 0x20 else if a = 0x500d then 0x30 else if a = 0x5011 then 0x80 else if a = 0x5016 then 1 else 0

theorem entry_sat (h3 : Ok3 p) : ∃ s, (signContract p X86.abi 136).pre s := by
  rcases h3 with rfl | rfl | rfl
  · refine ⟨satState satMem [⟨0, 2560⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩] [⟨0x8000, 2420⟩, ⟨0x10000, scratchWords mlDsa44 * 8⟩, ⟨0x5004, 20⟩], ?_⟩
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  · refine ⟨satState satMem [⟨0, 4032⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩] [⟨0x8000, 3309⟩, ⟨0x10000, scratchWords mlDsa65 * 8⟩, ⟨0x5004, 20⟩], ?_⟩
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  · refine ⟨satState satMem [⟨0, 4896⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩] [⟨0x8000, 4627⟩, ⟨0x10000, scratchWords mlDsa87 * 8⟩, ⟨0x5004, 20⟩], ?_⟩
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]

/-- `vg_mldsa{44,65,87}_sign`, calling functions verified against `secretContract` and `coreContract`,
is verified against `signContract`. -/
theorem entry_verified {np n : String} {prep f : Prog isa} (h3 : Ok3 p)
    (hP : Verified X86.target prep (Prepare.secretContract p X86.abi 96)) (hPsp : NoSp prep) (hPfp : noFp prep = true)
    (hPst : stackUse prep ≤ 96) (hv : Verified X86.target f (coreContract p)) (hsp : NoSp f) (hfp : noFp f = true)
    (hst : stackUse f ≤ 96)
    {ht₁ ht₂ : Taint.Hint VG.X86.Taint.T}
    (t₁ : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (prepArgs p))) ht₁).isSome = true)
    (t₂ : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p .encoded))) ht₂).isSome = true) :
    Verified X86.target (signEntry p np prep n f) (signContract p X86.abi 136) := by
  obtain ps := PS.of h3
  refine Piece.verified (((entry_leaf .encoded (entryBody_nosp p hPsp hsp) (entryBody_fp p hPfp hfp) (entry_piece hP hPsp hPst hv hsp hst h3 t₁ t₂)).pre_mono
    (fun _ h => ⟨ePre_of h, trivial⟩) fun _ _ _ _ h => ePub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) (entry_sat h3)
  obtain ⟨habi, -, -, s, hd, hm, hax⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  obtain hsk : 0 < p.skLen := by have := ps.hskLen; omega_using [this]
  obtain hsig : 0 < p.sigLen := by have := ps.hsigLen; rcases ps.hcLen with h | h | h <;> omega_using [this, h]
  obtain hscr : 0 < scrBytes p .encoded := by simp only [scrBytes, signWords, scratchWords]; omega_using []
  rw [sw_app, hax, argKeep (ePre_of h₀) hm (k := 3) (l := p.sigLen)
    (Lay.okW_iff.mp (ye_ok (Nat.le_refl _) hsk hsig hscr).2.2.2.1).1]
  unfold CoreDone at hd
  simp only [eSk, eMu, eRnd, eaddr0] at hd
  exact hd

/-- `satMem`, but with the first argument `0x200000`. -/
def satMemM0 : Mem := fun a => if a = 0x5006 then 0x20 else satMem a

/-- `satMemM0`, with a matrix key at `0x200000`. -/
noncomputable abbrev satMemM (p : Params) : Mem := VG.Proof.MlDsa.secretMem p satMemM0 0x200000

theorem satMemM_lt (hp : Ok3 p) : (0x200000 : Addr).toNat + matrixKeyBytes p p.skLen ≤ 2 ^ 64 := by
  rcases hp with rfl | rfl | rfl <;> decide

theorem satMemM_holds (hp : Ok3 p) : MatrixSecretKey p (satMemM p) 0x200000 :=
  VG.Proof.MlDsa.secretMem_holds (by have := satMemM_lt hp; simp only [BitVec.reduceToNat] at this; omega_using [this])

theorem prepared_sat (hp : Ok3 p) : ∃ s, (matrixSignContract p X86.abi 136).pre s := by
  refine ⟨satState (satMemM p) [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩]
    [⟨0x8000, p.sigLen⟩, ⟨0x10000, matrixScratchWords p * 8⟩, ⟨0x5004, 20⟩], ?_⟩
  have hk := satMemM_holds hp
  have a0 : ∀ τ : State, τ.mem = (satMemM p) → τ.gpr .esp = 0x5000 →
      arg τ 0 = 0x200000 ∧ arg τ 1 = 0x2000 ∧ arg τ 2 = 0x3000 ∧ arg τ 3 = 0x8000 ∧ arg τ 4 = 0x10000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [Mem.readW_congr (m' := satMemM0) fun j hj => VG.Proof.MlDsa.secretMem_low (satMemM_lt hp) ?_]
    all_goals first | kernel_rfl | (revert hj; revert j; decide)
  obtain ⟨b0, b1, b2, b3, b4⟩ := a0 (satState (satMemM p) [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩]
    [⟨0x8000, p.sigLen⟩, ⟨0x10000, matrixScratchWords p * 8⟩, ⟨0x5004, 20⟩]) rfl rfl
  have ag : argAddr (satState (satMemM p) [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩]
    [⟨0x8000, p.sigLen⟩, ⟨0x10000, matrixScratchWords p * 8⟩, ⟨0x5004, 20⟩]) 0 = 0x5004 := rfl
  sig_pre [matrixSignContract, matrixSignSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  simp only [b0, b1, b2, b3, b4, ag]
  rcases hp with rfl | rfl | rfl
  all_goals
    and_intros
    all_goals first
      | exact hk
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel

/-- `vg_mldsa{44,65,87}_sign_prepared_matrix`, calling a core verified against `coreContract`,
is verified against `matrixSignContract`. -/
theorem prepared_verified {n : String} {f : Prog isa} (h3 : Ok3 p) (hv : Verified X86.target f (coreContract p))
    (hsp : NoSp f) (hfp : noFp f = true) (hst : stackUse f ≤ 96) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p .matrix))) ht).isSome = true) :
    Verified X86.target (signPrepared p n f) (matrixSignContract p X86.abi 136) := by
  obtain ps := PS.of h3
  refine Piece.verified (((entry_leaf .matrix (preparedBody_nosp p hsp) (preparedBody_fp p hfp) (prepared_piece hv hsp hst h3 tt)).pre_mono
    (fun _ h => mPre_of h) fun _ _ _ _ h => mPub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) (prepared_sat h3)
  obtain ⟨habi, -, -, s, hd, hm, hax⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [matrixSignContract, matrixSignSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  obtain hsk : 0 < p.skLen := by have := ps.hskLen; omega_using [this]
  obtain hsig : 0 < p.sigLen := by have := ps.hsigLen; rcases ps.hcLen with h | h | h <;> omega_using [this, h]
  obtain hscr : 0 < scrBytes p .matrix := by simp only [scrBytes, signWords, matrixScratchWords]; omega_using []
  rw [sw_app, hax, argKeep (mPre_of h₀).1 hm (k := 3) (l := p.sigLen)
    (Lay.okW_iff.mp (ye_ok (VG.Proof.MlDsa.len_le_size p p.skLen .matrix) hsk hsig hscr).2.2.2.1).1]
  unfold CoreDone at hd
  simp only [eSk, eMu, eRnd, eaddr0] at hd
  exact hd

end

end VG.Proof.MlDsa.X86.SignEntry
