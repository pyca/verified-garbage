module

public import VerifiedGarbage.Proof.MlDsa.X86.Sign.Pre
public import VerifiedGarbage.Proof.MlDsa.X86.Sign.Params
public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Call
public import VerifiedGarbage.Impl.MlDsa.X86.Sign.Entry
public import VerifiedGarbage.Proof.MlDsa.KeyForm
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Local
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Verified
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.MlDsa.Prepare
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
set `KEYS` (and the second copies the rows of its matrix key, if it has them, to
`scratch`: `load_piece`) and call the core (`signCoreContract`), whose precondition this makes hold
(`core_piece`). They are proven as the other top-level functions on x86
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
open VG.Impl.MlDsa (KeyForm)
open VG.Proof.MlDsa.X86.Sign (keysWord KeysIn signCoreContract aBase t0B)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The entries' layout, for a key of `kl` bytes. -/
def YE (p : Params) (kl : Nat) : Lay :=
  ⟨[(kl, false), (64, false), (32, false), (p.sigLen, true), (scrBytes p, true)], 4, 136⟩

section
variable (p : Params) (s₀ : State)
/-- The encoded private key (the first `skLen` bytes of the key), `μ` and `rnd`, on entry. -/
abbrev eSk : List Byte := bytesAt s₀.mem (Buf.addr s₀ ⟨0, 0, p.skLen⟩) p.skLen
abbrev eMu : List Byte := bytesAt s₀.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64
abbrev eRnd : List Byte := bytesAt s₀.mem (Buf.addr s₀ ⟨2, 0, 32⟩) 32
/-- `scratch`. -/
abbrev eScr : Addr := (arg s₀ 4).setWidth 64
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
  TPub (YE p kl) (lkE p kf) s₀ s₀' ∧ signLeak p (eSk p s₀) (eMu s₀) (eRnd s₀) = signLeak p (eSk p s₀') (eMu s₀') (eRnd s₀')

/-- The pieces of the entries. -/
abbrev EP (p : Params) (kf : KeyForm) (kl : Nat) (A B : State → State → Prop) (c : Prog isa) : Prop :=
  Piece (TPre (YE p kl)) (EPub p kf kl) A B c

theorem liftE {p : Params} {kf : KeyForm} {kl : Nat} {A B : State → State → Prop} {c : Prog isa}
    (h : Piece (TPre (YE p kl)) (TPub (YE p kl) (lkE p kf)) A B c) : EP p kf kl A B c :=
  h.pre_mono (fun _ h => h) fun _ _ _ _ h => h.1

/-! ## The call of the core -/

section
variable {p : Params} {kf : KeyForm} {kl : Nat} {A : State → State → Prop}

/-- What the core leaves: its result and the signature, for the key, `μ` and `rnd` on entry. -/
def CoreDone (p : Params) (s₀ s : State) : Prop :=
  Outcome (fun b => signMu p b (eSk p s₀) (eMu s₀) (eRnd s₀)) (s.gpr .eax)
    (bytesAt s.mem (Buf.addr s₀ ⟨3, 0, p.sigLen⟩) p.sigLen)

theorem ye_ok (hkl : p.skLen ≤ kl) (hsk : 0 < p.skLen) (hsig : 0 < p.sigLen) (hscr : 0 < scrBytes p) :
    (YE p kl).ok ⟨0, 0, p.skLen⟩ = true ∧ (YE p kl).ok ⟨1, 0, 64⟩ = true ∧ (YE p kl).ok ⟨2, 0, 32⟩ = true ∧
      (YE p kl).okW ⟨3, 0, p.sigLen⟩ = true ∧ (YE p kl).okW ⟨4, 0, scrBytes p⟩ = true := by
  simp only [Lay.okW_iff, Lay.ok_iff, YE, Lay.n, Lay.alen, Lay.awr]
  simp only [List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]
  exact ⟨⟨by omega_using [], hsk, hkl⟩, ⟨by omega_using [], by omega_using [], by omega_using []⟩, ⟨by omega_using [], by omega_using [], by omega_using []⟩,
    ⟨⟨by omega_using [], hsig, by omega_using []⟩, trivial⟩, ⟨by omega_using [], hscr, by omega_using []⟩, trivial⟩

/-- Bytes of a region at `x + o`, from those of a region at `x` around it. -/
theorem off_congr {m m' : Mem} {x : Addr} {L : Nat} (h : ∀ j < L, m' (x + BitVec.ofNat 64 j) = m (x + BitVec.ofNat 64 j))
    {o len : Nat} (ho : o + len ≤ L) : ∀ i < len, m' (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      m (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega_using [ho, hi])

theorem keysWord_congr {m m' : Mem} {x : Addr} {L : Nat}
    (h : ∀ j < L, m' (x + BitVec.ofNat 64 j) = m (x + BitVec.ofNat 64 j)) (hL : oKEYS + 4 ≤ L) :
    keysWord m' x = keysWord m x :=
  Mem.readW_congr fun i hi => off_congr h hL i hi

theorem keysIn_congr {p : Params} {m m' : Mem} {x : Addr} {sk : List Byte}
    (h : ∀ j < scrBytes p, m' (x + BitVec.ofNat 64 j) = m (x + BitVec.ofNat 64 j)) (ps : VG.Proof.MlDsa.X86.Sign.PS p)
    (hk : KeysIn p m x sk) : KeysIn p m' x sk := by
  have hs : scrBytes p = 1024 * (p.k * p.ℓ + 4 * p.k + 3 * p.ℓ + 32) := (Nat.mul_comm _ _).trans ps.hscr
  obtain ⟨h0, A, hA⟩ := hk
  refine ⟨fun r hr => VG.Proof.MlDsa.Sign.polyIs_congr (off_congr h ?_) (h0 r hr), A, fun r hr s hs' =>
    ⟨(hA r hr s hs').1, VG.Proof.MlDsa.Sign.polyIs_congr (off_congr h ?_) (hA r hr s hs').2⟩⟩
  · rw [hs]; simp only [oP, t0B]; omega_using [hr]
  · have := VG.Proof.MlDsa.X86.Sign.aIdx hr hs'
    rw [hs]; simp only [oP, aBase]; omega_using [this]

theorem eScr_addr (s₀ : State) (L : Nat) : Buf.addr s₀ ⟨4, 0, L⟩ = eScr s₀ := by
  simp only [Buf.addr, Buf.ptr, BitVec.add_zero]

/-- `KEYS` as `setKeys` sets it. -/
abbrev kv (p : Params) (kf : KeyForm) (s₀ : State) : BitVec 32 := if rowsB p kf s₀ then 1 else 0

/-- What the core needs in `scratch`: `KEYS`, and `t̂₀` and `Â` if the key has rows. -/
def Slots (p : Params) (kf : KeyForm) (kl : Nat) (s₀ s : State) : Prop :=
  Ctx (YE p kl) s₀ s ∧ keysWord s.mem (eScr s₀) = kv p kf s₀ ∧ (kv p kf s₀ = 0 ∨ KeysIn p s.mem (eScr s₀) (eSk p s₀))

/-- The call of the core, with `KEYS`, and `t̂₀` and `Â` if it is not 0, in `scratch`. -/
theorem core_piece {n : String} {f : Prog isa} (hv : Verified X86.target f (signCoreContract p X86.abi 96))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (hkl : p.skLen ≤ kl) (ps : VG.Proof.MlDsa.X86.Sign.PS p)
    {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p))) ht).isSome = true) :
    EP p kf kl (Slots p kf kl) (fun s₀ s' => Ctx (YE p kl) s₀ s' ∧ CoreDone p s₀ s') (callPR 4 n f (coreArgs p)) := by
  obtain hsk : 0 < p.skLen := by have := ps.hskLen; omega_using [this]
  obtain hsig : 0 < p.sigLen := by have := ps.hsigLen; rcases ps.hcLen with h | h | h <;> omega_using [this, h]
  obtain hscr : 0 < scrBytes p := by simp only [scrBytes, scratchWords]; omega_using []
  obtain ⟨o0, o1, o2, w3, w4⟩ := ye_ok hkl hsk hsig hscr
  obtain r3 := (Lay.okW_iff.mp w3).1
  obtain r4 := (Lay.okW_iff.mp w4).1
  refine callPR_pieceK (lk := lkE p kf) (K := 96) (coreArgs p) [⟨0, 0, p.skLen⟩, ⟨1, 0, 64⟩, ⟨2, 0, 32⟩]
    [⟨3, 0, p.sigLen⟩, ⟨4, 0, scrBytes p⟩] (fun _ _ h => h.1) hv hsp hst (by simp [coreArgs])
    (by simp [coreArgs]) (by simp [coreArgs, VG.Impl.MlDsa.X86.KeyGen.Arg.ok, o0, o1, o2, r3, r4]) (by simp [YE]) (by simp [YE])
    (by simp [o0, o1, o2]) (by simp [w3, w4]) tt (fun s₀ s hp h => h.1)
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, g₂, post⟩ => ?_)
  · obtain ⟨hc, hkw, hkv⟩ := ha
    obtain hsc : ∀ j < scrBytes p, e.mem (eScr s₀ + BitVec.ofNat 64 j) = s.mem (eScr s₀ + BitVec.ofNat 64 j) := by
      have := he.mem _ r4; rw [eScr_addr] at this; exact this
    obtain hskb : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.skLen⟩) p.skLen = eSk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o0)]; exact hc.roBytes hp o0 rfl
    obtain hkp : keysWord e.mem (eScr s₀) = 0 ∨ KeysIn p e.mem (eScr s₀) (bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.skLen⟩) p.skLen) := by
      rw [hskb, keysWord_congr hsc (by simp only [scrBytes, scratchWords, oKEYS]; omega_using []), hkw]
      rcases hkv with h0 | hk
      · exact .inl h0
      · exact .inr (keysIn_congr hsc ps hk)
    rw [← eScr_addr s₀ (scrBytes p)] at hkp
    obtain ⟨b₀, b₀', b₀'', b₀f⟩ := he.bufK hp (by simp [coreArgs]) o0 (K := 96) (by simp [YE])
    obtain ⟨b₁, b₁', b₁'', b₁f⟩ := he.bufK hp (by simp [coreArgs]) o1 (K := 96) (by simp [YE])
    obtain ⟨b₂, b₂', b₂'', b₂f⟩ := he.bufK hp (by simp [coreArgs]) o2 (K := 96) (by simp [YE])
    obtain ⟨b₃, b₃', b₃'', b₃f⟩ := he.bufK hp (by simp [coreArgs]) r3 (K := 96) (by simp [YE])
    obtain ⟨b₄, b₄', b₄'', b₄f⟩ := he.bufK hp (by simp [coreArgs]) r4 (K := 96) (by simp [YE])
    obtain ⟨x₁, x₂⟩ := he.selfK hp (by simp [coreArgs]) (K := 96) (by simp [YE])
    obtain ⟨en, hE⟩ := he.espNat hp (by simp [YE]) (by simp [coreArgs])
    obtain hE2 : 120 ≤ (E1 s₀).toNat := by
      rw [E1_nat s₀ hp.E0_big]; have := hp.sp; simp only [YE] at this; omega_using [this]
    obtain d03 := Buf.disj hp o0 r3 (by simp [Lay.sep, YE, Lay.awr])
    obtain d04 := Buf.disj hp o0 r4 (by simp [Lay.sep, YE, Lay.awr])
    obtain d13 := Buf.disj hp o1 r3 (by simp [Lay.sep, YE, Lay.awr])
    obtain d14 := Buf.disj hp o1 r4 (by simp [Lay.sep, YE, Lay.awr])
    obtain d23 := Buf.disj hp o2 r3 (by simp [Lay.sep, YE, Lay.awr])
    obtain d24 := Buf.disj hp o2 r4 (by simp [Lay.sep, YE, Lay.awr])
    obtain d34 := Buf.disj hp r3 r4 (by simp [Lay.sep, YE, Lay.awr])
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp [coreArgs])
    obtain a₁ := he.arg 1 (by simp [coreArgs])
    obtain a₂ := he.arg 2 (by simp [coreArgs])
    obtain a₃ := he.arg 3 (by simp [coreArgs])
    obtain a₄ := he.arg 4 (by simp [coreArgs])
    have aa := he.argAddr0
    generalize e = e' at *
    sig_pre [signCoreContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, a₂, a₃, a₄, aa, coreArgs, List.getElem_cons_zero,
      List.getElem_cons_succ, VG.Impl.MlDsa.X86.KeyGen.Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceMul, Buf.addr, Buf.rgn, wrR, below, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at *
    and_intros
    all_goals first | exact True.intro | with_reducible assumption | omega_arith
  · obtain ⟨esp, ags⟩ := call_pubs _ hq.1 (by simp [coreArgs, VG.Impl.MlDsa.X86.KeyGen.Arg.ok, o0, o1, o2, r3, r4]) he he'
    obtain ⟨hc, hkw, -⟩ := ha
    obtain ⟨hc', hkw', -⟩ := ha'
    obtain hsc : ∀ j < scrBytes p, e.mem (eScr s₀ + BitVec.ofNat 64 j) = s.mem (eScr s₀ + BitVec.ofNat 64 j) := by
      have := he.mem _ r4; rw [eScr_addr] at this; exact this
    obtain hsc' : ∀ j < scrBytes p, e'.mem (eScr s₀' + BitVec.ofNat 64 j) = s'.mem (eScr s₀' + BitVec.ofNat 64 j) := by
      have := he'.mem _ r4; rw [eScr_addr] at this; exact this
    obtain hkL : oKEYS + 4 ≤ scrBytes p := by simp only [scrBytes, scratchWords, oKEYS]; omega_using []
    obtain k₁ : keysWord e.mem (eScr s₀) = kv p kf s₀ := by rw [keysWord_congr hsc hkL, hkw]
    obtain k₂ : keysWord e'.mem (eScr s₀') = kv p kf s₀ := by rw [keysWord_congr hsc' hkL, hkw', kv, ← rowsB_eq hq.1.2.2]
    obtain l₁ : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.skLen⟩) p.skLen = eSk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o0)]; exact hc.roBytes hp o0 rfl
    obtain l₂ : bytesAt e.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64 = eMu s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o1)]; exact hc.roBytes hp o1 rfl
    obtain l₃ : bytesAt e.mem (Buf.addr s₀ ⟨2, 0, 32⟩) 32 = eRnd s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o2)]; exact hc.roBytes hp o2 rfl
    obtain l₁' : bytesAt e'.mem (Buf.addr s₀' ⟨0, 0, p.skLen⟩) p.skLen = eSk p s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o0)]; exact hc'.roBytes hp' o0 rfl
    obtain l₂' : bytesAt e'.mem (Buf.addr s₀' ⟨1, 0, 64⟩) 64 = eMu s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o1)]; exact hc'.roBytes hp' o1 rfl
    obtain l₃' : bytesAt e'.mem (Buf.addr s₀' ⟨2, 0, 32⟩) 32 = eRnd s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o2)]; exact hc'.roBytes hp' o2 rfl
    rw [← eScr_addr s₀ (scrBytes p)] at k₁
    rw [← eScr_addr s₀' (scrBytes p)] at k₂
    obtain a₀ := he.arg 0 (by simp [coreArgs])
    obtain a₁ := he.arg 1 (by simp [coreArgs])
    obtain a₂ := he.arg 2 (by simp [coreArgs])
    obtain a₄ := he.arg 4 (by simp [coreArgs])
    obtain a₀' := he'.arg 0 (by simp [coreArgs])
    obtain a₁' := he'.arg 1 (by simp [coreArgs])
    obtain a₂' := he'.arg 2 (by simp [coreArgs])
    obtain a₄' := he'.arg 4 (by simp [coreArgs])
    have hl := hq.2
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [signCoreContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, a₀, a₁, a₂, a₄, a₀', a₁', a₂', a₄', coreArgs, List.getElem_cons_zero,
      List.getElem_cons_succ, VG.Impl.MlDsa.X86.KeyGen.Arg.val, Buf.addr] at *
    refine ⟨esp, ?_, hq.1.ptr o0, hq.1.ptr o1, hq.1.ptr o2, ags 3 (by simp), hq.1.ptr r4⟩
    simp only [k₁, k₂, l₁, l₂, l₃, l₁', l₂', l₃', hl]
  · obtain ⟨hc, -, -⟩ := ha
    obtain l₁ : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.skLen⟩) p.skLen = eSk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o0)]; exact hc.roBytes hp o0 rfl
    obtain l₂ : bytesAt e.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64 = eMu s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o1)]; exact hc.roBytes hp o1 rfl
    obtain l₃ : bytesAt e.mem (Buf.addr s₀ ⟨2, 0, 32⟩) 32 = eRnd s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o2)]; exact hc.roBytes hp o2 rfl
    obtain a₀ := he.arg 0 (by simp [coreArgs])
    obtain a₁ := he.arg 1 (by simp [coreArgs])
    obtain a₂ := he.arg 2 (by simp [coreArgs])
    obtain a₃ := he.arg 3 (by simp [coreArgs])
    generalize e = e' at *
    sig_post [signCoreContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, a₂, a₃, coreArgs, List.getElem_cons_zero, List.getElem_cons_succ,
      VG.Impl.MlDsa.X86.KeyGen.Arg.val, g₂, sw_app, Buf.addr] at post l₁ l₂ l₃
    obtain kS : bytesAt s'.mem ((Buf.ptr s₀ (bSig 0 p.sigLen)).setWidth 64) p.sigLen =
        bytesAt s₂.mem ((Buf.ptr s₀ (bSig 0 p.sigLen)).setWidth 64) p.sigLen :=
      Proof.MlKem.bytesAt_congr (lostK hp h' (by simp [coreArgs]) (by simp [YE]) m₂ r3)
    rw [← kS] at post
    refine ⟨h', ?_⟩
    unfold CoreDone
    simp only [Buf.addr]
    rw [← l₁, ← l₂, ← l₃]
    exact post

/-! ## `KEYS`, and the rows of a matrix key -/

theorem keys_st {kl : Nat} {s₀ : State} (hp : TPre (YE p kl) s₀) {m : Mem}
    (v : Nat) : keysWord (m.writeW (Buf.addr s₀ ⟨4, oKEYS, 4⟩) (BitVec.ofNat 32 v)) (eScr s₀) = BitVec.ofNat 32 v := by
  obtain hok : (YE p kl).ok ⟨4, oKEYS, 4⟩ = true := by
    simp only [Lay.ok_iff, YE, Lay.n, Lay.alen, List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ, scrBytes, scratchWords, oKEYS]; omega_using []
  unfold keysWord
  rw [Buf.addr_eq hp hok]
  exact Mem.readW_writeW_self32 _ _ _

/-- A piece with a precondition `φ` on the initial state, which it keeps. -/
theorem piece_pure {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (φ : State → Prop) (h : Piece Pre Pub A B c) :
    Piece Pre Pub (fun s₀ s => A s₀ s ∧ φ s₀) (fun s₀ s => B s₀ s ∧ φ s₀) c where
  wp s₀ s hp ha := (h.wp s₀ s hp ha.1).mono fun _ hb => ⟨hb, ha.2⟩
  ct s₀ s₀' hp hp' hq := (h.ct s₀ s₀' hp hp' hq).mono (fun _ _ ⟨a, a'⟩ => ⟨a.1, a'.1⟩) fun _ _ h => h

/-- `KEYS` set to `v`, which is not 0 only if the slots hold `t̂₀` and `Â`. -/
theorem set_piece {A : State → State → Prop} (v : Nat) (ps : VG.Proof.MlDsa.X86.Sign.PS p) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esi]) (.block (st32 oKEYS v)) ht).isSome = true)
    (hA : ∀ s₀ s, TPre (YE p kl) s₀ → A s₀ s → Ctx (YE p kl) s₀ s ∧ BitVec.ofNat 32 v = kv p kf s₀ ∧
      (kv p kf s₀ = 0 ∨ KeysIn p s.mem (eScr s₀) (eSk p s₀))) :
    Piece (TPre (YE p kl)) (TPub (YE p kl) (lkE p kf)) A (Slots p kf kl) (.block (st32 oKEYS v)) := by
  have hw : (YE p kl).okW ⟨(YE p kl).sc, oKEYS, 4⟩ = true := by
    simp only [Lay.okW_iff, Lay.ok_iff, YE, Lay.n, Lay.alen, Lay.awr, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, scrBytes, scratchWords, oKEYS]
    exact ⟨⟨by omega_using [], by omega_using [], by omega_using []⟩, trivial⟩
  refine st32_piece (Y := YE p kl) oKEYS v hw tt (fun s₀ s hp h => (hA s₀ s hp h).1) fun s₀ s s' hp h h' m => ?_
  obtain ⟨-, e, hk⟩ := hA s₀ s hp h
  refine ⟨h', by rw [m]; exact (keys_st hp v).trans e, hk.imp id fun hk => ?_⟩
  have hs : scrBytes p = 1024 * (p.k * p.ℓ + 4 * p.k + 3 * p.ℓ + 32) := (Nat.mul_comm _ _).trans ps.hscr
  have okS : ∀ j < 5 + 4 * p.k + 3 * p.ℓ + p.k * p.ℓ, (YE p kl).ok ⟨4, oP j, 1024⟩ = true := fun j hj => by
    simp only [Lay.ok_iff, YE, Lay.n, Lay.alen, List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ, hs, oP]; omega_using [hj]
  have fr : Frame (FR s₀ [⟨4, oKEYS, 4⟩] 0) s.mem s'.mem := by rw [m]; exact frW32 (Y := YE p kl)
  have kp : ∀ {j : Nat} {g : Poly}, j < 5 + 4 * p.k + 3 * p.ℓ + p.k * p.ℓ →
      Proof.MlDsa.PolyIs s.mem (eScr s₀ + BitVec.ofNat 64 (oP j)) g → Proof.MlDsa.PolyIs s'.mem (eScr s₀ + BitVec.ofNat 64 (oP j)) g := by
    intro j g hj h
    rw [← Buf.addr_eq hp (okS j hj)] at h ⊢
    refine keepPolyD hp (N := 0) (by simp [YE]) ?_ fr h
    simp only [Lay.apart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨okS j hj, (Lay.okW_iff.mp hw).1, VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inl ⟨rfl, .inr (by
      simp only [oKEYS, oP]; omega_using [])⟩)⟩
  obtain ⟨h0, A, hA⟩ := hk
  exact ⟨fun r hr => kp (by simp only [t0B]; omega_using [hr]) (h0 r hr), A, fun r hr s hs' => ⟨(hA r hr s hs').1,
    kp (by have := VG.Proof.MlDsa.X86.Sign.aIdx hr hs'; simp only [aBase]; omega_using [this]) (hA r hr s hs').2⟩⟩

/-- The rows before `r` copied. -/
def LI (p : Params) (r : Nat) (s₀ s : State) : Prop :=
  Ctx (YE p (matrixKeyBytes p p.skLen)) s₀ s ∧ ∀ j < r,
    bytesAt s.mem (Buf.addr s₀ (t0P p j)) 1024 = bytesAt s₀.mem (Buf.addr s₀ (rowT p j)) 1024 ∧
    bytesAt s.mem (Buf.addr s₀ (aRow p j)) (1024 * p.ℓ) = bytesAt s₀.mem (Buf.addr s₀ (rowA p j)) (1024 * p.ℓ)

theorem okA {i o l : Nat} (hi : i < 5) (hl : 0 < l) (h : o + l ≤ (YE p kl).alen i) :
    (YE p kl).ok ⟨i, o, l⟩ = true := Lay.ok_iff.mpr ⟨hi, hl, h⟩

theorem okS (ps : VG.Proof.MlDsa.X86.Sign.PS p) {o l : Nat} (hl : 0 < l)
    (h : o + l ≤ 1024 * (p.k * p.ℓ + 4 * p.k + 3 * p.ℓ + 32)) : (YE p kl).ok (sc o l) = true :=
  okA (by decide) hl (Nat.le_trans h (Nat.le_of_eq ((Nat.mul_comm _ _).trans ps.hscr).symm))

theorem apartS {o l o' l' : Nat} (h₁ : (YE p kl).ok (sc o l) = true) (h₂ : (YE p kl).ok (sc o' l') = true)
    (h : o + l ≤ o' ∨ o' + l' ≤ o) : (YE p kl).apart (sc o l) [sc o' l'] = true := by
  simp only [Lay.apart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h₁, h₂, VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inl ⟨rfl, h⟩)⟩

theorem rowT_ok {r : Nat} (hr : r < p.k) : (YE p (matrixKeyBytes p p.skLen)).ok (rowT p r) = true := by
  have := VG.Proof.MlDsa.MatrixKey.poly_le p p.skLen hr (i := 0) (by omega)
  exact okA (by decide) (by decide) (by simp only [YE, Lay.alen, List.getD_cons_zero]; omega_using [this])

theorem rowA_ok (hl : 4 ≤ p.ℓ) {r : Nat} (hr : r < p.k) : (YE p (matrixKeyBytes p p.skLen)).ok (rowA p r) = true := by
  have := VG.Proof.MlDsa.MatrixKey.poly_le p p.skLen hr (i := p.ℓ) (by omega)
  exact okA (by decide) (by omega_using [hl]) (by simp only [YE, Lay.alen, List.getD_cons_zero]; omega_using [this])

theorem row_le {r j : Nat} (h : r < j) : p.ℓ * r + p.ℓ ≤ p.ℓ * j := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h

theorem loadOne_piece (ps : VG.Proof.MlDsa.X86.Sign.PS p) {r : Nat} (hr : r < p.k) :
    Piece (TPre (YE p (matrixKeyBytes p p.skLen))) (TPub (YE p (matrixKeyBytes p p.skLen)) (lkE p kf))
      (LI p r) (LI p (r + 1)) (loadOne p r) := by
  have hl := ps.hl; have hk := ps.hk
  have kt : ∀ j < p.k, (YE p (matrixKeyBytes p p.skLen)).ok (t0P p j) = true := fun j hj =>
    okS ps (by decide) (by simp only [oP]; omega_using [hj])
  have rl : ∀ {j}, j < p.k → p.ℓ * j + p.ℓ ≤ p.k * p.ℓ := fun hj => by
    have := row_le (p := p) hj; rwa [Nat.mul_comm p.ℓ p.k] at this
  have kA : ∀ j < p.k, (YE p (matrixKeyBytes p p.skLen)).ok (aRow p j) = true := fun j hj =>
    okS ps (by omega_using [hl]) (by have := rl hj; simp only [oP]; omega_using [this])
  have e4 : 1024 * p.ℓ = 4 * (256 * p.ℓ) := by omega_using []
  unfold loadOne
  refine Piece.seq (B := fun s₀ s => LI p r s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ (t0P p r)) 1024 = bytesAt s₀.mem (Buf.addr s₀ (rowT p r)) 1024)
    (copyW_piece (Y := YE p (matrixKeyBytes p p.skLen)) 0 _ 4 _ 256 (by decide) (by decide)
      (by simp only [Bool.and_eq_true]
          exact ⟨⟨rowT_ok hr, Lay.okW_iff.mpr ⟨kt r hr, rfl⟩⟩, VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩)⟩)
      (h₁ := .block []) (by kernel_rfl) (by native_taint_decide) (fun _ _ _ h => h.1)
      fun s₀ s s' hp h h' fr cp => ⟨⟨h', fun j hj => ⟨?_, ?_⟩⟩, ?_⟩) ?_
  · exact (keepBytes hp (N := 0) (by simp [YE]) (apartS (kt j (by omega_using [hj, hr])) (kt r hr)
      (by simp only [oP]; omega_using [hj])) (fr1 fr)).trans (h.2 j hj).1
  · exact (keepBytes hp (N := 0) (by simp [YE]) (apartS (kA j (by omega_using [hj, hr])) (kt r hr)
      (by simp only [oP]; omega_using [hr])) (fr1 fr)).trans (h.2 j hj).2
  · exact cp.trans (h.1.roBytes hp (rowT_ok hr) rfl)
  have ra := rowA_ok hl.1 hr
  have ka := kA r hr
  refine (?_ : Piece _ _ _ _ (copyW 4
    ⟨0, matrixKeyRows p.skLen + 1024 * ((p.ℓ + 1) * r + 1), 1024 * p.ℓ⟩
    ⟨4, oP (5 + 4 * p.k + 3 * p.ℓ + p.ℓ * r), 1024 * p.ℓ⟩ (256 * p.ℓ)))
  have fin : ∀ s₀ s s' : State, TPre (YE p (matrixKeyBytes p p.skLen)) s₀ → LI p r s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ (t0P p r)) 1024 = bytesAt s₀.mem (Buf.addr s₀ (rowT p r)) 1024 →
      Ctx (YE p (matrixKeyBytes p p.skLen)) s₀ s' →
      Frame [Buf.rgn s₀ (aRow p r)] s.mem s'.mem →
      bytesAt s'.mem (Buf.addr s₀ (aRow p r)) (1024 * p.ℓ) =
        bytesAt s.mem (Buf.addr s₀ (rowA p r)) (1024 * p.ℓ) → LI p (r + 1) s₀ s' := by
    intro s₀ s s' hp h h' fr cp
    refine ⟨h', fun j hj => ⟨?_, ?_⟩⟩
    · refine (keepBytes hp (N := 0) (by simp [YE]) (apartS (kt j (by omega_using [hj, hr])) ka
        (by simp only [oP]; omega_using [hj, hr])) (fr1 fr)).trans ?_
      rcases (by omega_using [hj] : j < r ∨ j = r) with hj | rfl
      exacts [(h.1.2 j hj).1, h.2]
    · rcases (by omega_using [hj] : j < r ∨ j = r) with hj | rfl
      · exact (keepBytes hp (N := 0) (by simp [YE]) (apartS (kA j (by omega_using [hj, hr])) ka
          (by have := row_le (p := p) hj; simp only [oP]; omega_using [this])) (fr1 fr)).trans (h.1.2 j hj).2
      · exact cp.trans (h.1.1.roBytes hp ra rfl)
  simp only [rowA, aRow, e4] at ra ka fin ⊢
  exact copyW_piece (Y := YE p (matrixKeyBytes p p.skLen)) 0 _ 4 _ (256 * p.ℓ) (by omega_using [hl]) (by omega_using [hl])
    (by simp only [Bool.and_eq_true]
        exact ⟨⟨ra, Lay.okW_iff.mpr ⟨ka, rfl⟩⟩, VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩)⟩)
    (h₁ := .block []) (by kernel_rfl) (by native_taint_decide) (fun _ _ _ h => h.1.1) fin

/-- The key on entry, of the form `kf`. -/
abbrev Holds (p : Params) (kf : KeyForm) (s₀ : State) : Prop :=
  VG.Proof.MlDsa.SecretHolds p kf s₀.mem ((arg s₀ 0).setWidth 64)

theorem eaddr0 (s₀ : State) (i l : Nat) : Buf.addr s₀ ⟨i, 0, l⟩ = (arg s₀ i).setWidth 64 := by
  simp only [Buf.addr, Buf.ptr, BitVec.add_zero]

/-- The rows of a matrix key that has them, copied, are what the core needs. -/
theorem keysIn_of (ps : VG.Proof.MlDsa.X86.Sign.PS p) {s₀ s : State} (hp : TPre (YE p (matrixKeyBytes p p.skLen)) s₀)
    (h : LI p p.k s₀ s) (hk : Holds p .matrix s₀) (hf : rowsB p .matrix s₀ = true) :
    KeysIn p s.mem (eScr s₀) (eSk p s₀) := by
  have hl := ps.hl
  obtain ⟨A, hA, hM⟩ := VG.Proof.MlDsa.MatrixKey.rows_of (hk.rows (bne_iff_ne.mp hf))
  have ek : bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.skLen = eSk p s₀ := by simp only [eSk, eaddr0]
  rw [ek] at hA hM
  refine ⟨fun j hj => ?_, A, fun r hr s' hs => ⟨hA r hr s' hs, ?_⟩⟩
  · have o : (YE p (matrixKeyBytes p p.skLen)).ok (t0P p j) = true := okS ps (by decide) (by simp only [oP]; omega_using [hj])
    have e := h.2 j hj
    rw [Buf.addr_eq hp o] at e
    refine Proof.MlDsa.Sign.polyIs_of_bytes e.1 ?_
    rw [Buf.addr_eq hp (rowT_ok hj), BitVec.ofNat_add, ← BitVec.add_assoc]
    exact (hM j hj).1
  · have e := (hM r hr).2 s' hs
    have rl : p.ℓ * r + p.ℓ ≤ p.k * p.ℓ := by have := row_le (p := p) hr; rwa [Nat.mul_comm p.ℓ p.k] at this
    have o : (YE p (matrixKeyBytes p p.skLen)).ok (aRow p r) = true :=
      okS ps (by omega_using [hl]) (by simp only [oP]; omega_using [rl])
    have c := (h.2 r hr).2
    rw [Buf.addr_eq hp o] at c
    rw [show oP (aBase p + (p.ℓ * r + s')) = oP (5 + 4 * p.k + 3 * p.ℓ + p.ℓ * r) + 1024 * s' by
      simp only [oP, aBase]; omega_using [], BitVec.ofNat_add, ← BitVec.add_assoc]
    refine VG.Proof.MlDsa.Prepare.polyIs_copy c (by omega_using [hs]) ?_
    rw [Buf.addr_eq hp (rowA_ok hl.1 hr), BitVec.add_assoc, ← BitVec.ofNat_add,
      show matrixKeyRows p.skLen + 1024 * ((p.ℓ + 1) * r + 1) + 1024 * s' =
        matrixKeyRows p.skLen + 1024 * ((p.ℓ + 1) * r + 1 + s') by omega_using [], BitVec.ofNat_add, ← BitVec.add_assoc]
    exact e

/-- `KEYS`, and `t̂₀` and `Â` if the key has rows. -/
theorem setKeys_piece (ps : VG.Proof.MlDsa.X86.Sign.PS p) (kf : KeyForm) :
    Piece (TPre (YE p (VG.Proof.MlDsa.keySize p p.skLen kf))) (TPub (YE p (VG.Proof.MlDsa.keySize p p.skLen kf)) (lkE p kf))
      (fun s₀ s => Ctx (YE p (VG.Proof.MlDsa.keySize p p.skLen kf)) s₀ s ∧ Holds p kf s₀)
      (Slots p kf (VG.Proof.MlDsa.keySize p p.skLen kf)) (setKeys p kf) := by
  cases kf with
  | encoded => exact set_piece 0 ps (ht := .block []) (by kernel_rfl) fun _ _ _ h => ⟨h.1, rfl, .inl rfl⟩
  | matrix =>
    refine Verify.ifFlag_piece (Y := YE p (matrixKeyBytes p p.skLen))
      (okA (by decide) (by decide) (by simp only [YE, Lay.alen, List.getD_cons_zero]; exact VG.Proof.MlDsa.MatrixKey.len_le p p.skLen)) rfl
      (h₁ := .block []) (by kernel_rfl) (h₂ := .block []) (by kernel_rfl) (fun _ _ _ h => h.1) (fun _ _ _ _ h h' _ => ⟨h', h.2⟩)
      (fun _ _ _ h => h.2.imp id And.left) (fun _ _ _ _ hq => rowsB_eq hq.2.2)
      (Piece.seq (B := fun s₀ s => LI p p.k s₀ s ∧ Holds p .matrix s₀ ∧ rowsB p .matrix s₀ = true)
        ((piece_pure (fun s₀ => Holds p .matrix s₀ ∧ rowsB p .matrix s₀ = true) ((seqR_piece (I := fun r => LI p r) p.k 0
          fun r _ hr => loadOne_piece ps (by omega_using [hr])).mono
            (fun _ _ _ h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩) fun _ _ _ h => by simpa using h)).mono
          (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩) fun _ _ _ h => h)
        (set_piece 1 ps (ht := .block []) (by kernel_rfl) fun s₀ s hp h =>
          ⟨h.1.1, by rw [kv, h.2.2]; rfl, .inr (keysIn_of ps hp h.1 h.2.1 h.2.2)⟩))
      (set_piece 0 ps (ht := .block []) (by kernel_rfl) fun s₀ s hp h => by
        have e : rowsB p .matrix s₀ = false := h.2
        exact ⟨h.1.1, by rw [kv, e]; rfl, .inl (by rw [kv, e]; rfl)⟩)

/-- The body, with a key of the form `kf`. -/
theorem entry_piece {n : String} {f : Prog isa} (hv : Verified X86.target f (signCoreContract p X86.abi 96))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (ps : VG.Proof.MlDsa.X86.Sign.PS p) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p))) ht).isSome = true)
    (kf : KeyForm) :
    EP p kf (VG.Proof.MlDsa.keySize p p.skLen kf) (fun s₀ s => s = P0 s₀ ∧ Holds p kf s₀)
      (fun s₀ s' => Ctx (YE p (VG.Proof.MlDsa.keySize p p.skLen kf)) s₀ s' ∧ CoreDone p s₀ s') (entryBody p kf n f) := by
  unfold entryBody
  exact (piece_pure (Holds p kf) (liftE (ldsc_piece (Y := YE p (VG.Proof.MlDsa.keySize p p.skLen kf)) (ht := .block [])
    (by kernel_rfl)))).seq ((liftE (setKeys_piece ps kf)).seq (core_piece hv hsp hst (VG.Proof.MlDsa.len_le_size p p.skLen kf) ps tt))

/-! ## The contracts -/

theorem ye_n (p : Params) (kl : Nat) : (YE p kl).n = 5 := rfl

set_option linter.unusedSimpArgs false in
theorem ePre_of {s₀ : State} (h : (signContract p X86.abi 136).pre s₀) : TPre (YE p p.skLen) s₀ := by
  sig_pre [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, d03, d04, d0g, d13, d14, d1g, d23, d24, d2g, d34, d3g, d4g, r0, r1, r2, r3, r4, rg,
    s0, s1, s2, s3, s4, sg, f0, f1, f2, f3, f4⟩ := h
  obtain hs : (⟨(E0 s₀).setWidth 64 - 136#64, 136⟩ : Region) = below (E0 s₀) 136 := by
    simp only [below]; rw [VG.X86.Taint.sub_setWidth (by omega)]
  rw [hs] at s0 s1 s2 s3 s4 sg
  obtain c5 : ∀ i, i < (YE p p.skLen).n → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := fun i hi => by
    rw [ye_n] at hi; omega_using [hi]
  obtain aw : ∀ i, (YE p p.skLen).awr i = (i == 3 || i == 4) := fun i => by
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
    TPre (YE p (matrixKeyBytes p p.skLen)) s₀ ∧ Holds p .matrix s₀ := by
  sig_pre [matrixSignContract, matrixSignSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, d03, d04, d0g, d13, d14, d1g, d23, d24, d2g, d34, d3g, d4g, r0, r1, r2, r3, r4, rg,
    s0, s1, s2, s3, s4, sg, f0, f1, f2, f3, f4, kp⟩ := h
  obtain hs : (⟨(E0 s₀).setWidth 64 - 136#64, 136⟩ : Region) = below (E0 s₀) 136 := by
    simp only [below]; rw [VG.X86.Taint.sub_setWidth (by omega)]
  rw [hs] at s0 s1 s2 s3 s4 sg
  obtain c5 : ∀ i, i < (YE p (matrixKeyBytes p p.skLen)).n → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := fun i hi => by
    rw [ye_n] at hi; omega_using [hi]
  obtain aw : ∀ i, (YE p (matrixKeyBytes p p.skLen)).awr i = (i == 3 || i == 4) := fun i => by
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

theorem copyW_nosp (S : Nat) (a b : Buf) (w : Nat) : NoSp (copyW S a b w) :=
  NoSp.of_all (by unfold copyW ptrTo; split <;> split <;> rfl)

/-- The body of the entries never writes `esp`, if the core does not. -/
theorem entryBody_nosp (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) (kf : KeyForm) :
    NoSp (entryBody p kf n f) := by
  refine NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq ?_ (NoSp.callPR hsp))
  cases kf with
  | encoded => exact NoSp.of_all (by kernel_rfl)
  | matrix =>
    exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.of_all (by rfl)) (VG.Proof.MlDsa.X86.Verify.NoSp.ite
      (NoSp.seq (NoSp.seqR (fun _ => NoSp.seq (copyW_nosp _ _ _ _) (copyW_nosp _ _ _ _)) _ _) (NoSp.of_all (by kernel_rfl)))
      (NoSp.of_all (by kernel_rfl))))

/-- `vg_mldsa*_sign` never writes `esp`, if its core does not. -/
theorem signEntry_nosp (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) : NoSp (signEntry p n f) :=
  NoSp.leaf (entryBody_nosp p hsp .encoded)

/-- `vg_mldsa*_sign_prepared_matrix` never writes `esp`, if its core does not. -/
theorem signPrepared_nosp (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) : NoSp (signPrepared p n f) :=
  NoSp.leaf (entryBody_nosp p hsp .matrix)

/-- The two functions, leaves around `entry_piece`. -/
theorem entry_leaf {n : String} {f : Prog isa} (hv : Verified X86.target f (signCoreContract p X86.abi 96))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (ps : VG.Proof.MlDsa.X86.Sign.PS p) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p))) ht).isSome = true)
    (kf : KeyForm) :
    Piece (fun s => TPre (YE p (VG.Proof.MlDsa.keySize p p.skLen kf)) s ∧ Holds p kf s)
      (EPub p kf (VG.Proof.MlDsa.keySize p p.skLen kf))
      (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (CoreDone p s₀) s₀ s') (leaf (entryBody p kf n f)) := by
  have h := entry_piece hv hsp hst ps tt kf (n := n)
  have hb : Piece (fun s => TPre (YE p (VG.Proof.MlDsa.keySize p p.skLen kf)) s ∧ Holds p kf s)
      (EPub p kf (VG.Proof.MlDsa.keySize p p.skLen kf)) (fun s₀ s => s = P0 s₀)
      (fun s₀ s' => Ctx (YE p (VG.Proof.MlDsa.keySize p p.skLen kf)) s₀ s' ∧ CoreDone p s₀ s') (entryBody p kf n f) :=
    { wp := fun s₀ s h₀ ha => h.wp s₀ s h₀.1 ⟨ha, h₀.2⟩
      ct := fun s₀ s₀' h₀ h₀' hq => (h.ct s₀ s₀' h₀.1 h₀'.1 hq).mono
        (fun _ _ ⟨a, a'⟩ => ⟨⟨a, h₀.2⟩, ⟨a', h₀'.2⟩⟩) fun _ _ h => h }
  exact Piece.leaf (W (YE p (VG.Proof.MlDsa.keySize p p.skLen kf))) (entryBody_nosp p hsp kf)
    (fun _ hp => ⟨hp.1.E0_big, by have := hp.1.sp'; omega_using [this]⟩)
    (fun _ hp => hp.1.hW) (fun _ _ _ _ hq => hq.1.1) (hb.mono (fun _ _ _ h => h)
      fun _ _ _ h => ⟨⟨h.1.frame, h.1.esp, h.1.rd, h.1.wr⟩, h.2⟩)

/-- Memory with the arguments `0`, `0x2000`, `0x3000`, `0x8000` and `0x10000` at `0x5004`. -/
def satMem : Mem := fun a =>
  if a = 0x5009 then 0x20 else if a = 0x500d then 0x30 else if a = 0x5011 then 0x80 else if a = 0x5016 then 1 else 0

theorem entry_sat (h3 : VG.Proof.MlDsa.X86.Sign.Ok3 p) : ∃ s, (signContract p X86.abi 136).pre s := by
  rcases h3 with rfl | rfl | rfl
  · refine ⟨satState satMem [⟨0, 2560⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩] [⟨0x8000, 2420⟩, ⟨0x10000, 77824⟩, ⟨0x5004, 20⟩], ?_⟩
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  · refine ⟨satState satMem [⟨0, 4032⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩] [⟨0x8000, 3309⟩, ⟨0x10000, 103424⟩, ⟨0x5004, 20⟩], ?_⟩
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  · refine ⟨satState satMem [⟨0, 4896⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩] [⟨0x8000, 4627⟩, ⟨0x10000, 144384⟩, ⟨0x5004, 20⟩], ?_⟩
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]

/-- `vg_mldsa{44,65,87}_sign`, calling a core verified against `signCoreContract`,
is verified against `signContract`. -/
theorem entry_verified {n : String} {f : Prog isa} (h3 : VG.Proof.MlDsa.X86.Sign.Ok3 p)
    (hv : Verified X86.target f (signCoreContract p X86.abi 96))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p))) ht).isSome = true) :
    Verified X86.target (signEntry p n f) (signContract p X86.abi 136) := by
  obtain ps := VG.Proof.MlDsa.X86.Sign.PS.of h3
  refine Piece.verified (((entry_leaf hv hsp hst ps tt .encoded).pre_mono (fun _ h => ⟨ePre_of h, trivial⟩)
    fun _ _ _ _ h => ePub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) (entry_sat h3)
  obtain ⟨habi, -, -, s, hd, hm, hax⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  obtain hsk : 0 < p.skLen := by have := ps.hskLen; omega_using [this]
  obtain hsig : 0 < p.sigLen := by have := ps.hsigLen; rcases ps.hcLen with h | h | h <;> omega_using [this, h]
  obtain hscr : 0 < scrBytes p := by simp only [scrBytes, scratchWords]; omega_using []
  rw [sw_app, hax, argKeep (ePre_of h₀) hm (k := 3) (l := p.sigLen)
    (Lay.okW_iff.mp (ye_ok (Nat.le_refl _) hsk hsig hscr).2.2.2.1).1]
  unfold CoreDone at hd
  simp only [eSk, eMu, eRnd, eaddr0] at hd
  exact hd

/-- `satMem` with the key at `0x200000`, where it is zeros. -/
def satMemM : Mem := fun a => if a = 0x5006 then 0x20 else satMem a

theorem satMemM_zero {a : Addr} (h : 0x6000 ≤ a.toNat) : satMemM a = 0 := by
  have hn : ∀ b : Addr, b.toNat < 0x6000 → a ≠ b := fun b hb e => by rw [e] at h; omega_using [h, hb]
  simp only [satMemM, satMem, hn 0x5006 (by decide), hn 0x5009 (by decide), hn 0x500d (by decide),
    hn 0x5011 (by decide), hn 0x5016 (by decide), ↓reduceIte]

theorem satMemM_holds (hp : VG.Proof.MlDsa.X86.Sign.Ok3 p) : MatrixSecretKey p satMemM 0x200000 := by
  have hl : matrixKeyBytes p p.skLen < 2 ^ 20 := by rcases hp with rfl | rfl | rfl <;> decide
  refine VG.Proof.MlDsa.SecretHolds.congr (k := .matrix) (m := fun _ => 0) (Proof.MlKem.bytesAt_congr fun i hi =>
    satMemM_zero ?_) (.inl (VG.Proof.MlDsa.keyFlag_zero _ _))
  have hi : i < matrixKeyBytes p p.skLen := hi
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega_using [hi, hl]

theorem prepared_sat (hp : VG.Proof.MlDsa.X86.Sign.Ok3 p) : ∃ s, (matrixSignContract p X86.abi 136).pre s := by
  refine ⟨satState satMemM [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩]
    [⟨0x8000, p.sigLen⟩, ⟨0x10000, scratchWords p * 8⟩, ⟨0x5004, 20⟩], ?_⟩
  have hk := satMemM_holds hp
  have a0 : ∀ τ : State, τ.mem = satMemM → τ.gpr .esp = 0x5000 →
      arg τ 0 = 0x200000 ∧ arg τ 1 = 0x2000 ∧ arg τ 2 = 0x3000 ∧ arg τ 3 = 0x8000 ∧ arg τ 4 = 0x10000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl
  obtain ⟨b0, b1, b2, b3, b4⟩ := a0 (satState satMemM [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩]
    [⟨0x8000, p.sigLen⟩, ⟨0x10000, scratchWords p * 8⟩, ⟨0x5004, 20⟩]) rfl rfl
  have ag : argAddr (satState satMemM [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩]
    [⟨0x8000, p.sigLen⟩, ⟨0x10000, scratchWords p * 8⟩, ⟨0x5004, 20⟩]) 0 = 0x5004 := rfl
  sig_pre [matrixSignContract, matrixSignSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  simp only [b0, b1, b2, b3, b4, ag]
  rcases hp with rfl | rfl | rfl
  all_goals
    and_intros
    all_goals first
      | exact hk
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel

/-- `vg_mldsa{44,65,87}_sign_prepared_matrix`, calling a core verified against `signCoreContract`,
is verified against `matrixSignContract`. -/
theorem prepared_verified {n : String} {f : Prog isa} (h3 : VG.Proof.MlDsa.X86.Sign.Ok3 p)
    (hv : Verified X86.target f (signCoreContract p X86.abi 96))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 4 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p))) ht).isSome = true) :
    Verified X86.target (signPrepared p n f) (matrixSignContract p X86.abi 136) := by
  obtain ps := VG.Proof.MlDsa.X86.Sign.PS.of h3
  refine Piece.verified (((entry_leaf hv hsp hst ps tt .matrix).pre_mono (fun _ h => mPre_of h)
    fun _ _ _ _ h => mPub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) (prepared_sat h3)
  obtain ⟨habi, -, -, s, hd, hm, hax⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [matrixSignContract, matrixSignSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  obtain hsk : 0 < p.skLen := by have := ps.hskLen; omega_using [this]
  obtain hsig : 0 < p.sigLen := by have := ps.hsigLen; rcases ps.hcLen with h | h | h <;> omega_using [this, h]
  obtain hscr : 0 < scrBytes p := by simp only [scrBytes, scratchWords]; omega_using []
  rw [sw_app, hax, argKeep (mPre_of h₀).1 hm (k := 3) (l := p.sigLen)
    (Lay.okW_iff.mp (ye_ok (VG.Proof.MlDsa.len_le_size p p.skLen .matrix) hsk hsig hscr).2.2.2.1).1]
  unfold CoreDone at hd
  simp only [eSk, eMu, eRnd, eaddr0] at hd
  exact hd

end

end VG.Proof.MlDsa.X86.SignEntry
