module

public import VerifiedGarbage.Proof.MlDsa.KeyForm
public import VerifiedGarbage.Impl.MlDsa.X86.Verify.Entry
public import VerifiedGarbage.Proof.MlDsa.X86.Verify.Verified
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Local
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.Prepare
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Call
import VerifiedGarbage.Impl.MlKem.X86.Basic
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.X86.Taint
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.NoSp
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
import VerifiedGarbage.Proof.MlDsa.X86.Sign.Params
import VerifiedGarbage.Proof.MlKem.X86.TopKem
import VerifiedGarbage.Proof.MlKem.X86.TopLocal
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Call
meta import VerifiedGarbage.Impl.MlDsa.X86.Verify.Entry
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData
meta import VerifiedGarbage.Proof.MlKem.X86.TopKem
meta import VerifiedGarbage.Proof.MlKem.X86.TopLocal

/-!
# ML-DSA verification on x86 (32-bit): the entries

`vg_mldsa*_verify` and `vg_mldsa*_verify_prepared_matrix`
(`Impl/MlDsa/X86/Verify/Entry.lean`) call the core (`verifyCoreContract`)
with `t̂₁`, and maybe `Â`, in `scratch` (`core_piece`): the first computes
`t̂₁` (`direct_piece`), the second copies both from the rows of its matrix
key, if it has rows (`load_piece`). They are proven as the other top-level
functions on x86, in a layout of their own (`YVE`: the key, of `kl` bytes,
`mu`, `sig`, `scratch` and 136 bytes of stack), with runs related by the
pointers and what verification may leak (`lkE`: whether the key has rows, and
the inputs); then `entry_verified` and `prepared_verified` are their contracts.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.VerifyEntry

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Impl.MlDsa.X86.KeyGen (setArgs callP callPR seqR)
open VG.Impl.MlDsa (KeyForm)
open VG.Proof.MlDsa.X86.Verify (verifyCoreContract verifyCoreSig T1In AIn keysAt vPk vMu vSig lkV VFacts vfacts
  PrimsOk flagB)
open VG.Proof.MlDsa (PolyIs)
open VG.Proof.MlDsa.Verify (t1Hat vT1)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- A piece with a precondition `φ` on the initial state, which it keeps. -/
theorem piece_pureV {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (φ : State → Prop) (h : Piece Pre Pub A B c) :
    Piece Pre Pub (fun s₀ s => A s₀ s ∧ φ s₀) (fun s₀ s => B s₀ s ∧ φ s₀) c where
  wp s₀ s hp ha := (h.wp s₀ s hp ha.1).mono fun _ hb => ⟨hb, ha.2⟩
  ct s₀ s₀' hp hp' hq := (h.ct s₀ s₀' hp hp' hq).mono (fun _ _ ⟨a, a'⟩ => ⟨a.1, a'.1⟩) fun _ _ h => h

/-- The entries' layout, for a key of `kl` bytes. -/
def YVE (p : Params) (kl : Nat) : Lay :=
  ⟨[(kl, false), (64, false), (p.sigLen, false), (scratchWords p * 8, true)], 3, 136⟩

/-- Whether the key, of the form `kf`, has rows. -/
def rowsB (p : Params) (kf : KeyForm) (s₀ : State) : Bool :=
  Proof.MlDsa.keyFlag p.pkLen kf s₀.mem ((arg s₀ 0).setWidth 64) != 0

/-- What the entries may leak. -/
def lkE (p : Params) (kf : KeyForm) (s₀ : State) : List Byte := (if rowsB p kf s₀ then 1 else 0) :: lkV p s₀

/-- The pieces of the entries. -/
abbrev VE (p : Params) (kf : KeyForm) (kl : Nat) := Piece (TPre (YVE p kl)) (TPub (YVE p kl) (lkE p kf))

/-- The result of verification of the inputs on entry, in `eax`. -/
def VDone (p : Params) (s₀ s : State) : Prop :=
  let v := fun b => verifyMu p b (vPk p s₀) (vMu s₀) (vSig p s₀)
  (s.gpr .eax = 1 ∧ ∃ b, v b = some true) ∨ (s.gpr .eax = 0 ∧ v minBounds ≠ some true)

section
variable {p : Params} {kf : KeyForm} {kl : Nat} {A : State → State → Prop}

theorem yve_n (p : Params) (kl : Nat) : (YVE p kl).n = 4 := rfl

theorem okA {i o l : Nat} (hi : i < 4) (hl : 0 < l) (h : o + l ≤ (YVE p kl).alen i) :
    (YVE p kl).ok ⟨i, o, l⟩ = true := Lay.ok_iff.mpr ⟨hi, hl, h⟩

theorem okWS {o l : Nat} (hl : 0 < l) (h : o + l ≤ scratchWords p * 8) :
    (YVE p kl).okW ⟨3, o, l⟩ = true := Lay.okW_iff.mpr ⟨okA (by decide) hl h, rfl⟩

/-- Bytes of a region at `x + o`, from those of a region at `x` around it. -/
theorem off_congr {m m' : Mem} {x : Addr} {L : Nat} (h : ∀ j < L, m' (x + BitVec.ofNat 64 j) = m (x + BitVec.ofNat 64 j))
    {o len : Nat} (ho : o + len ≤ L) : ∀ i < len, m' (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      m (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega_using [ho, hi])

/-- `t̂₁` in the slots of `scratch` that the core takes it from. -/
abbrev T1At (p : Params) (s₀ : State) (m : Mem) : Prop :=
  ∀ r < p.k, PolyIs m (Buf.addr s₀ (sb (oT1 p) (1024 * p.k)) + BitVec.ofNat 64 (1024 * r)) (t1Hat (vPk p s₀) r)

/-- `Â` in the slots of `scratch` that the core takes it from. -/
abbrev AAt (p : Params) (s₀ : State) (m : Mem) : Prop := ∃ A : Nat → Nat → Poly, ∀ r < p.k, ∀ s < p.ℓ,
  rejNTTPoly maxBounds.rejNTT (VG.Proof.MlDsa.Verify.aSeed (vPk p s₀) r s) = some (A r s) ∧
    PolyIs m (Buf.addr s₀ (sb 0 (oT1 p)) + BitVec.ofNat 64 (oP (20 + 8 * r + s))) (A r s)

/-- The call of the core, with `KEYS` the word `v`. -/
theorem core_piece {n : String} {f : Prog isa} (hv : Verified X86.target f (verifyCoreContract p X86.abi 96))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (hF : VFacts p) (hkl : p.pkLen ≤ kl)
    (v : Nat) {ht' : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p)))
      ht').isSome = true)
    (hA : ∀ s₀ s, TPre (YVE p kl) s₀ → A s₀ s → Ctx (YVE p kl) s₀ s ∧ T1At p s₀ s.mem ∧
      s.mem.readW (Buf.addr s₀ (sb 0 (oT1 p)) + BitVec.ofNat 64 oKEYS) 32 = BitVec.ofNat 32 v ∧
      (BitVec.ofNat 32 v = 0 ∨ AAt p s₀ s.mem)) :
    VE p kf kl A (fun s₀ s' => Ctx (YVE p kl) s₀ s' ∧ VDone p s₀ s') (callPR 3 n f (coreArgs p)) := by
  have hk := hF.k
  have hpk := hF.pk
  have hsig := hF.sig
  have hscr := hF.scr
  have hsw := hF.sw
  obtain o0 : (YVE p kl).ok ⟨0, 0, p.pkLen⟩ = true := okA (by decide) (by omega_using [hpk]) (by simp [YVE, Lay.alen]; omega_using [hkl])
  obtain o1 : (YVE p kl).ok ⟨1, 0, 64⟩ = true := okA (by decide) (by decide) (by simp [YVE, Lay.alen])
  obtain o2 : (YVE p kl).ok ⟨2, 0, p.sigLen⟩ = true := okA (by decide) (by have := hF.ct; omega_using [hk, hsig]) (by simp [YVE, Lay.alen])
  obtain w3 : (YVE p kl).okW ⟨3, 0, oT1 p⟩ = true := okWS (by simp only [oT1]; omega_using [hscr]) (by simp only [oT1]; omega_using [])
  obtain r3 := (Lay.okW_iff.mp w3).1
  obtain ⟨t, ht_⟩ : ∃ t, t = sb (oT1 p) (1024 * p.k) := ⟨_, rfl⟩
  have htl : t.len = 1024 * p.k := by rw [ht_]
  have ht : (YVE p kl).ok t = true := by
    rw [ht_]; exact (Lay.okW_iff.mp (okWS (by omega_using [hk]) (by simp only [oT1]; omega_using [hsw]))).1
  have hts : (YVE p kl).sep t ⟨3, 0, oT1 p⟩ = true := by
    rw [ht_]; exact VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inl ⟨rfl, .inr (Nat.le_of_eq (Nat.zero_add _))⟩)
  obtain ⟨as, has⟩ : ∃ as, as = coreArgs p := ⟨_, rfl⟩
  have coreE : coreArgs p = [.buf ⟨0, 0, p.pkLen⟩, .buf ⟨1, 0, 64⟩, .buf ⟨2, 0, p.sigLen⟩, .buf (sb 0 (oT1 p)), .buf t] := by
    rw [ht_]; rfl
  have t1at : ∀ s₀ m, T1At p s₀ m = ∀ r < p.k, PolyIs m (Buf.addr s₀ t + BitVec.ofNat 64 (1024 * r)) (t1Hat (vPk p s₀) r) :=
    fun _ _ => by rw [ht_]
  simp only [t1at] at hA
  have hoT : 8192 + 1024 * (20 + 8 * p.k) ≤ oT1 p := hscr
  clear t1at has as
  rw [coreE] at tt ⊢
  clear coreE ht_
  refine callPR_pieceK (lk := lkE p kf) (K := 96) _ [⟨0, 0, p.pkLen⟩, ⟨1, 0, 64⟩, ⟨2, 0, p.sigLen⟩, t]
    [⟨3, 0, oT1 p⟩] (fun _ _ h => h) hv hsp hst (by simp)
    (by simp) (by simp [VG.Impl.MlDsa.X86.KeyGen.Arg.ok, o0, o1, o2, r3, ht])
    (by simp [YVE]) (by simp [YVE]) (by simp [o0, o1, o2, ht]) (by simp [w3]) tt
    (fun s₀ s hp h => (hA s₀ s hp h).1)
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, g₂, post⟩ => ?_)
  · obtain ⟨hc, ht1, hkw, hkA⟩ := hA s₀ s hp ha
    obtain hpkb : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen = vPk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o0)]; exact hc.roBytes hp o0 rfl
    obtain hkp : T1In p e.mem (Buf.addr s₀ t) (bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen) := by
      intro r hr
      rw [hpkb, PreparedKey.public_poly p _ hr]
      exact Proof.MlDsa.Verify.polyIs_congr (off_congr (he.mem _ ht) (by rw [htl]; omega_using [hr])) (ht1 r hr)
    obtain hai : AIn p e.mem (Buf.addr s₀ (sb 0 (oT1 p))) (bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen) := by
      rcases hkA with h | ⟨A, hA⟩
      · refine .inl (Eq.trans (Mem.readW_congr (off_congr (he.mem _ r3) ?_)) (hkw.trans h))
        simp only [oKEYS]; omega_using [hoT]
      · refine .inr ⟨A, fun r hr s hs => ⟨by rw [hpkb]; exact (hA r hr s hs).1, ?_⟩⟩
        refine Proof.MlDsa.Verify.polyIs_congr (off_congr (he.mem _ r3) ?_) (hA r hr s hs).2
        have := hF.l
        simp only [oP]; omega_using [hoT, hr, hs, this]
    obtain ⟨b₀, b₀', b₀'', b₀f⟩ := he.bufK hp (by simp) o0 (K := 96) (by simp [YVE])
    obtain ⟨b₁, b₁', b₁'', b₁f⟩ := he.bufK hp (by simp) o1 (K := 96) (by simp [YVE])
    obtain ⟨b₂, b₂', b₂'', b₂f⟩ := he.bufK hp (by simp) o2 (K := 96) (by simp [YVE])
    obtain ⟨b₃, b₃', b₃'', b₃f⟩ := he.bufK hp (by simp) r3 (K := 96) (by simp [YVE])
    obtain ⟨b₄, b₄', b₄'', b₄f⟩ := he.bufK hp (by simp) ht (K := 96) (by simp [YVE])
    obtain ⟨x₁, x₂⟩ := he.selfK hp (by simp) (K := 96) (by simp [YVE])
    obtain ⟨en, hE⟩ := he.espNat hp (by simp [YVE]) (by simp)
    obtain hE2 : 120 ≤ (E1 s₀).toNat := by
      rw [E1_nat s₀ hp.E0_big]; have := hp.sp; simp only [YVE] at this; omega_using [this]
    obtain d03 := Buf.disj hp o0 r3 (by simp [Lay.sep, YVE, Lay.awr])
    obtain d13 := Buf.disj hp o1 r3 (by simp [Lay.sep, YVE, Lay.awr])
    obtain d23 := Buf.disj hp o2 r3 (by simp [Lay.sep, YVE, Lay.awr])
    obtain dt3 := Buf.disj hp ht r3 hts
    have dt3' := dt3.symm
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    obtain a₄ := he.arg 4 (by simp)
    have aa := he.argAddr0
    obtain e3 : (scratchWords p - 128 * p.k) * 8 = oT1 p := by simp only [oT1]; omega_using []
    generalize e = e' at *
    sig_pre [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, a₂, a₃, a₄, aa, List.getElem_cons_zero,
      List.getElem_cons_succ, VG.Impl.MlDsa.X86.KeyGen.Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceMul, Buf.addr, Buf.rgn, wrR, below, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, e3, htl] at *
    and_intros
    all_goals first | exact True.intro | with_reducible assumption | omega_arith
  · obtain ⟨esp, ags⟩ := call_pubs _ hq (by simp [VG.Impl.MlDsa.X86.KeyGen.Arg.ok, o0, o1, o2, r3, ht]) he he'
    obtain ⟨hc, -, kw, -⟩ := hA s₀ s hp ha
    obtain ⟨hc', -, kw', -⟩ := hA s₀' s' hp' ha'
    obtain l₁ : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen = vPk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o0)]; exact hc.roBytes hp o0 rfl
    obtain l₂ : bytesAt e.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64 = vMu s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o1)]; exact hc.roBytes hp o1 rfl
    obtain l₃ : bytesAt e.mem (Buf.addr s₀ ⟨2, 0, p.sigLen⟩) p.sigLen = vSig p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o2)]; exact hc.roBytes hp o2 rfl
    obtain l₁' : bytesAt e'.mem (Buf.addr s₀' ⟨0, 0, p.pkLen⟩) p.pkLen = vPk p s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o0)]; exact hc'.roBytes hp' o0 rfl
    obtain l₂' : bytesAt e'.mem (Buf.addr s₀' ⟨1, 0, 64⟩) 64 = vMu s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o1)]; exact hc'.roBytes hp' o1 rfl
    obtain l₃' : bytesAt e'.mem (Buf.addr s₀' ⟨2, 0, p.sigLen⟩) p.sigLen = vSig p s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o2)]; exact hc'.roBytes hp' o2 rfl
    have hl := (List.cons.inj hq.2.2).2
    simp only [lkV] at hl
    have ks : ∀ {s₀ s e : State}, (∀ i < oT1 p, e.mem (Buf.addr s₀ (sb 0 (oT1 p)) + BitVec.ofNat 64 i) =
        s.mem (Buf.addr s₀ (sb 0 (oT1 p)) + BitVec.ofNat 64 i)) →
        s.mem.readW (Buf.addr s₀ (sb 0 (oT1 p)) + BitVec.ofNat 64 oKEYS) 32 = BitVec.ofNat 32 v →
        keysAt e.mem (Buf.addr s₀ (sb 0 (oT1 p))) = if BitVec.ofNat 32 v = 0 then 0 else 1 := fun h hw => by
      unfold keysAt
      rw [Mem.readW_congr (off_congr h (by simp only [oKEYS]; omega_using [hoT])), hw]
    have k₁ := ks (he.mem _ r3) kw
    have k₂ := ks (he'.mem _ r3) kw'
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    obtain a₃' := he'.arg 3 (by simp)
    obtain a₀' := he'.arg 0 (by simp)
    obtain a₁' := he'.arg 1 (by simp)
    obtain a₂' := he'.arg 2 (by simp)
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, a₀, a₁, a₂, a₃, a₀', a₁', a₂', a₃', List.getElem_cons_zero,
      List.getElem_cons_succ, VG.Impl.MlDsa.X86.KeyGen.Arg.val, Buf.addr] at *
    refine ⟨esp, ?_, hq.ptr o0, hq.ptr o1, hq.ptr o2, hq.ptr r3, ags 4 (by simp)⟩
    simp only [k₁, k₂, l₁, l₂, l₃, l₁', l₂', l₃']
    exact congrArg (fun l => leakBytes (_ :: l)) hl
  · obtain ⟨hc, -, kw, -⟩ := hA s₀ s hp ha
    obtain l₁ : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen = vPk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o0)]; exact hc.roBytes hp o0 rfl
    obtain l₂ : bytesAt e.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64 = vMu s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o1)]; exact hc.roBytes hp o1 rfl
    obtain l₃ : bytesAt e.mem (Buf.addr s₀ ⟨2, 0, p.sigLen⟩) p.sigLen = vSig p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o2)]; exact hc.roBytes hp o2 rfl
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    generalize e = e' at *
    sig_post [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, a₂, List.getElem_cons_zero, List.getElem_cons_succ,
      VG.Impl.MlDsa.X86.KeyGen.Arg.val, g₂, sw_app, Buf.addr] at post l₁ l₂ l₃
    refine ⟨h', ?_⟩
    unfold VDone
    rw [← l₁, ← l₂, ← l₃]
    exact post

/-! ## `t̂₁` computed -/

/-- `t̂₁` of the rows before `r`, in `scratch`. -/
def TI (p : Params) (kl r : Nat) (s₀ s : State) : Prop :=
  Ctx (YVE p kl) s₀ s ∧ ∀ j < r, PolyIs s.mem (Buf.addr s₀ (t1S p j)) (t1Hat (vPk p s₀) j)

theorem t1S_ok (hF : VFacts p) {j : Nat} (hj : j < p.k) : (YVE p kl).okW (t1S p j) = true := by
  obtain hk := hF.k; have hsw := hF.sw; have hscr := hF.scr
  exact okWS (by decide) (by simp only [oT1]; omega_using [hj, hsw])

theorem ws_ok (hF : VFacts p) : (YVE p kl).okW (sb 0 1024) = true := by
  obtain hk := hF.k; have hsw := hF.sw; have hscr := hF.scr
  exact okWS (by decide) (by omega_using [hsw])

/-- Row `r` of `t̂₁`. -/
theorem t1One_piece {P : Prims} (hP : PrimsOk P) (hF : VFacts p) (hkl : p.pkLen ≤ kl) {r : Nat} (hr : r < p.k) :
    VE p kf kl (TI p kl r) (TI p kl (r + 1)) (t1One p P r) := by
  obtain hk := hF.k; have hsw := hF.sw; have hscr := hF.scr; have hpk := hF.pk
  obtain ws := ws_ok hF
  obtain tr := t1S_ok hF hr
  obtain vo : (YVE p kl).ok ⟨0, 32 + 320 * r, 320⟩ = true :=
    okA (by decide) (by decide) (by simp only [YVE, Lay.alen, List.getD_cons_zero]; omega_using [hr, hpk, hkl])
  obtain vall : (YVE p kl).ok ⟨0, 0, p.pkLen⟩ = true :=
    okA (by decide) (by omega_using [hpk]) (by simp only [YVE, Lay.alen, List.getD_cons_zero]; omega_using [hkl])
  obtain sepT : ∀ j < p.k, j ≠ r → (YVE p kl).sep (t1S p j) (t1S p r) = true := fun j hj hne =>
    VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inl ⟨rfl, by simp only; omega_using [hne]⟩)
  obtain sepW : ∀ j < p.k, (YVE p kl).sep (t1S p j) (sb 0 1024) = true := fun j hj =>
    VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inl ⟨rfl, .inr (by simp only [oT1]; omega_using [hsw])⟩)
  unfold t1One
  refine Piece.seq (B := fun s₀ s => TI p kl r s₀ s ∧ PolyIs s.mem (Buf.addr s₀ (t1S p r))
      ((vT1 (vPk p s₀) r).map fun c => ofInt (c * 2 ^ d : Nat)))
    (Verify.t1_piece (Y := YVE p kl) hP.unpackT1 0 (32 + 320 * r) 3 (oT1 p + 1024 * r)
      (by simp only [Bool.and_eq_true]; exact ⟨⟨vo, tr⟩, VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩)⟩)
      (by simp [YVE]) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1)
      fun s₀ s s' hp h h' fr out => ⟨⟨h', fun j hj => keepPolyD hp (N := 80) (by simp [YVE])
        (by simp only [Lay.apart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
            exact ⟨(Lay.okW_iff.mp (t1S_ok hF (by omega_using [hr, hj]))).1, (Lay.okW_iff.mp tr).1, sepT j (by omega_using [hr, hj]) (by omega_using [hj])⟩)
        fr (h.2 j hj)⟩, ?_⟩) ?_
  · have e := bytes_sub hp s.mem (a := 0) (o := 0) (k := 32 + 320 * r) (c := 320) (L := p.pkLen) (by omega_using [hr, hpk]) vall
      (by rw [Nat.zero_add]; exact vo)
    rw [Nat.zero_add, h.1.roBytes hp vall rfl] at e
    rw [e] at out
    exact out
  refine inPlace_piece (Y := YVE p kl) hP.ntt 3 (oT1 p + 1024 * r) 3 0
    (by simp only [Bool.and_eq_true]; exact ⟨⟨tr, ws⟩, sepW r hr⟩) (by simp [YVE]) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ h => ⟨h.1.1, h.2.1⟩) fun s₀ s s' hp h h' fr out => ⟨h', fun j hj => ?_⟩
  rcases (by omega_using [hj] : j < r ∨ j = r) with hj' | rfl
  · exact keepPolyD hp (N := 80) (by simp [YVE])
      (by simp only [Lay.apart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
          exact ⟨(Lay.okW_iff.mp (t1S_ok hF (by omega_using [hr, hj]))).1, ⟨(Lay.okW_iff.mp tr).1, sepT j (by omega_using [hr, hj]) (by omega_using [hj'])⟩,
            (Lay.okW_iff.mp ws).1, sepW j (by omega_using [hr, hj])⟩) fr (h.1.2 j hj')
  · rw [h.2.2] at out; exact out

theorem okS' {o l : Nat} (hl : 0 < l) (h : o + l ≤ scratchWords p * 8) : (YVE p kl).ok (sb o l) = true :=
  (Lay.okW_iff.mp (okWS hl h)).1

/-- A buffer of `scratch` apart from another. -/
theorem apartS {o l o' l' : Nat} (h₁ : (YVE p kl).ok (sb o l) = true) (h₂ : (YVE p kl).ok (sb o' l') = true)
    (h : o + l ≤ o' ∨ o' + l' ≤ o) : (YVE p kl).apart (sb o l) [sb o' l'] = true := by
  simp only [Lay.apart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h₁, h₂, VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inl ⟨rfl, h⟩)⟩

/-- A buffer in another, by its address. -/
theorem sub_addr {s₀ : State} (hp : TPre (YVE p kl) s₀) {i o l o' l' : Nat} (h₁ : (YVE p kl).ok ⟨i, o, l⟩ = true)
    (h₂ : (YVE p kl).ok ⟨i, o + o', l'⟩ = true) :
    Buf.addr s₀ ⟨i, o + o', l'⟩ = Buf.addr s₀ ⟨i, o, l⟩ + BitVec.ofNat 64 o' := by
  rw [Buf.addr_eq hp h₁, Buf.addr_eq hp h₂, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- What the core needs, in the slots of `scratch`: `t̂₁`, and `Â` if `v` is not 0. -/
def Slots (p : Params) (kl v : Nat) (s₀ s : State) : Prop :=
  Ctx (YVE p kl) s₀ s ∧ (∀ j < p.k, PolyIs s.mem (Buf.addr s₀ (t1S p j)) (t1Hat (vPk p s₀) j)) ∧
    (v = 0 ∨ ∃ A : Nat → Nat → Poly, ∀ r < p.k, ∀ s' < p.ℓ,
      rejNTTPoly maxBounds.rejNTT (VG.Proof.MlDsa.Verify.aSeed (vPk p s₀) r s') = some (A r s') ∧
        PolyIs s.mem (Buf.addr s₀ (pA r s')) (A r s'))

/-- The core, with `KEYS` set to `v`. -/
theorem coreWith_piece {n : String} {f : Prog isa} (hv : Verified X86.target f (verifyCoreContract p X86.abi 96))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (hF : VFacts p) (hkl : p.pkLen ≤ kl) (v : Nat)
    {ht ht' : Taint.Hint VG.X86.Taint.T}
    (tt₀ : (VG.X86.taint.check (τr [.esi]) (.block [.mov .eax (.imm (BitVec.ofNat 32 v)), .store (at_ .esi oKEYS) .eax])
      ht).isSome = true)
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p)))
      ht').isSome = true) :
    VE p kf kl (Slots p kl v) (fun s₀ s' => Ctx (YVE p kl) s₀ s' ∧ VDone p s₀ s') (coreWith p n f v) := by
  obtain hk := hF.k; have hsw := hF.sw; have hl := hF.l
  have hoT : 8192 + 1024 * (20 + 8 * p.k) ≤ oT1 p := hF.scr
  have hoT' : oT1 p + 1024 * p.k ≤ scratchWords p * 8 := by simp only [oT1]; omega_using [hsw]
  have kw : (YVE p kl).ok (sb oKEYS 4) = true := okS' (by decide) (by simp only [oKEYS]; omega_using [hoT, hoT'])
  have ks : (YVE p kl).ok (sb 0 (oT1 p)) = true := okS' (by omega_using [hoT]) (by omega_using [hoT'])
  have kt : (YVE p kl).ok (sb (oT1 p) (1024 * p.k)) = true := okS' (by omega_using [hk]) (by omega_using [hoT'])
  have kA : ∀ r < p.k, ∀ s < p.ℓ, (YVE p kl).ok (pA r s) = true := fun r hr s hs =>
    okS' (by decide) (by simp only [oP]; omega_using [hoT, hoT', hr, hs, hl])
  unfold coreWith
  refine Piece.seq (B := fun s₀ s => Slots p kl v s₀ s ∧
      s.mem.readW (Buf.addr s₀ (sb oKEYS 4)) 32 = BitVec.ofNat 32 v)
    (st32_piece (Y := YVE p kl) oKEYS v (Lay.okW_iff.mpr ⟨kw, rfl⟩) tt₀ (fun _ _ _ h => h.1)
      fun s₀ s s' hp h h' m => ?_)
    (core_piece hv hsp hst hF hkl v tt fun s₀ s hp h => ?_)
  · have fr : Frame (FR s₀ [sb oKEYS 4] 0) s.mem s'.mem := by rw [m]; exact frW32 (Y := YVE p kl)
    refine ⟨⟨h', fun j hj => keepPolyD hp (N := 0) (by simp [YVE]) (apartS
        (okS' (by decide) (by omega_using [hj, hoT'])) kw (.inr (by simp only [oKEYS]; omega_using [hoT]))) fr (h.2.1 j hj),
      h.2.2.imp id fun ⟨A, hA⟩ => ⟨A, fun r hr s hs => ⟨(hA r hr s hs).1,
        keepPolyD hp (N := 0) (by simp [YVE]) (apartS (kA r hr s hs) kw
          (.inr (by simp only [oKEYS, oP]; omega_using []))) fr (hA r hr s hs).2⟩⟩⟩, ?_⟩
    rw [m]; exact Mem.readW_writeW_self32 _ _ _
  · obtain ⟨⟨hc, h1, hA⟩, hw⟩ := h
    refine ⟨hc, fun r hr => ?_, ?_, ?_⟩
    · rw [← sub_addr hp kt (o' := 1024 * r) (l' := 1024) (okS' (by decide) (by omega_using [hr, hoT']))]
      exact h1 r hr
    · rw [← sub_addr hp ks (o' := oKEYS) (l' := 4) (by rw [Nat.zero_add]; exact kw), Nat.zero_add]
      exact hw
    · refine hA.imp (fun e => by subst e; rfl) fun ⟨A, hA⟩ => ⟨A, fun r hr s hs => ⟨(hA r hr s hs).1, ?_⟩⟩
      rw [← sub_addr hp ks (o' := oP (20 + 8 * r + s)) (l' := 1024) (by rw [Nat.zero_add]; exact kA r hr s hs),
        Nat.zero_add]
      exact (hA r hr s hs).2

/-- `t̂₁` computed, and the core sampling `Â`. -/
theorem direct_piece {P : Prims} (hP : PrimsOk P) (hF : VFacts p) (hkl : p.pkLen ≤ kl) {n : String} {f : Prog isa}
    (hv : Verified X86.target f (verifyCoreContract p X86.abi 96)) (hsp : NoSp f) (hst : stackUse f ≤ 96)
    {ht' : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p)))
      ht').isSome = true) :
    VE p kf kl (Ctx (YVE p kl)) (fun s₀ s' => Ctx (YVE p kl) s₀ s' ∧ VDone p s₀ s') (direct p P n f) := by
  unfold direct
  refine Piece.seq (B := TI p kl p.k) ((seqR_piece (I := fun r => TI p kl r) p.k 0
    fun r _ hr => t1One_piece hP hF hkl (by omega_using [hr])).mono (fun _ _ _ h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩)
      fun _ _ _ h => by simpa using h) ?_
  exact (coreWith_piece hv hsp hst hF hkl 0 (ht := .block []) (by kernel_rfl) tt).mono
    (fun _ _ _ h => ⟨h.1, h.2, .inl rfl⟩) fun _ _ _ h => h

/-! ## `t̂₁` and `Â` from the rows of a matrix key -/

/-- The rows before `r` copied. -/
def LI (p : Params) (r : Nat) (s₀ s : State) : Prop :=
  Ctx (YVE p (matrixKeyBytes p p.pkLen)) s₀ s ∧ ∀ j < r,
    bytesAt s.mem (Buf.addr s₀ (t1S p j)) 1024 = bytesAt s₀.mem (Buf.addr s₀ (rowT p j)) 1024 ∧
    bytesAt s.mem (Buf.addr s₀ (sb (oP (20 + 8 * j)) (1024 * p.ℓ))) (1024 * p.ℓ) =
      bytesAt s₀.mem (Buf.addr s₀ (rowA p j)) (1024 * p.ℓ)

theorem rowT_ok {r : Nat} (hr : r < p.k) : (YVE p (matrixKeyBytes p p.pkLen)).ok (rowT p r) = true := by
  have := VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen hr (i := 0) (by omega)
  exact okA (by decide) (by decide) (by simp only [YVE, Lay.alen, List.getD_cons_zero]; omega_using [this])

theorem rowA_ok (hF : VFacts p) {r : Nat} (hr : r < p.k) : (YVE p (matrixKeyBytes p p.pkLen)).ok (rowA p r) = true := by
  have hl := hF.l
  have := VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen hr (i := p.ℓ) (by omega)
  exact okA (by decide) (by omega_using [hl]) (by simp only [YVE, Lay.alen, List.getD_cons_zero]; omega_using [this])

theorem loadOne_piece (hF : VFacts p) {r : Nat} (hr : r < p.k) :
    VE p kf (matrixKeyBytes p p.pkLen) (LI p r) (LI p (r + 1)) (loadOne p r) := by
  obtain hk := hF.k; have hsw := hF.sw; have hl := hF.l
  have hoT : 8192 + 1024 * (20 + 8 * p.k) ≤ oT1 p := hF.scr
  have hoT' : oT1 p + 1024 * p.k ≤ scratchWords p * 8 := by simp only [oT1]; omega_using [hsw]
  have kt : ∀ j < p.k, (YVE p (matrixKeyBytes p p.pkLen)).ok (t1S p j) = true := fun j hj =>
    okS' (by decide) (by omega_using [hj, hoT'])
  have kA : ∀ j < p.k, (YVE p (matrixKeyBytes p p.pkLen)).ok (sb (oP (20 + 8 * j)) (1024 * p.ℓ)) = true := fun j hj =>
    okS' (by omega_using [hl]) (by simp only [oP]; omega_using [hoT, hoT', hj, hl])
  have e4 : 1024 * p.ℓ = 4 * (256 * p.ℓ) := by omega_using []
  unfold loadOne
  refine Piece.seq (B := fun s₀ s => LI p r s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ (t1S p r)) 1024 = bytesAt s₀.mem (Buf.addr s₀ (rowT p r)) 1024)
    (copyW_piece (Y := YVE p (matrixKeyBytes p p.pkLen)) 0 _ 3 _ 256 (by decide) (by decide)
      (by simp only [Bool.and_eq_true]
          exact ⟨⟨rowT_ok hr, Lay.okW_iff.mpr ⟨kt r hr, rfl⟩⟩, VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩)⟩)
      (h₁ := .block []) (by kernel_rfl) (by native_taint_decide) (fun _ _ _ h => h.1)
      fun s₀ s s' hp h h' fr cp => ⟨⟨h', fun j hj => ⟨?_, ?_⟩⟩, ?_⟩) ?_
  · exact (keepBytes hp (N := 0) (by simp [YVE]) (apartS (kt j (by omega_using [hj, hr])) (kt r hr)
      (by omega_using [hj])) (fr1 fr)).trans (h.2 j hj).1
  · exact (keepBytes hp (N := 0) (by simp [YVE]) (apartS (kA j (by omega_using [hj, hr])) (kt r hr)
      (by simp only [oP]; omega_using [hoT, hj, hr, hl])) (fr1 fr)).trans (h.2 j hj).2
  · exact cp.trans (h.1.roBytes hp (rowT_ok hr) rfl)
  have ra := rowA_ok hF hr
  have ka := kA r hr
  refine (?_ : VE p kf (matrixKeyBytes p p.pkLen) _ _ (Impl.MlKem.X86.copyW vS
    ⟨0, matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r + 1), 1024 * p.ℓ⟩ ⟨3, oP (20 + 8 * r), 1024 * p.ℓ⟩ (256 * p.ℓ)))
  have fin : ∀ s₀ s s' : State, TPre (YVE p (matrixKeyBytes p p.pkLen)) s₀ → LI p r s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ (t1S p r)) 1024 = bytesAt s₀.mem (Buf.addr s₀ (rowT p r)) 1024 →
      Ctx (YVE p (matrixKeyBytes p p.pkLen)) s₀ s' →
      Frame [Buf.rgn s₀ (sb (oP (20 + 8 * r)) (1024 * p.ℓ))] s.mem s'.mem →
      bytesAt s'.mem (Buf.addr s₀ (sb (oP (20 + 8 * r)) (1024 * p.ℓ))) (1024 * p.ℓ) =
        bytesAt s.mem (Buf.addr s₀ (rowA p r)) (1024 * p.ℓ) → LI p (r + 1) s₀ s' := by
    intro s₀ s s' hp h h' fr cp
    refine ⟨h', fun j hj => ⟨?_, ?_⟩⟩
    · refine (keepBytes hp (N := 0) (by simp [YVE]) (apartS (kt j (by omega_using [hj, hr])) ka
        (by simp only [oP]; omega_using [hoT, hj, hr, hl])) (fr1 fr)).trans ?_
      rcases (by omega_using [hj] : j < r ∨ j = r) with hj | rfl
      exacts [(h.1.2 j hj).1, h.2]
    · rcases (by omega_using [hj] : j < r ∨ j = r) with hj | rfl
      · exact (keepBytes hp (N := 0) (by simp [YVE]) (apartS (kA j (by omega_using [hj, hr])) ka
          (by simp only [oP]; omega_using [hj, hl])) (fr1 fr)).trans (h.1.2 j hj).2
      · exact cp.trans (h.1.1.roBytes hp ra rfl)
  simp only [rowA, sb, e4] at ra ka fin ⊢
  exact copyW_piece (Y := YVE p (matrixKeyBytes p p.pkLen)) 0 _ 3 _ (256 * p.ℓ) (by omega_using [hl]) (by omega_using [hl])
    (by simp only [Bool.and_eq_true]
        exact ⟨⟨ra, Lay.okW_iff.mpr ⟨ka, rfl⟩⟩, VG.Proof.MlDsa.X86.Sign.Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩)⟩)
    (h₁ := .block []) (by kernel_rfl) (by native_taint_decide) (fun _ _ _ h => h.1.1) fin

/-- The key on entry, of the form `kf`. -/
abbrev Holds (p : Params) (kf : KeyForm) (s₀ : State) : Prop :=
  VG.Proof.MlDsa.PublicHolds p kf s₀.mem ((arg s₀ 0).setWidth 64)

/-- The rows of a matrix key that has them, copied, are what the core needs. -/
theorem slots_of (hF : VFacts p) {s₀ s : State} (hp : TPre (YVE p (matrixKeyBytes p p.pkLen)) s₀) (h : LI p p.k s₀ s)
    (hk : Holds p .matrix s₀) (hf : rowsB p .matrix s₀ = true) : Slots p (matrixKeyBytes p p.pkLen) 1 s₀ s := by
  have hl := hF.l; have hpk := hF.pk
  have hoT : 8192 + 1024 * (20 + 8 * p.k) ≤ oT1 p := hF.scr
  have hoT' : oT1 p + 1024 * p.k ≤ scratchWords p * 8 := by simp only [oT1]; omega_using [hF.sw]
  obtain ⟨A, hA, hM⟩ := VG.Proof.MlDsa.MatrixKey.rows_of (hk.rows (bne_iff_ne.mp hf))
  have ek : bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.pkLen = vPk p s₀ := by
    simp only [vPk, Buf.addr, Buf.ptr, BitVec.add_zero]
  rw [ek] at hA hM
  refine ⟨h.1, fun j hj => ?_, .inr ⟨A, fun r hr s' hs => ⟨?_, ?_⟩⟩⟩
  · refine Proof.MlDsa.Sign.polyIs_of_bytes (h.2 j hj).1 ?_
    rw [Buf.addr_eq hp (rowT_ok hj), BitVec.ofNat_add, ← BitVec.add_assoc,
      ← VG.Proof.MlDsa.MatrixKey.public_poly p _ hj]
    exact (hM j hj).1
  · have e := hA r hr s' hs
    rw [VG.Proof.MlDsa.MatrixKey.rho_public] at e
    exact e
  · have e := (hM r hr).2 s' hs
    have ka : (YVE p (matrixKeyBytes p p.pkLen)).ok (sb (oP (20 + 8 * r)) (1024 * p.ℓ)) = true :=
      okS' (by omega_using [hl]) (by simp only [oP]; omega_using [hoT, hoT', hr, hl])
    have a : Buf.addr s₀ (pA r s') = Buf.addr s₀ (sb (oP (20 + 8 * r)) (1024 * p.ℓ)) + BitVec.ofNat 64 (1024 * s') := by
      rw [← sub_addr hp ka (o' := 1024 * s') (l' := 1024) (okS' (by decide) (by simp only [oP]; omega_using [hoT, hoT', hr, hs, hl]))]
      simp only [pA, pB, oP, Nat.mul_add, Nat.add_assoc]
    rw [a]
    refine VG.Proof.MlDsa.Prepare.polyIs_copy (h.2 r hr).2 (by omega_using [hs]) ?_
    rw [Buf.addr_eq hp (rowA_ok hF hr), BitVec.add_assoc, ← BitVec.ofNat_add,
      show matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r + 1) + 1024 * s' =
        matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r + 1 + s') by omega_using [], BitVec.ofNat_add, ← BitVec.add_assoc]
    exact e

/-- `t̂₁` and `Â` from a matrix key with rows, and the core with them. -/
theorem load_piece (hF : VFacts p) {n : String} {f : Prog isa}
    (hv : Verified X86.target f (verifyCoreContract p X86.abi 96)) (hsp : NoSp f) (hst : stackUse f ≤ 96)
    {ht' : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p)))
      ht').isSome = true) :
    VE p .matrix (matrixKeyBytes p p.pkLen)
      (fun s₀ s => (Ctx (YVE p (matrixKeyBytes p p.pkLen)) s₀ s ∧ Holds p .matrix s₀) ∧ rowsB p .matrix s₀ = true)
      (fun s₀ s' => Ctx (YVE p (matrixKeyBytes p p.pkLen)) s₀ s' ∧ VDone p s₀ s') (load p n f) := by
  unfold load
  refine Piece.seq (B := fun s₀ s => LI p p.k s₀ s ∧ Holds p .matrix s₀ ∧ rowsB p .matrix s₀ = true)
    ((piece_pureV (fun s₀ => Holds p .matrix s₀ ∧ rowsB p .matrix s₀ = true) ((seqR_piece (I := fun r => LI p r) p.k 0
      fun r _ hr => loadOne_piece hF (by omega_using [hr])).mono
        (fun _ _ _ h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩) fun _ _ _ h => by simpa using h)).mono
      (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩) fun _ _ _ h => h) ?_
  exact (coreWith_piece hv hsp hst hF (Nat.le_trans (by omega) (VG.Proof.MlDsa.MatrixKey.len_le p p.pkLen)) 1
    (ht := .block []) (by kernel_rfl) tt).mono (fun s₀ s hp h => slots_of hF hp h.1 h.2.1 h.2.2) fun _ _ _ h => h

/-! ## The body -/

/-- The body, with a key of the form `kf`. -/
theorem entry_piece {P : Prims} (hP : PrimsOk P) (hF : VFacts p) {n : String} {f : Prog isa}
    (hv : Verified X86.target f (verifyCoreContract p X86.abi 96)) (hsp : NoSp f) (hst : stackUse f ≤ 96)
    {ht' : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p)))
      ht').isSome = true) (kf : KeyForm) :
    VE p kf (VG.Proof.MlDsa.keySize p p.pkLen kf) (fun s₀ s => s = P0 s₀ ∧ Holds p kf s₀)
      (fun s₀ s' => Ctx (YVE p (VG.Proof.MlDsa.keySize p p.pkLen kf)) s₀ s' ∧ VDone p s₀ s') (entryBody p P n f kf) := by
  have hl := VG.Proof.MlDsa.MatrixKey.len_le p p.pkLen
  cases kf with
  | encoded =>
    exact ((ldsc_piece (Y := YVE p p.pkLen) (ht := .block []) (by kernel_rfl)).seq
      (direct_piece hP hF (Nat.le_refl _) hv hsp hst tt)).mono (fun _ _ _ h => h.1) fun _ _ _ h => h
  | matrix =>
    refine (piece_pureV (Holds p .matrix) (ldsc_piece (Y := YVE p (matrixKeyBytes p p.pkLen)) (ht := .block [])
      (by kernel_rfl))).seq ?_
    refine Verify.ifFlag_piece (Y := YVE p (matrixKeyBytes p p.pkLen))
      (okA (by decide) (by decide) (by simp only [YVE, Lay.alen, List.getD_cons_zero]; exact hl)) rfl
      (h₁ := .block []) (by kernel_rfl) (h₂ := .block []) (by kernel_rfl) (fun _ _ _ h => h.1) (fun _ _ _ _ h h' _ => ⟨h', h.2⟩)
      (fun _ _ _ h => h.2.imp id And.left) (fun s₀ s₀' _ _ hq => ?_) (load_piece hF hv hsp hst tt)
      ((direct_piece hP hF (by omega_using [hl]) hv hsp hst tt).mono (fun _ _ _ h => h.1.1) fun _ _ _ h => h)
    have e := (List.cons.inj hq.2.2).1
    show rowsB p .matrix s₀ = rowsB p .matrix s₀'
    revert e
    cases rowsB p .matrix s₀ <;> cases rowsB p .matrix s₀' <;> simp

/-! ## The contracts -/

theorem eaddr0 (s₀ : State) (i l : Nat) : Buf.addr s₀ ⟨i, 0, l⟩ = (arg s₀ i).setWidth 64 := by
  simp only [Buf.addr, Buf.ptr, BitVec.add_zero]

/-- The layout, from a 4-argument contract's precondition (`pre_of`). -/
theorem tpre_of {p : Params} {kl : Nat} {s₀ : State} (h1 : 136 ≤ (s₀.gpr .esp).toNat)
    (h2 : (s₀.gpr .esp).toNat + 4 + 16 ≤ 2 ^ 32)
    (h3 : s₀.rd = [⟨(arg s₀ 0).setWidth 64, kl⟩, ⟨(arg s₀ 1).setWidth 64, 64⟩, ⟨(arg s₀ 2).setWidth 64, p.sigLen⟩])
    (h4 : s₀.wr = [⟨(arg s₀ 3).setWidth 64, scratchWords p * 8⟩, ⟨argAddr s₀ 0, 16⟩])
    (h5 : (⟨(arg s₀ 0).setWidth 64, kl⟩ : Region).Disjoint ⟨(arg s₀ 3).setWidth 64, scratchWords p * 8⟩)
    (h6 : (⟨(arg s₀ 0).setWidth 64, kl⟩ : Region).Disjoint ⟨argAddr s₀ 0, 16⟩)
    (h7 : (⟨(arg s₀ 1).setWidth 64, 64⟩ : Region).Disjoint ⟨(arg s₀ 3).setWidth 64, scratchWords p * 8⟩)
    (h8 : (⟨(arg s₀ 1).setWidth 64, 64⟩ : Region).Disjoint ⟨argAddr s₀ 0, 16⟩)
    (h9 : (⟨(arg s₀ 2).setWidth 64, p.sigLen⟩ : Region).Disjoint ⟨(arg s₀ 3).setWidth 64, scratchWords p * 8⟩)
    (h10 : (⟨(arg s₀ 2).setWidth 64, p.sigLen⟩ : Region).Disjoint ⟨argAddr s₀ 0, 16⟩)
    (h11 : (⟨(arg s₀ 3).setWidth 64, scratchWords p * 8⟩ : Region).Disjoint ⟨argAddr s₀ 0, 16⟩)
    (h12 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 0).setWidth 64, kl⟩)
    (h13 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 1).setWidth 64, 64⟩)
    (h14 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 2).setWidth 64, p.sigLen⟩)
    (h15 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 3).setWidth 64, scratchWords p * 8⟩)
    (h17 : (below (E0 s₀) 136).Disjoint ⟨(arg s₀ 0).setWidth 64, kl⟩)
    (h18 : (below (E0 s₀) 136).Disjoint ⟨(arg s₀ 1).setWidth 64, 64⟩)
    (h19 : (below (E0 s₀) 136).Disjoint ⟨(arg s₀ 2).setWidth 64, p.sigLen⟩)
    (h20 : (below (E0 s₀) 136).Disjoint ⟨(arg s₀ 3).setWidth 64, scratchWords p * 8⟩)
    (h21 : (below (E0 s₀) 136).Disjoint ⟨argAddr s₀ 0, 16⟩)
    (h22 : (arg s₀ 0).toNat + kl ≤ 2 ^ 32) (h23 : (arg s₀ 1).toNat + 64 ≤ 2 ^ 32)
    (h24 : (arg s₀ 2).toNat + p.sigLen ≤ 2 ^ 32) (h25 : (arg s₀ 3).toNat + scratchWords p * 8 ≤ 2 ^ 32) :
    TPre (YVE p kl) s₀ := by
  obtain c4 : ∀ i, i < (YVE p kl).n → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i hi => by
    rw [yve_n] at hi; omega_using [hi]
  refine ⟨h1, by show 16 ≤ 136; decide, by rw [yve_n]; omega, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, h21, ?_, by show 3 < 4; decide⟩
  · intro i hi hw
    rw [h3]
    rcases c4 i hi with rfl | rfl | rfl | rfl
    · simp [argR, Lay.alen, YVE]
    · simp [argR, Lay.alen, YVE]
    · simp [argR, Lay.alen, YVE]
    · simp [YVE, Lay.awr] at hw
  · intro i hi hw
    rw [h4]
    rcases c4 i hi with rfl | rfl | rfl | rfl
    any_goals simp [YVE, Lay.awr] at hw
    simp [argR, Lay.alen, YVE]
  · rw [h4]; simp [gR, Lay.n, YVE]
  · intro i hi j hj hne hw
    rcases c4 i hi with rfl | rfl | rfl | rfl <;> rcases c4 j hj with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | skip
    all_goals simp [YVE, Lay.awr] at hw
    all_goals simp only [argR, YVE, Lay.alen, List.getD_cons_zero, List.getD_cons_succ]
    exacts [h5, h7, h9, h5.symm, h7.symm, h9.symm]
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;>
      simp only [argR, gR, YVE, Lay.alen, List.getD_cons_zero, List.getD_cons_succ]
    · exact h6.symm
    · exact h8.symm
    · exact h10.symm
    · exact h11.symm
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;>
      simp only [argR, YVE, Lay.alen, List.getD_cons_zero, List.getD_cons_succ]
    exacts [h12, h13, h14, h15]
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;>
      simp only [argR, YVE, Lay.alen, List.getD_cons_zero, List.getD_cons_succ]
    exacts [h17, h18, h19, h20]
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;> simp only [YVE, Lay.alen, List.getD_cons_zero, List.getD_cons_succ]
    exacts [h22, h23, h24, h25]

theorem ePre_of {s₀ : State} (h : (verifyContract p X86.abi 136).pre s₀) : TPre (YVE p p.pkLen) s₀ := by
  sig_pre [verifyContract, verifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23, h24, h25⟩ := h
  obtain hs : (⟨(E0 s₀).setWidth 64 - 136#64, 136⟩ : Region) = below (E0 s₀) 136 := by
    simp only [below]; rw [Taint.sub_setWidth (by omega)]
  rw [hs] at h17 h18 h19 h20 h21
  exact tpre_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h17 h18 h19 h20 h21 h22 h23 h24 h25

theorem mPre_of {s₀ : State} (h : (matrixVerifyContract p X86.abi 136).pre s₀) :
    TPre (YVE p (matrixKeyBytes p p.pkLen)) s₀ ∧ Holds p .matrix s₀ := by
  sig_pre [matrixVerifyContract, matrixVerifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23, h24, h25, hk⟩ := h
  obtain hs : (⟨(E0 s₀).setWidth 64 - 136#64, 136⟩ : Region) = below (E0 s₀) 136 := by
    simp only [below]; rw [Taint.sub_setWidth (by omega)]
  rw [hs] at h17 h18 h19 h20 h21
  exact ⟨tpre_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h17 h18 h19 h20 h21 h22 h23 h24 h25, hk⟩

theorem ePub_of {s₀ s₀' : State} (h : (verifyContract p X86.abi 136).pub s₀ s₀') :
    TPub (YVE p p.pkLen) (lkE p .encoded) s₀ s₀' := by
  sig_pub [verifyContract, verifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h
  refine ⟨e₁, fun i hi => ?_, ?_⟩
  · rw [yve_n] at hi
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega_using [hi]
    exacts [e₃, e₄, e₅, e₆]
  · refine congrArg (fun l : List Byte => (0 : Byte) :: l) ?_
    simp only [lkV, vPk, vMu, vSig, eaddr0]
    exact Proof.MlDsa.KeyGen.leakBytes_inj e₂

theorem mPub_of {s₀ s₀' : State} (h : (matrixVerifyContract p X86.abi 136).pub s₀ s₀') :
    TPub (YVE p (matrixKeyBytes p p.pkLen)) (lkE p .matrix) s₀ s₀' := by
  sig_pub [matrixVerifyContract, matrixVerifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h
  obtain ⟨hf, e₂⟩ := VG.Proof.MlDsa.matrixLeak_inj e₂
  refine ⟨e₁, fun i hi => ?_, ?_⟩
  · rw [yve_n] at hi
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega_using [hi]
    exacts [e₃, e₄, e₅, e₆]
  · have hr : rowsB p .matrix s₀ = rowsB p .matrix s₀' := congrArg (fun f : BitVec 64 => f != 0) hf
    simp only [lkE, hr, lkV, vPk, vMu, vSig, eaddr0]
    exact congrArg (fun l : List Byte => _ :: l) (Proof.MlDsa.KeyGen.leakBytes_inj e₂)

theorem copyW_nosp (a b : Buf) (w : Nat) : NoSp (copyW vS a b w) :=
  NoSp.of_all (by unfold copyW ptrTo; split <;> split <;> rfl)

theorem coreWith_nosp (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) (v : Nat) : NoSp (coreWith p n f v) :=
  NoSp.seq (NoSp.of_all (by rfl)) (NoSp.callPR hsp)

theorem direct_nosp {P : Prims} (hP : PrimsOk P) (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) :
    NoSp (direct p P n f) :=
  NoSp.seq (NoSp.seqR (fun _ => NoSp.seq (NoSp.callP hP.unpackT1.nosp) (NoSp.callP hP.ntt.nosp)) _ _) (coreWith_nosp p hsp 0)

/-- The body never writes `esp`, if its core does not. -/
theorem entry_nosp {P : Prims} (hP : PrimsOk P) (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) (kf : KeyForm) :
    NoSp (entryBody p P n f kf) := by
  cases kf with
  | encoded => exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (direct_nosp hP p hsp)
  | matrix =>
    exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.of_all (by kernel_rfl))
      (NoSp.seq (NoSp.of_all (by rfl)) (Verify.NoSp.ite
        (NoSp.seq (NoSp.seqR (fun _ => NoSp.seq (copyW_nosp _ _ _) (copyW_nosp _ _ _)) _ _) (coreWith_nosp p hsp 1))
        (direct_nosp hP p hsp))))

/-- `vg_mldsa*_verify` never writes `esp`, if its core does not. -/
theorem verifyEntry_nosp {P : Prims} (hP : PrimsOk P) (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) :
    NoSp (verifyEntry p P n f) := NoSp.leaf (entry_nosp hP p hsp .encoded)

/-- `vg_mldsa*_verify_prepared_matrix` never writes `esp`, if its core does not. -/
theorem verifyPrepared_nosp {P : Prims} (hP : PrimsOk P) (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) :
    NoSp (verifyPrepared p P n f) := NoSp.leaf (entry_nosp hP p hsp .matrix)

/-- Memory with the arguments `0`, `0x1000`, `0x3000` and `0x10000` at `0x5004`. -/
def satMemV : Mem := fun a => if a = 0x5009 then 0x10 else if a = 0x500d then 0x30 else if a = 0x5012 then 1 else 0

/-- `vg_mldsa{44,65,87}_verify`, calling a core verified against `verifyCoreContract`,
is verified against `verifyContract`. -/
theorem entry_verified {P : Prims} (hP : PrimsOk P)
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {n : String} {f : Prog isa}
    (hv : Verified X86.target f (verifyCoreContract p X86.abi 96)) (hsp : NoSp f) (hst : stackUse f ≤ 96)
    {ht' : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi])
      (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p))) ht').isSome = true) :
    Verified X86.target (verifyEntry p P n f) (verifyContract p X86.abi 136) := by
  obtain hF := vfacts hp
  refine Piece.verified (((topLeaf (entry_nosp hP p hsp .encoded) ((entry_piece hP hF hv hsp hst tt .encoded).mono
    (fun _ _ _ h => ⟨h, trivial⟩) fun _ _ _ h => h)).pre_mono (fun _ h => ePre_of h)
    fun _ _ _ _ h => ePub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) ?_
  · obtain ⟨habi, -, -, s, hd, hm, hax⟩ := hq
    refine ⟨habi, ?_⟩
    sig_post [verifyContract, verifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    rw [sw_app, hax]
    unfold VDone at hd
    simp only [vPk, vMu, vSig, eaddr0] at hd
    exact hd
  · rcases hp with rfl | rfl | rfl
    · exact ⟨satState satMemV [⟨0, mlDsa44.pkLen⟩, ⟨0x1000, 64⟩, ⟨0x3000, mlDsa44.sigLen⟩]
        [⟨0x10000, scratchWords mlDsa44 * 8⟩, ⟨0x5004, 16⟩], by sig_sat_check [verifyContract, verifySig,
        X86.abi, X86.argSlots, X86.argVal, X86.argBytes, satState, satMemV]⟩
    · exact ⟨satState satMemV [⟨0, mlDsa65.pkLen⟩, ⟨0x1000, 64⟩, ⟨0x3000, mlDsa65.sigLen⟩]
        [⟨0x10000, scratchWords mlDsa65 * 8⟩, ⟨0x5004, 16⟩], by sig_sat_check [verifyContract, verifySig,
        X86.abi, X86.argSlots, X86.argVal, X86.argBytes, satState, satMemV]⟩
    · exact ⟨satState satMemV [⟨0, mlDsa87.pkLen⟩, ⟨0x1000, 64⟩, ⟨0x3000, mlDsa87.sigLen⟩]
        [⟨0x10000, scratchWords mlDsa87 * 8⟩, ⟨0x5004, 16⟩], by sig_sat_check [verifyContract, verifySig,
        X86.abi, X86.argSlots, X86.argVal, X86.argBytes, satState, satMemV]⟩

/-- The same memory, with the first argument `0x200000`. -/
def satMemM : Mem := fun a => if a = 0x5006 then 0x20 else satMemV a

theorem satMemM_zero {a : Addr} (h : 0x6000 ≤ a.toNat) : satMemM a = 0 := by
  have hn : ∀ b : Addr, b.toNat < 0x6000 → a ≠ b := fun b hb e => by rw [e] at h; omega_using [h, hb]
  simp only [satMemM, satMemV, hn 0x5006 (by decide), hn 0x5009 (by decide), hn 0x500d (by decide),
    hn 0x5012 (by decide), ↓reduceIte]

theorem satMemM_holds (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : MatrixPublicKey p satMemM 0x200000 := by
  have hl : matrixKeyBytes p p.pkLen < 2 ^ 20 := by rcases hp with rfl | rfl | rfl <;> decide
  refine VG.Proof.MlDsa.PublicHolds.congr (k := .matrix) (m := fun _ => 0) (Proof.MlKem.bytesAt_congr fun i hi =>
    satMemM_zero ?_) (.inl (VG.Proof.MlDsa.keyFlag_zero _ _))
  have hi : i < matrixKeyBytes p p.pkLen := hi
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega_using [hi, hl]

theorem prepared_sat (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : ∃ s, (matrixVerifyContract p X86.abi 136).pre s := by
  refine ⟨satState satMemM [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x1000, 64⟩, ⟨0x3000, p.sigLen⟩]
    [⟨0x10000, scratchWords p * 8⟩, ⟨0x5004, 16⟩], ?_⟩
  have hk := satMemM_holds hp
  have a0 : ∀ τ : State, τ.mem = satMemM → τ.gpr .esp = 0x5000 →
      arg τ 0 = 0x200000 ∧ arg τ 1 = 0x1000 ∧ arg τ 2 = 0x3000 ∧ arg τ 3 = 0x10000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl
  obtain ⟨b0, b1, b2, b3⟩ := a0 (satState satMemM [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x1000, 64⟩,
    ⟨0x3000, p.sigLen⟩] [⟨0x10000, scratchWords p * 8⟩, ⟨0x5004, 16⟩]) rfl rfl
  have ag : argAddr (satState satMemM [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x1000, 64⟩,
    ⟨0x3000, p.sigLen⟩] [⟨0x10000, scratchWords p * 8⟩, ⟨0x5004, 16⟩]) 0 = 0x5004 := rfl
  sig_pre [matrixVerifyContract, matrixVerifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  simp only [b0, b1, b2, b3, ag]
  rcases hp with rfl | rfl | rfl
  all_goals
    and_intros
    all_goals first
      | exact hk
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel

/-- `vg_mldsa{44,65,87}_verify_prepared_matrix`, calling a core verified against `verifyCoreContract`,
is verified against `matrixVerifyContract`. -/
theorem prepared_verified {P : Prims} (hP : PrimsOk P)
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {n : String} {f : Prog isa}
    (hv : Verified X86.target f (verifyCoreContract p X86.abi 96)) (hsp : NoSp f) (hst : stackUse f ≤ 96)
    {ht' : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi])
      (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p))) ht').isSome = true) :
    Verified X86.target (verifyPrepared p P n f) (matrixVerifyContract p X86.abi 136) := by
  obtain hF := vfacts hp
  have hb : Piece (fun s => TPre (YVE p (matrixKeyBytes p p.pkLen)) s ∧ Holds p .matrix s)
      (TPub (YVE p (matrixKeyBytes p p.pkLen)) (lkE p .matrix)) (fun s₀ s => s = P0 s₀)
      (fun s₀ s' => Ctx (YVE p (matrixKeyBytes p p.pkLen)) s₀ s' ∧ VDone p s₀ s') (entryBody p P n f .matrix) :=
    have h := entry_piece hP hF (n := n) hv hsp hst tt .matrix
    { wp := fun s₀ s h₀ ha => h.wp s₀ s h₀.1 ⟨ha, h₀.2⟩
      ct := fun s₀ s₀' h₀ h₀' hq => (h.ct s₀ s₀' h₀.1 h₀'.1 hq).mono
        (fun _ _ ⟨a, a'⟩ => ⟨⟨a, h₀.2⟩, ⟨a', h₀'.2⟩⟩) fun _ _ h => h }
  have hl := Piece.leaf (W (YVE p (matrixKeyBytes p p.pkLen))) (entry_nosp hP p hsp .matrix)
    (fun _ hp => ⟨hp.1.E0_big, by have := hp.1.sp'; omega_using [this]⟩)
    (fun _ hp => hp.1.hW) (fun _ _ _ _ hq => hq.1) (hb.mono (fun _ _ _ h => h)
      fun _ _ _ h => ⟨⟨h.1.frame, h.1.esp, h.1.rd, h.1.wr⟩, h.2⟩)
  refine Piece.verified ((hl.pre_mono (fun _ h => mPre_of h) fun _ _ _ _ h => mPub_of h).mono (fun _ _ _ h => h)
    fun s₀ s' h₀ hq => ?_) (prepared_sat hp)
  obtain ⟨habi, -, -, s, hd, hm, hax⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [matrixVerifyContract, matrixVerifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  rw [sw_app, hax]
  unfold VDone at hd
  simp only [vPk, vMu, vSig, eaddr0] at hd
  exact hd


end

end VG.Proof.MlDsa.X86.VerifyEntry
