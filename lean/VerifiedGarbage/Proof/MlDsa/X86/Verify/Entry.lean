module

public import VerifiedGarbage.Proof.Framework.X86.StackRoom
public import VerifiedGarbage.Proof.MlDsa.KeyForm
public import VerifiedGarbage.Impl.MlDsa.X86.Verify.Entry
public import VerifiedGarbage.Proof.MlDsa.X86.Verify.Verified
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Local
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.Prepare
import VerifiedGarbage.Proof.MlDsa.RowsContract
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
import VerifiedGarbage.Proof.MlKem.X86.TopSeq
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
(`Impl/MlDsa/X86/Verify/Entry.lean`) call the core (`verifyCoreContract`,
`core_piece`), the second with the rows of its matrix key (`slots_of`): without
them, no signature verifies (`no_rows`). They are proven as the other top-level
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
open VG.Impl.MlDsa.X86.KeyGen (setArgs callPR)
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Proof.MlDsa.X86.Verify (verifyCoreContract verifyCoreSig AIn keysAt vPk vMu vSig lkV VFacts vfacts
  flagB keyLen keyLen_ge scLen scLen_ge scWords off_congr)
open VG.Proof.MlDsa (PolyIs)
open VG.Proof.MlDsa.Verify (t1Hat)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- A piece with a precondition `φ` on the initial state, which it keeps. -/
theorem piece_pureV {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (φ : State → Prop) (h : Piece Pre Pub A B c) :
    Piece Pre Pub (fun s₀ s => A s₀ s ∧ φ s₀) (fun s₀ s => B s₀ s ∧ φ s₀) c where
  wp s₀ s hp ha := (h.wp s₀ s hp ha.1).mono fun _ hb => ⟨hb, ha.2⟩
  ct s₀ s₀' hp hp' hq := (h.ct s₀ s₀' hp hp' hq).mono (fun _ _ ⟨a, a'⟩ => ⟨a.1, a'.1⟩) fun _ _ h => h

/-- The entries' layout, for a key of `kl` bytes. -/
def YVE (p : Params) (kf : KeyForm) (kl : Nat) : Lay :=
  ⟨[(kl, false), (64, false), (p.sigLen, false), (verifyWords p kf * 8, true)], 3, 136⟩

/-- Whether the key, of the form `kf`, has rows. -/
def rowsB (p : Params) (kf : KeyForm) (s₀ : State) : Bool :=
  Proof.MlDsa.keyFlag p.pkLen kf s₀.mem ((arg s₀ 0).setWidth 64) != 0

/-- What the entries may leak. -/
def lkE (p : Params) (kf : KeyForm) (s₀ : State) : List Byte := (if rowsB p kf s₀ then 1 else 0) :: lkV p s₀

/-- The pieces of the entries. -/
abbrev VE (p : Params) (kf : KeyForm) (kl : Nat) := Piece (TPre (YVE p kf kl)) (TPub (YVE p kf kl) (lkE p kf))

/-- The result of verification of the inputs on entry, in `eax`. -/
def VDone (p : Params) (s₀ s : State) : Prop :=
  let v := fun b => verifyMu p b (vPk p s₀) (vMu s₀) (vSig p s₀)
  (s.gpr .eax = 1 ∧ ∃ b, v b = some true) ∨ (s.gpr .eax = 0 ∧ v minBounds ≠ some true)

section
variable {p : Params} {kf : KeyForm} {kl : Nat} {A : State → State → Prop}

theorem yve_n (p : Params) (kf : KeyForm) (kl : Nat) : (YVE p kf kl).n = 4 := rfl

theorem okA {i o l : Nat} (hi : i < 4) (hl : 0 < l) (h : o + l ≤ (YVE p kf kl).alen i) :
    (YVE p kf kl).ok ⟨i, o, l⟩ = true := Lay.ok_iff.mpr ⟨hi, hl, h⟩

theorem okWS {o l : Nat} (hl : 0 < l) (h : o + l ≤ verifyWords p kf * 8) :
    (YVE p kf kl).okW ⟨3, o, l⟩ = true := Lay.okW_iff.mpr ⟨okA (by decide) hl h, rfl⟩

/-- `t̂₁` and `Â` in the rows of the key, on entry. -/
abbrev AAt (p : Params) (s₀ : State) : Prop := ∃ A : Nat → Nat → Poly, ∀ r < p.k,
  PolyIs s₀.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩ + BitVec.ofNat 64 (matrixKeyRows p.pkLen) +
    BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r))) (t1Hat (vPk p s₀) r) ∧ ∀ s < p.ℓ,
  rejNTTPoly maxBounds.rejNTT (VG.Proof.MlDsa.Verify.aSeed (vPk p s₀) r s) = some (A r s) ∧
    PolyIs s₀.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩ + BitVec.ofNat 64 (matrixKeyRows p.pkLen) +
      BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + 1 + s))) (A r s)

/-- The call of the core, with `KEYS` the word `v`. -/
theorem core_piece {g : Nat} {n : String} {f : Prog isa} (hv : KernelOk f (verifyCoreContract p g X86.abi 96))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (hF : VFacts p) (hkl : keyLen p g ≤ kl) (hsc : scLen p g ≤ verifyWords p kf * 8)
    (v : Nat) {ht' : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p)))
      ht').isSome = true)
    (hA : ∀ s₀ s, TPre (YVE p kf kl) s₀ → A s₀ s → Ctx (YVE p kf kl) s₀ s ∧
      s.mem.readW (Buf.addr s₀ (sb 0 (scLen p g)) + BitVec.ofNat 64 oKEYS) 32 = BitVec.ofNat 32 v ∧
      (g = 0 ∧ BitVec.ofNat 32 v = 0 ∨ g = 1 ∧ BitVec.ofNat 32 v ≠ 0 ∧ AAt p s₀)) :
    VE p kf kl A (fun s₀ s' => Ctx (YVE p kf kl) s₀ s' ∧ VDone p s₀ s') (callPR 3 n f (coreArgs p)) := by
  have hk := hF.k
  have hpk := hF.pk
  have hsig := hF.sig
  have hsc0 : 8192 + 1024 * 19 ≤ scLen p g := scLen_ge (.inl (Nat.le_refl _))
  have hge := keyLen_ge p g
  obtain o0 : (YVE p kf kl).ok ⟨0, 0, keyLen p g⟩ = true := okA (by decide) (by omega_using [hpk, hge]) (by simp [YVE, Lay.alen]; omega_using [hkl])
  obtain op : (YVE p kf kl).ok ⟨0, 0, p.pkLen⟩ = true := okA (by decide) (by omega_using [hpk]) (by simp [YVE, Lay.alen]; omega_using [hkl, hge])
  obtain o1 : (YVE p kf kl).ok ⟨1, 0, 64⟩ = true := okA (by decide) (by decide) (by simp [YVE, Lay.alen])
  obtain o2 : (YVE p kf kl).ok ⟨2, 0, p.sigLen⟩ = true := okA (by decide) (by have := hF.ct; omega_using [hk, hsig]) (by simp [YVE, Lay.alen])
  obtain w3 : (YVE p kf kl).okW ⟨3, 0, scLen p g⟩ = true := okWS (by omega_using [hsc0]) (by omega_using [hsc])
  obtain r3 := (Lay.okW_iff.mp w3).1
  have coreE : callPR 3 n f (coreArgs p) = callPR 3 n f
      [.buf ⟨0, 0, keyLen p g⟩, .buf ⟨1, 0, 64⟩, .buf ⟨2, 0, p.sigLen⟩, .buf (sb 0 (scLen p g))] := rfl
  have setE : setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p) = setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs
      [.buf ⟨0, 0, keyLen p g⟩, .buf ⟨1, 0, 64⟩, .buf ⟨2, 0, p.sigLen⟩, .buf (sb 0 (scLen p g))] := rfl
  rw [setE] at tt
  rw [coreE]
  clear coreE setE
  refine callPR_pieceK (lk := lkE p kf) (K := 96) _ [⟨0, 0, keyLen p g⟩, ⟨1, 0, 64⟩, ⟨2, 0, p.sigLen⟩]
    [⟨3, 0, scLen p g⟩] (fun _ _ h => h) hv hsp hst (by simp)
    (by simp) (by simp [VG.Impl.MlDsa.X86.KeyGen.Arg.ok, o0, o1, o2, r3])
    (by simp [YVE]) (by simp [YVE]) (by simp [o0, o1, o2]) (by simp [w3]) tt
    (fun s₀ s hp h => (hA s₀ s hp h).1)
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, g₂, post⟩ => ?_)
  · obtain ⟨hc, hkw, hkA⟩ := hA s₀ s hp ha
    obtain hpkb : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen = vPk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr fun i hi => he.mem _ o0 i (Nat.lt_of_lt_of_le hi hge)]; exact hc.roBytes hp op rfl
    obtain hai : AIn p g e.mem (Buf.addr s₀ (sb 0 (scLen p g))) (Buf.addr s₀ ⟨0, 0, keyLen p g⟩) (bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen) := by
      have hkw' := (Mem.readW_congr (off_congr (he.mem _ r3) (o := oKEYS) (len := 4)
        (by simp only [oKEYS]; omega_using [hsc0]))).trans hkw
      rcases hkA with ⟨hg, h⟩ | ⟨hg, h, A, hA⟩
      · exact .inl ⟨hg, hkw'.trans h⟩
      · obtain kc : ∀ {i : Nat} {q : Poly} {r : Nat}, r < p.k → i < p.ℓ + 1 →
            PolyIs s₀.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩ + BitVec.ofNat 64 (matrixKeyRows p.pkLen) +
              BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + i))) q →
            PolyIs e.mem (Buf.addr s₀ ⟨0, 0, keyLen p g⟩ + BitVec.ofNat 64 (matrixKeyRows p.pkLen) +
              BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + i))) q := fun {i q r} hr hi h2 => by
          have hle : matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r + i) + 1024 ≤ keyLen p g := by
            rw [hg, show keyLen p 1 = matrixKeyBytes p p.pkLen from rfl]
            exact VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen hr hi
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2 ⊢
          exact Proof.MlDsa.Verify.polyIs_congr (off_congr (fun i hi => (he.mem _ o0 i hi).trans (hc.ro hp o0 rfl hi)) hle) h2
        refine .inr ⟨hg, by rw [hkw']; exact h, A, fun r hr => ⟨?_, fun s hs => ⟨by rw [hpkb]; exact ((hA r hr).2 s hs).1, ?_⟩⟩⟩
        · rw [hpkb]; exact kc (i := 0) hr (Nat.succ_pos _) (hA r hr).1
        · have h2 := ((hA r hr).2 s hs).2
          rw [Nat.add_assoc] at h2 ⊢
          exact kc hr (by omega_using [hs]) h2
    obtain ⟨b₀, b₀', b₀'', b₀f⟩ := he.bufK hp (by simp) o0 (K := 96) (by simp [YVE])
    obtain ⟨b₁, b₁', b₁'', b₁f⟩ := he.bufK hp (by simp) o1 (K := 96) (by simp [YVE])
    obtain ⟨b₂, b₂', b₂'', b₂f⟩ := he.bufK hp (by simp) o2 (K := 96) (by simp [YVE])
    obtain ⟨b₃, b₃', b₃'', b₃f⟩ := he.bufK hp (by simp) r3 (K := 96) (by simp [YVE])
    obtain ⟨x₁, x₂⟩ := he.selfK hp (by simp) (K := 96) (by simp [YVE])
    obtain ⟨en, hE⟩ := he.espNat (M := 96) hp (by simp [YVE]) (by simp)
    obtain hE2 : 120 ≤ (E1 s₀).toNat := by
      rw [E1_nat s₀ hp.E0_big]; have := hp.sp; simp only [YVE] at this; omega_using [this]
    obtain d03 := Buf.disj hp o0 r3 (by simp [Lay.sep, YVE, Lay.awr])
    obtain d13 := Buf.disj hp o1 r3 (by simp [Lay.sep, YVE, Lay.awr])
    obtain d23 := Buf.disj hp o2 r3 (by simp [Lay.sep, YVE, Lay.awr])
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    have aa := he.argAddr0
    obtain e3 := scWords p g
    generalize e = e' at *
    sig_pre [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, a₂, a₃, aa, List.getElem_cons_zero,
      List.getElem_cons_succ, VG.Impl.MlDsa.X86.KeyGen.Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceMul, Buf.addr, Buf.rgn, wrR, below, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, e3] at *
    and_intros
    all_goals first | exact True.intro | with_reducible assumption | omega_arith
  · obtain ⟨esp, -⟩ := call_pubs _ hq (by simp [VG.Impl.MlDsa.X86.KeyGen.Arg.ok, o0, o1, o2, r3]) he he'
    obtain ⟨hc, kw, -⟩ := hA s₀ s hp ha
    obtain ⟨hc', kw', -⟩ := hA s₀' s' hp' ha'
    obtain l₁ : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen = vPk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr fun i hi => he.mem _ o0 i (Nat.lt_of_lt_of_le hi hge)]; exact hc.roBytes hp op rfl
    obtain l₂ : bytesAt e.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64 = vMu s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o1)]; exact hc.roBytes hp o1 rfl
    obtain l₃ : bytesAt e.mem (Buf.addr s₀ ⟨2, 0, p.sigLen⟩) p.sigLen = vSig p s₀ := by
      rw [Proof.MlKem.bytesAt_congr (he.mem _ o2)]; exact hc.roBytes hp o2 rfl
    obtain l₁' : bytesAt e'.mem (Buf.addr s₀' ⟨0, 0, p.pkLen⟩) p.pkLen = vPk p s₀' := by
      rw [Proof.MlKem.bytesAt_congr fun i hi => he'.mem _ o0 i (Nat.lt_of_lt_of_le hi hge)]; exact hc'.roBytes hp' op rfl
    obtain l₂' : bytesAt e'.mem (Buf.addr s₀' ⟨1, 0, 64⟩) 64 = vMu s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o1)]; exact hc'.roBytes hp' o1 rfl
    obtain l₃' : bytesAt e'.mem (Buf.addr s₀' ⟨2, 0, p.sigLen⟩) p.sigLen = vSig p s₀' := by
      rw [Proof.MlKem.bytesAt_congr (he'.mem _ o2)]; exact hc'.roBytes hp' o2 rfl
    have hl := (List.cons.inj hq.2.2).2
    simp only [lkV] at hl
    have ks : ∀ {s₀ s e : State}, (∀ i < scLen p g, e.mem (Buf.addr s₀ (sb 0 (scLen p g)) + BitVec.ofNat 64 i) =
        s.mem (Buf.addr s₀ (sb 0 (scLen p g)) + BitVec.ofNat 64 i)) →
        s.mem.readW (Buf.addr s₀ (sb 0 (scLen p g)) + BitVec.ofNat 64 oKEYS) 32 = BitVec.ofNat 32 v →
        keysAt e.mem (Buf.addr s₀ (sb 0 (scLen p g))) = if BitVec.ofNat 32 v = 0 then 0 else 1 := fun h hw => by
      unfold keysAt
      rw [Mem.readW_congr (off_congr h (by simp only [oKEYS]; omega_using [hsc0])), hw]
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
    refine ⟨esp, ?_, hq.ptr o0, hq.ptr o1, hq.ptr o2, hq.ptr r3⟩
    simp only [k₁, k₂, l₁, l₂, l₃, l₁', l₂', l₃']
    exact congrArg (fun l => leakBytes (_ :: l)) hl
  · obtain ⟨hc, kw, -⟩ := hA s₀ s hp ha
    obtain l₁ : bytesAt e.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen = vPk p s₀ := by
      rw [Proof.MlKem.bytesAt_congr fun i hi => he.mem _ o0 i (Nat.lt_of_lt_of_le hi hge)]; exact hc.roBytes hp op rfl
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

theorem okS' {o l : Nat} (hl : 0 < l) (h : o + l ≤ verifyWords p kf * 8) : (YVE p kf kl).ok (sb o l) = true :=
  (Lay.okW_iff.mp (okWS hl h)).1

/-- A buffer in another, by its address. -/
theorem sub_addr {s₀ : State} (hp : TPre (YVE p kf kl) s₀) {i o l o' l' : Nat} (h₁ : (YVE p kf kl).ok ⟨i, o, l⟩ = true)
    (h₂ : (YVE p kf kl).ok ⟨i, o + o', l'⟩ = true) :
    Buf.addr s₀ ⟨i, o + o', l'⟩ = Buf.addr s₀ ⟨i, o, l⟩ + BitVec.ofNat 64 o' := by
  rw [Buf.addr_eq hp h₁, Buf.addr_eq hp h₂, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- What the core needs: `KEYS` 0, or not 0 and `t̂₁` and `Â` in the key. -/
def Slots (p : Params) (kf : KeyForm) (kl g v : Nat) (s₀ s : State) : Prop :=
  Ctx (YVE p kf kl) s₀ s ∧ (g = 0 ∧ BitVec.ofNat 32 v = 0 ∨ g = 1 ∧ BitVec.ofNat 32 v ≠ 0 ∧ AAt p s₀)

/-- The core, with `KEYS` set to `v`. -/
theorem coreWith_piece {g : Nat} {n : String} {f : Prog isa} (hv : KernelOk f (verifyCoreContract p g X86.abi 96))
    (hsp : NoSp f) (hst : stackUse f ≤ 96) (hF : VFacts p) (hkl : keyLen p g ≤ kl)
    (hsc : scLen p g ≤ verifyWords p kf * 8) (v : Nat)
    {ht ht' : Taint.Hint VG.X86.Taint.T}
    (tt₀ : (VG.X86.taint.check (τr [.esi]) (.block [.mov .eax (.imm (BitVec.ofNat 32 v)), .store (at_ .esi oKEYS) .eax])
      ht).isSome = true)
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p)))
      ht').isSome = true) :
    VE p kf kl (Slots p kf kl g v) (fun s₀ s' => Ctx (YVE p kf kl) s₀ s' ∧ VDone p s₀ s') (coreWith p n f v) := by
  have hsc0 : 8192 + 1024 * 19 ≤ scLen p g := scLen_ge (.inl (Nat.le_refl _))
  have kw : (YVE p kf kl).ok (sb oKEYS 4) = true := okS' (by decide) (by simp only [oKEYS]; omega_using [hsc0, hsc])
  have ks : (YVE p kf kl).ok (sb 0 (scLen p g)) = true := okS' (by omega_using [hsc0]) (by omega_using [hsc])
  unfold coreWith
  refine Piece.seq (B := fun s₀ s => Slots p kf kl g v s₀ s ∧
      s.mem.readW (Buf.addr s₀ (sb oKEYS 4)) 32 = BitVec.ofNat 32 v)
    (st32_piece (Y := YVE p kf kl) oKEYS v (Lay.okW_iff.mpr ⟨kw, rfl⟩) tt₀ (fun _ _ _ h => h.1)
      fun s₀ s s' hp h h' m => ⟨⟨h', h.2⟩, by rw [m]; exact Mem.readW_writeW_self32 _ _ _⟩)
    (core_piece hv hsp hst hF hkl hsc v tt fun s₀ s hp ⟨⟨hc, hA⟩, hw⟩ => ⟨hc, ?_, hA⟩)
  rw [← sub_addr hp ks (o' := oKEYS) (l' := 4) (by rw [Nat.zero_add]; exact kw), Nat.zero_add]
  exact hw

/-- The key on entry, of the form `kf`. -/
abbrev Holds (p : Params) (kf : KeyForm) (s₀ : State) : Prop :=
  VG.Proof.MlDsa.PublicHolds p kf s₀.mem ((arg s₀ 0).setWidth 64)

/-- A matrix key that has its rows is what the core needs. -/
theorem slots_of {s₀ s : State} (h : Ctx (YVE p .matrix (matrixKeyBytes p p.pkLen)) s₀ s)
    (hk : Holds p .matrix s₀) (hf : rowsB p .matrix s₀ = true) : Slots p .matrix (matrixKeyBytes p p.pkLen) 1 1 s₀ s := by
  obtain ⟨A, hA, hM⟩ := VG.Proof.MlDsa.MatrixKey.rows_of (hk.rows (bne_iff_ne.mp hf))
  have ek : bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.pkLen = vPk p s₀ := by
    simp only [vPk, Buf.addr, Buf.ptr, BitVec.add_zero]
  rw [ek] at hA hM
  refine ⟨h, .inr ⟨rfl, by decide, A, fun r hr => ⟨?_, fun s' hs => ⟨?_, ?_⟩⟩⟩⟩
  · simp only [Buf.addr, Buf.ptr, BitVec.add_zero]
    rw [← VG.Proof.MlDsa.MatrixKey.public_poly p _ hr]
    exact (hM r hr).1
  · have e := hA r hr s' hs
    rw [VG.Proof.MlDsa.MatrixKey.rho_public] at e
    exact e
  · simp only [Buf.addr, Buf.ptr, BitVec.add_zero]
    exact (hM r hr).2 s' hs

/-- Without rows, no signature verifies. -/
theorem no_rows {s₀ : State} (hk : Holds p .matrix s₀) (hf : rowsB p .matrix s₀ = false) :
    verifyMu p minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true := by
  have e : matrixKeyFlag p.pkLen s₀.mem ((arg s₀ 0).setWidth 64) = 0 := by
    have h := hf
    simp only [rowsB, bne_eq_false_iff_eq] at h
    exact h
  have h := VG.Proof.MlDsa.Verify.verifyMu_ne_flag (μ := vMu s₀) (σ := vSig p s₀) hk e
  rw [show vPk p s₀ = bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.pkLen by
    simp only [vPk, Buf.addr, Buf.ptr, BitVec.add_zero]]
  exact h

/-- `eax ← 0`. -/
theorem ret0_piece {Y : Lay} {lk : State → List Byte} {A B : State → State → Prop}
    (hA : ∀ s₀ s, TPre Y s₀ → A s₀ s → Ctx Y s₀ s)
    (hQ : ∀ s₀ s s', TPre Y s₀ → A s₀ s → Ctx Y s₀ s' → s'.gpr .eax = 0 → B s₀ s') :
    Piece (TPre Y) (TPub Y lk) A B (.block [.mov .eax (.imm 0)]) := by
  refine Piece.taint [.esi] (fun s₀ s hp ha => ?_) (fun s₀ s₀' s s' hp _ hq ha ha' r hr => ?_)
    (show (VG.X86.taint.check (τr [.esi]) (.block [.mov .eax (.imm 0)]) (.block [])).isSome = true by kernel_rfl)
  · exact wp_movi fun s₁ o₁ v₁ => WP.block_nil_iff.mpr
      (hQ s₀ s s₁ hp ha ((hA s₀ s hp ha).only o₁ (by decide) (by decide)) v₁)
  · simp only [List.mem_singleton] at hr
    subst hr
    rw [(hA _ _ hp ha).esi, (hA _ _ ‹_› ha').esi, hq.sc hp]

/-! ## The body -/

/-- The body, with a key of the form `kf`. -/
theorem entry_piece (hF : VFacts p) {n : String} {f : Prog isa}
    (hv : ∀ g < 2, KernelOk f (verifyCoreContract p g X86.abi 96)) (hsp : NoSp f) (hst : stackUse f ≤ 96)
    {ht' : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p)))
      ht').isSome = true) (kf : KeyForm) :
    VE p kf (VG.Proof.MlDsa.keySize p p.pkLen kf) (fun s₀ s => s = P0 s₀ ∧ Holds p kf s₀)
      (fun s₀ s' => Ctx (YVE p kf (VG.Proof.MlDsa.keySize p p.pkLen kf)) s₀ s' ∧ VDone p s₀ s') (entryBody p n f kf) := by
  have hl := VG.Proof.MlDsa.MatrixKey.len_le p p.pkLen
  cases kf with
  | encoded =>
    exact ((ldsc_piece (Y := YVE p .encoded p.pkLen) (ht := .block []) (by kernel_rfl)).seq
      ((coreWith_piece (hv 0 (by decide)) hsp hst hF (Nat.le_refl _) (by have := hF.scr; exact this) 0 (ht := .block []) (by kernel_rfl) tt).mono
        (fun _ _ _ h => ⟨h, .inl ⟨rfl, rfl⟩⟩) fun _ _ _ h => h)).mono (fun _ _ _ h => h.1) fun _ _ _ h => h
  | matrix =>
    refine (piece_pureV (Holds p .matrix) (ldsc_piece (Y := YVE p .matrix (matrixKeyBytes p p.pkLen)) (ht := .block [])
      (by kernel_rfl))).seq ?_
    refine Verify.ifFlag_piece (Y := YVE p .matrix (matrixKeyBytes p p.pkLen))
      (okA (by decide) (by decide) (by simp only [YVE, Lay.alen, List.getD_cons_zero]; exact hl)) rfl
      (h₁ := .block []) (by kernel_rfl) (h₂ := .block []) (by kernel_rfl) (fun _ _ _ h => h.1) (fun _ _ _ _ h h' _ => ⟨h', h.2⟩)
      (fun _ _ _ h => h.2.imp And.left And.left) (fun s₀ s₀' _ _ hq => ?_) 
      ((coreWith_piece (hv 1 (by decide)) hsp hst hF (Nat.le_refl (matrixKeyBytes p p.pkLen))
        (by have := verifyWords_ge p; show 8192 + 1024 * 19 ≤ _; omega_using [this]) 1
        (ht := .block []) (by kernel_rfl) tt).mono (fun _ _ _ h => slots_of h.1.1 h.1.2 h.2) fun _ _ _ h => h)
      ((ret0_piece (Y := YVE p .matrix (matrixKeyBytes p p.pkLen)) (fun _ _ _ h => h.1.1) fun _ _ _ hp h h' e =>
        ⟨h', .inr ⟨e, no_rows h.1.2 h.2⟩⟩))
    have e := (List.cons.inj hq.2.2).1
    show rowsB p .matrix s₀ = rowsB p .matrix s₀'
    revert e
    cases rowsB p .matrix s₀ <;> cases rowsB p .matrix s₀' <;> simp

/-! ## The contracts -/

theorem eaddr0 (s₀ : State) (i l : Nat) : Buf.addr s₀ ⟨i, 0, l⟩ = (arg s₀ i).setWidth 64 := by
  simp only [Buf.addr, Buf.ptr, BitVec.add_zero]

/-- The layout, from a 4-argument contract's precondition (`pre_of`). -/
theorem tpre_of {p : Params} {kf : KeyForm} {kl : Nat} {s₀ : State} (h1 : 136 ≤ (s₀.gpr .esp).toNat)
    (h2 : (s₀.gpr .esp).toNat + 4 + 16 ≤ 2 ^ 32)
    (h3 : s₀.rd = [⟨(arg s₀ 0).setWidth 64, kl⟩, ⟨(arg s₀ 1).setWidth 64, 64⟩, ⟨(arg s₀ 2).setWidth 64, p.sigLen⟩])
    (h4 : s₀.wr = [⟨(arg s₀ 3).setWidth 64, verifyWords p kf * 8⟩, ⟨argAddr s₀ 0, 16⟩])
    (h5 : (⟨(arg s₀ 0).setWidth 64, kl⟩ : Region).Disjoint ⟨(arg s₀ 3).setWidth 64, verifyWords p kf * 8⟩)
    (h6 : (⟨(arg s₀ 0).setWidth 64, kl⟩ : Region).Disjoint ⟨argAddr s₀ 0, 16⟩)
    (h7 : (⟨(arg s₀ 1).setWidth 64, 64⟩ : Region).Disjoint ⟨(arg s₀ 3).setWidth 64, verifyWords p kf * 8⟩)
    (h8 : (⟨(arg s₀ 1).setWidth 64, 64⟩ : Region).Disjoint ⟨argAddr s₀ 0, 16⟩)
    (h9 : (⟨(arg s₀ 2).setWidth 64, p.sigLen⟩ : Region).Disjoint ⟨(arg s₀ 3).setWidth 64, verifyWords p kf * 8⟩)
    (h10 : (⟨(arg s₀ 2).setWidth 64, p.sigLen⟩ : Region).Disjoint ⟨argAddr s₀ 0, 16⟩)
    (h11 : (⟨(arg s₀ 3).setWidth 64, verifyWords p kf * 8⟩ : Region).Disjoint ⟨argAddr s₀ 0, 16⟩)
    (h12 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 0).setWidth 64, kl⟩)
    (h13 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 1).setWidth 64, 64⟩)
    (h14 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 2).setWidth 64, p.sigLen⟩)
    (h15 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 3).setWidth 64, verifyWords p kf * 8⟩)
    (h17 : (below (E0 s₀) 136).Disjoint ⟨(arg s₀ 0).setWidth 64, kl⟩)
    (h18 : (below (E0 s₀) 136).Disjoint ⟨(arg s₀ 1).setWidth 64, 64⟩)
    (h19 : (below (E0 s₀) 136).Disjoint ⟨(arg s₀ 2).setWidth 64, p.sigLen⟩)
    (h20 : (below (E0 s₀) 136).Disjoint ⟨(arg s₀ 3).setWidth 64, verifyWords p kf * 8⟩)
    (h21 : (below (E0 s₀) 136).Disjoint ⟨argAddr s₀ 0, 16⟩)
    (h22 : (arg s₀ 0).toNat + kl ≤ 2 ^ 32) (h23 : (arg s₀ 1).toNat + 64 ≤ 2 ^ 32)
    (h24 : (arg s₀ 2).toNat + p.sigLen ≤ 2 ^ 32) (h25 : (arg s₀ 3).toNat + verifyWords p kf * 8 ≤ 2 ^ 32) :
    TPre (YVE p kf kl) s₀ := by
  obtain c4 : ∀ i, i < (YVE p kf kl).n → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i hi => by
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

theorem ePre_of {s₀ : State} (h : (verifyContract p X86.abi 136).pre s₀) : TPre (YVE p .encoded p.pkLen) s₀ := by
  sig_pre [verifyContract, verifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23, h24, h25⟩ := h
  obtain hs : (⟨(E0 s₀).setWidth 64 - 136#64, 136⟩ : Region) = below (E0 s₀) 136 := by
    simp only [below]; rw [Taint.sub_setWidth (by omega)]
  rw [hs] at h17 h18 h19 h20 h21
  exact tpre_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h17 h18 h19 h20 h21 h22 h23 h24 h25

theorem mPre_of {s₀ : State} (h : (matrixVerifyContract p X86.abi 136).pre s₀) :
    TPre (YVE p .matrix (matrixKeyBytes p p.pkLen)) s₀ ∧ Holds p .matrix s₀ := by
  sig_pre [matrixVerifyContract, matrixVerifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23, h24, h25, hk⟩ := h
  obtain hs : (⟨(E0 s₀).setWidth 64 - 136#64, 136⟩ : Region) = below (E0 s₀) 136 := by
    simp only [below]; rw [Taint.sub_setWidth (by omega)]
  rw [hs] at h17 h18 h19 h20 h21
  exact ⟨tpre_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h17 h18 h19 h20 h21 h22 h23 h24 h25, hk⟩

theorem ePub_of {s₀ s₀' : State} (h : (verifyContract p X86.abi 136).pub s₀ s₀') :
    TPub (YVE p .encoded p.pkLen) (lkE p .encoded) s₀ s₀' := by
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
    TPub (YVE p .matrix (matrixKeyBytes p p.pkLen)) (lkE p .matrix) s₀ s₀' := by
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

theorem coreWith_nosp (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) (v : Nat) : NoSp (coreWith p n f v) :=
  NoSp.seq (NoSp.of_all (by rfl)) (NoSp.callPR hsp)

theorem coreWith_fp (p : Params) {n : String} {f : Prog isa} (hsp : noFp f = true) (v : Nat) : noFp (coreWith p n f v) = true :=
  noFp_seq ((by rfl)) (Fp.callPR hsp)

/-- The body never writes `esp`, if its core does not. -/
theorem entry_nosp (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) (kf : KeyForm) :
    NoSp (entryBody p n f kf) := by
  cases kf with
  | encoded => exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (coreWith_nosp p hsp 0)
  | matrix =>
    exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.of_all (by kernel_rfl))
      (NoSp.seq (NoSp.of_all (by rfl)) (Verify.NoSp.ite
        (coreWith_nosp p hsp 1) (NoSp.of_all (by rfl)))))

/-- The body never writes `ebp`, if its core does not. -/
theorem entry_fp (p : Params) {n : String} {f : Prog isa} (hsp : noFp f = true) (kf : KeyForm) :
    noFp (entryBody p n f kf) = true := by
  cases kf with
  | encoded => exact noFp_seq (by kernel_rfl) (coreWith_fp p hsp 0)
  | matrix =>
    exact noFp_seq (by kernel_rfl) (noFp_seq (by kernel_rfl)
      (noFp_seq ((by rfl)) (noFp_ite
        (coreWith_fp p hsp 1) ((by rfl)))))

/-- `vg_mldsa*_verify` never writes `esp`, if its core does not. -/
theorem verifyEntry_nosp (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) :
    NoSp (verifyEntry p n f) := NoSp.leaf (entry_nosp p hsp .encoded)

/-- `vg_mldsa*_verify_prepared_matrix` never writes `esp`, if its core does not. -/
theorem verifyPrepared_nosp (p : Params) {n : String} {f : Prog isa} (hsp : NoSp f) :
    NoSp (verifyPrepared p n f) := NoSp.leaf (entry_nosp p hsp .matrix)

/-- Memory with the arguments `0`, `0x1000`, `0x3000` and `0x10000` at `0x5004`. -/
def satMemV : Mem := fun a => if a = 0x5009 then 0x10 else if a = 0x500d then 0x30 else if a = 0x5012 then 1 else 0

/-- `vg_mldsa{44,65,87}_verify`, calling a core verified against `verifyCoreContract`,
is verified against `verifyContract`. -/
theorem entry_verified
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {n : String} {f : Prog isa}
    (hv : ∀ g < 2, KernelOk f (verifyCoreContract p g X86.abi 96)) (hsp : NoSp f)
    (hfp : noFp f = true) (hst : stackUse f ≤ 96)
    {ht' : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi])
      (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p))) ht').isSome = true) :
    Verified X86.target (verifyEntry p n f) (verifyContract p X86.abi 136) := by
  obtain hF := vfacts hp
  refine Piece.verified (((topLeaf (entry_nosp p hsp .encoded) (entry_fp p hfp .encoded) ((entry_piece hF hv hsp hst tt .encoded).mono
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
        [⟨0x10000, verifyScratchWords mlDsa44 * 8⟩, ⟨0x5004, 16⟩], by sig_sat_check [verifyContract, verifySig,
        X86.abi, X86.argSlots, X86.argVal, X86.argBytes, satState, satMemV]⟩
    · exact ⟨satState satMemV [⟨0, mlDsa65.pkLen⟩, ⟨0x1000, 64⟩, ⟨0x3000, mlDsa65.sigLen⟩]
        [⟨0x10000, verifyScratchWords mlDsa65 * 8⟩, ⟨0x5004, 16⟩], by sig_sat_check [verifyContract, verifySig,
        X86.abi, X86.argSlots, X86.argVal, X86.argBytes, satState, satMemV]⟩
    · exact ⟨satState satMemV [⟨0, mlDsa87.pkLen⟩, ⟨0x1000, 64⟩, ⟨0x3000, mlDsa87.sigLen⟩]
        [⟨0x10000, verifyScratchWords mlDsa87 * 8⟩, ⟨0x5004, 16⟩], by sig_sat_check [verifyContract, verifySig,
        X86.abi, X86.argSlots, X86.argVal, X86.argBytes, satState, satMemV]⟩

/-- `satMemV`, but with the first argument `0x200000`. -/
def satMemM0 : Mem := fun a => if a = 0x5006 then 0x20 else satMemV a

/-- `satMemM0`, with a matrix key at `0x200000`. -/
noncomputable abbrev satMemM (p : Params) : Mem := VG.Proof.MlDsa.publicMem p satMemM0 0x200000

theorem satMemM_lt (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : (0x200000 : Addr).toNat + matrixKeyBytes p p.pkLen ≤ 2 ^ 64 := by
  rcases hp with rfl | rfl | rfl <;> decide

theorem satMemM_holds (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : MatrixPublicKey p (satMemM p) 0x200000 :=
  VG.Proof.MlDsa.publicMem_holds (by have := satMemM_lt hp; simp only [BitVec.reduceToNat] at this; omega_using [this])

theorem prepared_sat (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : ∃ s, (matrixVerifyContract p X86.abi 136).pre s ∧ Room 1024 s := by
  refine ⟨satState (satMemM p) [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x1000, 64⟩, ⟨0x3000, p.sigLen⟩]
    [⟨0x10000, verifyWords p .matrix * 8⟩, ⟨0x5004, 16⟩], ?_, ?room⟩
  case room => rcases hp with rfl | rfl | rfl <;> decide
  have hk := satMemM_holds hp
  have a0 : ∀ τ : State, τ.mem = (satMemM p) → τ.gpr .esp = 0x5000 →
      arg τ 0 = 0x200000 ∧ arg τ 1 = 0x1000 ∧ arg τ 2 = 0x3000 ∧ arg τ 3 = 0x10000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [Mem.readW_congr (m' := satMemM0) fun j hj => VG.Proof.MlDsa.publicMem_low (satMemM_lt hp) ?_]
    all_goals first | kernel_rfl | (revert hj; revert j; decide)
  obtain ⟨b0, b1, b2, b3⟩ := a0 (satState (satMemM p) [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x1000, 64⟩,
    ⟨0x3000, p.sigLen⟩] [⟨0x10000, verifyWords p .matrix * 8⟩, ⟨0x5004, 16⟩]) rfl rfl
  have ag : argAddr (satState (satMemM p) [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x1000, 64⟩,
    ⟨0x3000, p.sigLen⟩] [⟨0x10000, verifyWords p .matrix * 8⟩, ⟨0x5004, 16⟩]) 0 = 0x5004 := rfl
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
theorem prepared_verified
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {n : String} {f : Prog isa}
    (hv : ∀ g < 2, KernelOk f (verifyCoreContract p g X86.abi 96)) (hsp : NoSp f)
    (hfp : noFp f = true) (hst : stackUse f ≤ 96)
    {ht' : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi])
      (.block (setArgs 3 VG.Impl.MlDsa.X86.KeyGen.argRegs (coreArgs p))) ht').isSome = true) :
    Verified X86.target (verifyPrepared p n f) (matrixVerifyContract p X86.abi 136) := by
  obtain hF := vfacts hp
  have hb : Piece (fun s => TPre (YVE p .matrix (matrixKeyBytes p p.pkLen)) s ∧ Holds p .matrix s)
      (TPub (YVE p .matrix (matrixKeyBytes p p.pkLen)) (lkE p .matrix)) (fun s₀ s => s = P0 s₀)
      (fun s₀ s' => Ctx (YVE p .matrix (matrixKeyBytes p p.pkLen)) s₀ s' ∧ VDone p s₀ s') (entryBody p n f .matrix) :=
    have h := entry_piece hF (n := n) hv hsp hst tt .matrix
    { wp := fun s₀ s h₀ ha => h.wp s₀ s h₀.1 ⟨ha, h₀.2⟩
      ct := fun s₀ s₀' h₀ h₀' hq => (h.ct s₀ s₀' h₀.1 h₀'.1 hq).mono
        (fun _ _ ⟨a, a'⟩ => ⟨⟨a, h₀.2⟩, ⟨a', h₀'.2⟩⟩) fun _ _ h => h }
  have hl := Piece.leaf (W (YVE p .matrix (matrixKeyBytes p p.pkLen))) (entry_nosp p hsp .matrix) (entry_fp p hfp .matrix)
    (fun _ hp => ⟨hp.1.E0_big, by have := hp.1.sp'; omega_using [this]⟩)
    (fun _ hp => hp.1.hW) (fun _ _ _ _ hq => hq.1) (hb.mono (fun _ _ _ h => h)
      fun _ _ _ h => ⟨⟨h.1.frame, h.1.esp, h.1.rd, h.1.wr⟩, h.2⟩)
  refine Piece.verified ((hl.pre_mono (fun _ h => mPre_of h) fun _ _ _ _ h => mPub_of h).mono (fun _ _ _ h => h)
    fun s₀ s' h₀ hq => ?_) ((prepared_sat hp).imp fun _ h => h.1)
  obtain ⟨habi, -, -, s, hd, hm, hax⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [matrixVerifyContract, matrixVerifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  rw [sw_app, hax]
  unfold VDone at hd
  simp only [vPk, vMu, vSig, eaddr0] at hd
  exact hd


end

end VG.Proof.MlDsa.X86.VerifyEntry
