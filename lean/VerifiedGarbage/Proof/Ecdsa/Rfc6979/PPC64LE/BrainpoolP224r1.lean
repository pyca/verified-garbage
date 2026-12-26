module

public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Setup
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.PPC64LE.Table
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.PPC64LEComb
public import VerifiedGarbage.Spec.Ecdsa.BrainpoolP224r1
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.BrainpoolP224r1.CombLit
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.PPC64LE.Table
meta import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
meta import VerifiedGarbage.Proof.Weierstrass.Law
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.PPC64LEComb
meta import VerifiedGarbage.Spec.Ecdsa.BrainpoolP224r1
meta import VerifiedGarbage.Proof.Ecdsa.PPC64LE.BrainpoolP224r1.CombLit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Main
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.CombAll
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.PPC64LE.VectorTaintSym
public import VerifiedGarbage.Proof.Framework.PPC64LE.Consts
public import VerifiedGarbage.Proof.Ecdsa.Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.BrainpoolP224r1
public import VerifiedGarbage.Proof.BrainpoolP224r1.PPC64LE.Comb
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Main
meta import VerifiedGarbage.Proof.Ecdsa.PPC64LE.CombAll
meta import VerifiedGarbage.Proof.Framework.PPC64LE.VectorTaintSym
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Consts
meta import VerifiedGarbage.Proof.Ecdsa.Contract
meta import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.Proof.Ecdsa.PPC64LE.BrainpoolP224r1
meta import VerifiedGarbage.Proof.BrainpoolP224r1.PPC64LE.Comb
meta import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.Ecdsa.Generic
public import VerifiedGarbage.Spec.BrainpoolP224r1
public import VerifiedGarbage.TCB.PPC64LE.Isa
public import VerifiedGarbage.Proof.Framework.PowLit
meta import VerifiedGarbage.Spec.Ecdsa.Generic
meta import VerifiedGarbage.Spec.BrainpoolP224r1
meta import VerifiedGarbage.TCB.PPC64LE.Isa
meta import VerifiedGarbage.Proof.Framework.PowLit

/-! ### `Ecdsa.PPC64LE.BrainpoolP224r1.Comb`, which only this module used -/

section

/-! ### `Ecdsa.PPC64LE.BrainpoolP224r1.Contract`, which only this module used -/

section

/-!
# ECDSA signatures over brainpoolP224r1 on PPC64LE: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.BrainpoolP224r1.inst` for PPC64LE, by name:
`vg_ecdsa_brainpoolp224r1_sign(out, d, digest, k, scratch)`, with the arguments in
`r3`–`r7` and the result in `r3` (ELFv2).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE.BrainpoolP224r1

open VG VG.PPC64LE Spec.Weierstrass Spec.Ecdsa

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.BrainpoolP224r1.curve (ofBytes (bytesAt m d 28)) (hashToInt Spec.BrainpoolP224r1.curve (bytesAt m digest 28))
    (ofBytes (bytesAt m k 28))

def signPPC : Contract PPC64LE.isa where
  pre s :=
    let out : Region := ⟨s.gpr .r3, 56⟩
    let d : Region := ⟨s.gpr .r4, 28⟩
    let digest : Region := ⟨s.gpr .r5, 28⟩
    let k : Region := ⟨s.gpr .r6, 28⟩
    let scratch : Region := ⟨s.gpr .r7, 8192⟩
    s.rd = [d, digest, k] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      (s.gpr .r3).toNat + 56 ≤ 2 ^ 64 ∧ (s.gpr .r4).toNat + 28 ≤ 2 ^ 64 ∧ (s.gpr .r5).toNat + 28 ≤ 2 ^ 64 ∧
      (s.gpr .r6).toNat + 28 ≤ 2 ^ 64 ∧ (s.gpr .r7).toNat + 8192 ≤ 2 ^ 64
  post s s' :=
    match sig s.mem (s.gpr .r4) (s.gpr .r5) (s.gpr .r6) with
    | some rs => s'.gpr .r3 = 1 ∧ bytesAt s'.mem (s.gpr .r3) 56 = encode Spec.BrainpoolP224r1.curve rs
    | none => s'.gpr .r3 = 0 ∧ bytesAt s'.mem (s.gpr .r3) 56 = List.replicate 56 0
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧
    s₁.gpr .r5 = s₂.gpr .r5 ∧ s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7

end VG.Proof.Ecdsa.PPC64LE.BrainpoolP224r1

end

end

/-!
# ECDSA signatures over brainpoolP224r1 by the comb on PPC64LE: `Verified`

`vg_ecdsa_brainpoolp224r1_sign` with `[k]G` by the seven-bit comb, whose table is a
read-only constant (`Abi.withConsts`): `combSign_ok`, from `signWith_ok` and
the comb as the generator; `combSign_ct`, by `taint_decide` with the
table's address public; and the contract with the table.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE.BrainpoolP224r1

open VG VG.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.Weierstrass.PPC64LE Spec.Weierstrass
open VG.Proof.Weierstrass.PPC64LE.TComb

/-- The tables of constants the signature reads: the comb's, and the setup's
(`Cfg.constsK`). -/
abbrev sK : List (String × List (BitVec 64)) := brainpoolp224r1CombConsts ++ brainpoolp224r1.constsK

theorem sK_eq : sK = [(brainpoolp224r1Comb.tsym, brainpoolp224r1CombWords), (brainpoolp224r1.constSym, brainpoolp224r1.constTbl)] := rfl

theorem pre_of {s : State} (h : signPPC.pre (stripConsts sK s)) (hk : ConstsOk sK 0 s) :
    Pre brainpoolp224r1 s (constRegs sK s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨hk.rd_strip h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, 
    tbl_of_consts hk (List.mem_append_right _ (List.mem_singleton_self _)) (hk.disjoint_wr
      (List.mem_append_right _ (List.mem_singleton_self _)) (by
        show (⟨s.gpr .r7, size⟩ : Region) ∈ (stripConsts sK s).wr
        rw [h2]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)))⟩

theorem post_of {s s' : State} (h : SignPost brainpoolp224r1 s s') : signPPC.post s s' := by
  unfold SignPost at h
  show match sig s.mem (s.gpr .r4) (s.gpr .r5) (s.gpr .r6) with
    | some rs => s'.gpr .r3 = 1 ∧ Spec.Ecdsa.bytesAt s'.mem (s.gpr .r3) 56 = Spec.Ecdsa.encode Spec.BrainpoolP224r1.curve rs
    | none => s'.gpr .r3 = 0 ∧ Spec.Ecdsa.bytesAt s'.mem (s.gpr .r3) 56 = List.replicate 56 0
  revert h
  generalize hq : sig s.mem (s.gpr .r4) (s.gpr .r5) (s.gpr .r6) = q
  rw [show Spec.Ecdsa.signWith brainpoolp224r1.C (ofBytes (Spec.Ecdsa.bytesAt s.mem (s.gpr .r4) brainpoolp224r1.C.len))
      (Spec.Ecdsa.hashToInt brainpoolp224r1.C (Spec.Ecdsa.bytesAt s.mem (s.gpr .r5) brainpoolp224r1.C.len))
      (ofBytes (Spec.Ecdsa.bytesAt s.mem (s.gpr .r6) brainpoolp224r1.C.len)) = sig s.mem (s.gpr .r4) (s.gpr .r5) (s.gpr .r6)
    from rfl, hq]
  rcases q with _ | rs <;> exact id

/-- A state satisfying the precondition (without the table). -/
def satState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 0x3000 | .r6 => 0x4000 | .r7 => 0x8000 | _ => 0
  lr := 0
  sp := 0x20000
  mem _ := 0
  rd := [⟨0x2000, 28⟩, ⟨0x3000, 28⟩, ⟨0x4000, 28⟩]
  wr := [⟨0x1000, 56⟩, ⟨0x8000, 8192⟩]

/-- The contract as the proof states it implies the signature's (without the table). -/
theorem signPPC_implies : signPPC.Implies (Proof.Ecdsa.Instance.signContract Spec.Ecdsa.BrainpoolP224r1.inst PPC64LE.abi) :=
    { pre := by
        sig_implies_pre [Spec.Ecdsa.BrainpoolP224r1.inst, Proof.Ecdsa.Instance.signContract, Proof.Ecdsa.Instance.signSig,
          Spec.BrainpoolP224r1.curve, Spec.Ecdsa.scratchWords, signPPC, sig, PPC64LE.abi, PPC64LE.argRegs]
      post := by
        intro s s' _ h
        sig_post [Spec.Ecdsa.BrainpoolP224r1.inst, Proof.Ecdsa.Instance.signContract, Proof.Ecdsa.Instance.signSig,
          Spec.BrainpoolP224r1.curve, Spec.Ecdsa.scratchWords, signPPC, sig, PPC64LE.abi, PPC64LE.argRegs]
        simp only [signPPC, sig, Spec.BrainpoolP224r1.curve] at h
        revert h
        generalize Spec.Ecdsa.signWith _ _ _ _ = q
        rcases q with _ | rs <;> exact fun h => ⟨by rw [h.1]; rfl, h.2⟩
      pub := by
        sig_implies_pub [Spec.Ecdsa.BrainpoolP224r1.inst, Proof.Ecdsa.Instance.signContract, Proof.Ecdsa.Instance.signSig,
          Spec.BrainpoolP224r1.curve, Spec.Ecdsa.scratchWords, signPPC, sig, PPC64LE.abi, PPC64LE.argRegs]
      sat := by
        sig_implies_sat [Spec.Ecdsa.BrainpoolP224r1.inst, Proof.Ecdsa.Instance.signContract, Proof.Ecdsa.Instance.signSig,
          Spec.BrainpoolP224r1.curve, Spec.Ecdsa.scratchWords, signPPC, sig, PPC64LE.abi, PPC64LE.argRegs]
          [satState] using satState }


/-- The signature's contract with its tables, as the proof states it. -/
abbrev signPC : Contract isa := signPPC.withTables sK

theorem combSign_ok (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (hI : Weierstrass.PPC64LE.InvSounds) (s : State) (hs : signPC.pre s) :
    ∃ t s', Exec isa signBrainpoolP224r1Comb s t s' ∧ abiPreserved s s' ∧ signPC.post s s' := by
  obtain ⟨hp, hk⟩ := hs
  obtain ⟨t, s', he, K, hpost⟩ := Tab.sign_okK brainpoolp224r1_ok hI (by decide) hL
    (Proof.BrainpoolP224r1.PPC64LE.comb_generator_ok hL) (pre_of hp hk) hk (List.mem_append_left _ (List.mem_singleton_self _))
  exact ⟨t, s', he, K, post_of hpost⟩

theorem combSign_ct : ConstantTime isa signPC.pre signPC.pub signBrainpoolP224r1Comb :=
  VG.Taint.constantTime (A := vectorTaintSym [brainpoolp224r1Comb.tsym, brainpoolp224r1.constSym])
    (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7])
    (fun _ _ _ _ ⟨⟨hsp, h3, h4, h5, h6, h7⟩, sy⟩ => ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7⟩, fun n hn => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact sy _ (List.mem_append_left _ (List.mem_singleton_self _))
        · exact sy _ (List.mem_append_right _ (List.mem_singleton_self _))⟩)
    (by taint_decide)

/-- The memory of the witnesses with the tables: the comb's at `0x100000`,
the setup's at `0x200000` (irreducible: unfolding it in a definitional check
would evaluate the tables). -/
@[irreducible] def sSatMem2 : Mem := constMem2 0x100000 brainpoolp224r1CombWords 0x200000 brainpoolp224r1.constTbl

theorem sSatMem2_held₁ : ∀ i < brainpoolp224r1CombWords.length,
    sSatMem2.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp224r1CombWords.getD i 0 := by
  unfold sSatMem2
  exact constMem2_held₁ _ _ _ _ (by rw [Proof.BrainpoolP224r1.PPC64LE.comb_words_length]; decide) (by rw [constTbl_length]; decide)

theorem sSatMem2_held₂ : ∀ i < brainpoolp224r1.constTbl.length,
    sSatMem2.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp224r1.constTbl.getD i 0 := by
  unfold sSatMem2
  exact constMem2_held₂ _ _ _ _ (by rw [constTbl_length]; decide)

/-- The addresses of the witness's tables. -/
def sSyms (n : String) : Addr := if n = brainpoolp224r1.constSym then 0x200000 else 0x100000

/-- A state satisfying the precondition with the tables. -/
def combSatC : State where
  gpr := satState.gpr
  lr := satState.lr
  sp := satState.sp
  mem := sSatMem2
  rd := satState.rd ++ [⟨0x100000, 8 * 4672⟩, ⟨0x200000, 8 * (17 * 4)⟩]
  wr := satState.wr
  syms := sSyms

theorem combSign_sat :
    (Proof.Ecdsa.Instance.signContract Spec.Ecdsa.BrainpoolP224r1.inst (abi.withConsts sK)).pre combSatC := by
  have hl₁ := Proof.BrainpoolP224r1.PPC64LE.comb_words_length
  have hl₂ := constTbl_length brainpoolp224r1
  have held₁ := sSatMem2_held₁
  have held₂ := sSatMem2_held₂
  rw [sK_eq]
  obtain ⟨W₁, eW₁⟩ : ∃ W, brainpoolp224r1CombWords = W := ⟨_, rfl⟩
  obtain ⟨W₂, eW₂⟩ : ∃ W, brainpoolp224r1.constTbl = W := ⟨_, rfl⟩
  rw [eW₁] at hl₁ held₁ ⊢
  rw [eW₂] at hl₂ held₂ ⊢
  generalize e : combSatC = s
  sig_pre [Spec.Ecdsa.BrainpoolP224r1.inst, Proof.Ecdsa.Instance.signContract, Proof.Ecdsa.Instance.signSig,
    Spec.BrainpoolP224r1.curve, Spec.Ecdsa.scratchWords, abi, argRegs, Abi.withConsts, Abi.constRegions, Abi.constsHeld,
    stackBelow]
  subst e
  rw [hl₁, hl₂]
  refine ⟨rfl, fun i hi => ?_, fun i hi => ?_, by decide, fun r hr => ?_, by decide, fun r hr => ?_, by decide,
    by decide, ?_⟩
  · show sSatMem2.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = _
    exact held₁ i (by rw [hl₁]; exact hi)
  · show sSatMem2.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = _
    exact held₂ i (by rw [hl₂]; exact hi)
  · change r ∈ satState.wr at hr
    simp only [satState, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · change r ∈ satState.wr at hr
    simp only [satState, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl

theorem signPC_implies :
    signPC.Implies (Proof.Ecdsa.Instance.signContract Spec.Ecdsa.BrainpoolP224r1.inst (abi.withConsts sK)) :=
  withTables_implies signPPC_implies ⟨combSatC, combSign_sat⟩

theorem combSign_verified (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (hI : Weierstrass.PPC64LE.InvSounds) :
    Verified PPC64LE.target signBrainpoolP224r1Comb
      (Proof.Ecdsa.Instance.signContract Spec.Ecdsa.BrainpoolP224r1.inst (PPC64LE.abi.withConsts sK)) :=
  Verified.of_correct (combSign_ok hL hI) combSign_ct signPC_implies

end VG.Proof.Ecdsa.PPC64LE.BrainpoolP224r1

end

end

/-! # Deterministic ECDSA on PPC64LE: brainpoolP224r1

Its signature with a given `k` (`brainpoolp224r1Core`), as the proof's curve (`brainpoolp224r1R`), the
taint checks of the blocks that depend on it (`brainpoolp224r1_blk`), and the signature
with the HMAC of a table (`brainpoolp224r1T_verified`). -/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.PPC64LE

open VG VG.PPC64LE

/-- `vg_ecdsa_brainpoolp224r1_sign`, with `[k]G` by the comb, and brainpoolP224r1's group law `hL`. -/
def brainpoolp224r1Core (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (hI : Weierstrass.PPC64LE.InvSounds) : Core where
  E := Spec.Ecdsa.BrainpoolP224r1.inst
  cs := Proof.Ecdsa.PPC64LE.BrainpoolP224r1.sK
  C := Impl.Ecdsa.PPC64LE.signBrainpoolP224r1Comb
  N := "vg_ecdsa_brainpoolp224r1_sign_k"
  V := (Proof.Ecdsa.PPC64LE.BrainpoolP224r1.combSign_verified hL hI).1
  ct := (Proof.Ecdsa.PPC64LE.BrainpoolP224r1.combSign_verified hL hI).2.1
  d := by lit_decide

theorem brainpoolp224r1_nBits : Spec.Ecdsa.nBits Spec.BrainpoolP224r1.curve = 224 := by
  show Spec.BrainpoolP224r1.curve.n.log2 + 1 = 224
  have h₁ : 223 ≤ Spec.BrainpoolP224r1.curve.n.log2 := (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h₂ : Spec.BrainpoolP224r1.curve.n.log2 < 224 := (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h₁, h₂]

/-! ## The curve's blocks, and the signature with the HMAC of a table -/

theorem brainpoolp224r1_sizes : (Spec.BrainpoolP224r1.curve.len = 24 ∨ Spec.BrainpoolP224r1.curve.len = 28 ∨ Spec.BrainpoolP224r1.curve.len = 32 ∨ Spec.BrainpoolP224r1.curve.len = 40 ∨ Spec.BrainpoolP224r1.curve.len = 48 ∨ Spec.BrainpoolP224r1.curve.len = 64) ∧
    4 = (Spec.BrainpoolP224r1.curve.len + 7) / 8 ∧ Spec.Ecdsa.nBits Spec.BrainpoolP224r1.curve = 8 * Spec.BrainpoolP224r1.curve.len ∧ 2 ^ (8 * Spec.BrainpoolP224r1.curve.len) < 2 * Spec.BrainpoolP224r1.curve.n :=
  ⟨by decide, by decide, by rw [brainpoolp224r1_nBits]; decide, by decide +kernel⟩

theorem brainpoolp224r1_sh : 0 = 8 * Spec.BrainpoolP224r1.curve.len - Spec.Ecdsa.nBits Spec.BrainpoolP224r1.curve := by rw [brainpoolp224r1_nBits]; decide

theorem brainpoolp224r1_blk : RfcT (cfgC 4 28 false 0 Spec.BrainpoolP224r1.curve.n) := by rfcT_decide

/-- brainpoolP224r1, with the group law `hL`. -/
def brainpoolp224r1R (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (hI : Weierstrass.PPC64LE.InvSounds) : RfcCurve where
  C := brainpoolp224r1Core hL hI
  w := 4
  big := false
  sizes := brainpoolp224r1_sizes
  sh := 0
  sh_eq := brainpoolp224r1_sh

/-- `vg_ecdsa_brainpoolp224r1_sign`, with the tables of `vs`, meets `TableInstance.signContract`. -/
theorem brainpoolp224r1T_verified (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (hI : Weierstrass.PPC64LE.InvSounds) (vs : List Proof.HmacTable.PPC64LE.HVar)
    (hv : OK vs ∧ "VG_BRAINPOOLP224R1_HCOMB" ∉ Proof.HmacTable.PPC64LE.names vs ∧
      "VG_BRAINPOOLP224R1_FRAME_CONSTS" ∉ Proof.HmacTable.PPC64LE.names vs) :
    Verified PPC64LE.target (signCodeT (brainpoolp224r1R hL hI) Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1.tries vs)
      (specK Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1 Proof.Ecdsa.PPC64LE.BrainpoolP224r1.sK vs) :=
  signT_verified ⟨rfl, by decide, by decide⟩ brainpoolp224r1_blk rfl hv.1
    (sat_two hv.1 Proof.Ecdsa.PPC64LE.BrainpoolP224r1.sSatMem2 hv.2.1 hv.2.2 (by decide)
      (by rw [Proof.BrainpoolP224r1.PPC64LE.comb_words_length]; decide)
      (by rw [Proof.Ecdsa.PPC64LE.constTbl_length]; decide)
      Proof.Ecdsa.PPC64LE.BrainpoolP224r1.sSatMem2_held₁ Proof.Ecdsa.PPC64LE.BrainpoolP224r1.sSatMem2_held₂ (by decide) rfl)

/-- A state meeting `vg_ecdsa_brainpoolp224r1_sign`'s contract with the 56 bytes of a frame record more. -/
theorem brainpoolp224r1T_sat56 (vs : List Proof.HmacTable.PPC64LE.HVar)
    (hv : OK vs ∧ "VG_BRAINPOOLP224R1_HCOMB" ∉ Proof.HmacTable.PPC64LE.names vs ∧
      "VG_BRAINPOOLP224R1_FRAME_CONSTS" ∉ Proof.HmacTable.PPC64LE.names vs) :
    ∃ s, (specK56 Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1 Proof.Ecdsa.PPC64LE.BrainpoolP224r1.sK vs).pre s :=
  sat_two56 hv.1 Proof.Ecdsa.PPC64LE.BrainpoolP224r1.sSatMem2 hv.2.1 hv.2.2 (by decide)
      (by rw [Proof.BrainpoolP224r1.PPC64LE.comb_words_length]; decide)
      (by rw [Proof.Ecdsa.PPC64LE.constTbl_length]; decide)
      Proof.Ecdsa.PPC64LE.BrainpoolP224r1.sSatMem2_held₁ Proof.Ecdsa.PPC64LE.BrainpoolP224r1.sSatMem2_held₂ (by decide) rfl

end VG.Proof.Ecdsa.Rfc6979.PPC64LE
