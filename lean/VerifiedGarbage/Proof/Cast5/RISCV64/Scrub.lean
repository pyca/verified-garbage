module

public import VerifiedGarbage.Impl.Cast5.RISCV64.FbFinal
public import VerifiedGarbage.Impl.Cast5.RISCV64.Fn
public import VerifiedGarbage.Proof.Cast5.CfbFinal
public import VerifiedGarbage.Proof.Cast5.RISCV64.EcbVerified
public import VerifiedGarbage.Proof.Cast5.RISCV64.KeyVerified
public import VerifiedGarbage.Proof.Cast5.RISCV64.ModesVerified
public import VerifiedGarbage.Proof.Cast5.Rounds
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Modes.RISCV64.SeqFinal
public import VerifiedGarbage.Spec.Cast5.Cbc
public import VerifiedGarbage.Spec.Cast5.Cfb
public import VerifiedGarbage.Spec.Cast5.CfbFinal
public import VerifiedGarbage.Spec.Cast5.Contract
public import VerifiedGarbage.Spec.Cast5.Ofb
public import VerifiedGarbage.Spec.Cast5.OfbFinal
import VerifiedGarbage.Proof.Aes.ScrubLocal
import VerifiedGarbage.Proof.Cast5.RISCV64.FbFinalLit
import VerifiedGarbage.Proof.Cast5.ScrubLocal
import VerifiedGarbage.Proof.Cast5.Table
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Cast5.RISCV64.FbFinal
meta import VerifiedGarbage.Proof.Cast5.CfbFinal
meta import VerifiedGarbage.Proof.Cast5.RISCV64.FbFinalLit
meta import VerifiedGarbage.Proof.Cast5.RISCV64.ModesVerified
meta import VerifiedGarbage.Proof.Cast5.Table
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Modes.RISCV64.SeqFinal
meta import VerifiedGarbage.Spec.Cast5.CfbFinal
meta import VerifiedGarbage.Spec.Cast5.OfbFinal

/-!
# CAST5-CFB64 and CAST5-OFB of a message's last piece on RISC-V meet their contracts

`modeFn` (`ModesVerified.lean`) of the modes' CFB and OFB over a message's
last piece (`Proof.Modes.RISCV64.cfbEncFinal_wp`, `cfbDecFinal_wp`,
`ofbFinal_wp`) over CAST5's encryption core (`Mode.dirCoreSpec`) meet the
contracts with the count of rounds (`Proof.Cast5.cfbEncryptFinalRoundsContract`,
…, `Proof.Cast5.ofbFinalRoundsContract`) with `stack := 128`,
the whole-block functions' frame, under the calling convention with the
table, as the whole-block functions do: the proof's contract (`finalPC`) is
`finalP` for the state without the table's region, whose precondition, with
the data `len` bytes, is `seq`'s for the data a byte at a time (`byteMode`).
Constant time as the whole-block functions.
-/

@[expose] public section

namespace VG.Proof.Cast5.RISCV64.Modes

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Cast5.RISCV64 VG.Impl.Modes
open VG.Impl.Cast5 (s1234Sym s1234 ecbConsts)
open VG.Proof.Modes.RISCV64 (SeqPre byteMode)
open VG.Proof.Cast5.RISCV64.Mode (dirCoreSpec KeyArgs layout)
open VG.Proof.Cast5.RISCV64 (modePub modes_agree s1234_len ecbSatMem ecbSatMem_held ecbConsts_eq)

/-- A final function on RISC-V, with its frame below the stack pointer, the
data `len` bytes, and the postcondition `post`. -/
def finalP (post : State → State → Prop) : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .a0, 128⟩
    let iv : Region := ⟨s.gpr .a2, 8⟩
    let data : Region := ⟨s.gpr .a3, (s.gpr .a4).toNat⟩
    let stack : Region := ⟨s.sp - frameBytes, frameBytes⟩
    s.rd = [key] ∧ s.wr = [iv, data] ∧
      key.Disjoint iv ∧ key.Disjoint data ∧ iv.Disjoint data ∧
      (s.gpr .a0).toNat + 128 ≤ 2 ^ 64 ∧ (s.gpr .a2).toNat + 8 ≤ 2 ^ 64 ∧
      (s.gpr .a3).toNat + (s.gpr .a4).toNat ≤ 2 ^ 64 ∧
      s.sp.toNat % 16 = 0 ∧ frameBytes ≤ s.sp.toNat ∧ stack.Disjoint key ∧ stack.Disjoint iv ∧
      stack.Disjoint data ∧ ((s.gpr .a1).toNat = 12 ∨ (s.gpr .a1).toNat = 16)
  post := post
  pub := argPub

/-- `finalP`, with the table. -/
def finalPC (post : State → State → Prop) : Contract isa where
  pre s := (finalP post).pre (stripConsts ecbConsts s) ∧ ConstsOk ecbConsts frameBytes s
  post := post
  pub := modePub

/-- The final functions' postconditions. -/
def encFinalPost (s s' : State) : Prop :=
  Spec.Cfb.EncryptFinal (Spec.Cast5.cipher (keyOf s) (rounds s)) 8 s.mem s'.mem (s.gpr .a2) (s.gpr .a3)
    (s.gpr .a4).toNat
def decFinalPost (s s' : State) : Prop :=
  Spec.Cfb.DecryptFinal (Spec.Cast5.cipher (keyOf s) (rounds s)) 8 s.mem s'.mem (s.gpr .a2) (s.gpr .a3)
    (s.gpr .a4).toNat
def ofbFinalPost (s s' : State) : Prop :=
  Spec.Ofb.CryptFinal (Spec.Cast5.cipher (keyOf s) (rounds s)) 8 s.mem s'.mem (s.gpr .a2) (s.gpr .a3)
    (s.gpr .a4).toNat

section
variable {post : State → State → Prop} {s s₁ : State} (hs : (finalPC post).pre s) (h₁ : Shifted s s₁)
include hs

theorem roundsF_of : rounds s = 12 ∨ rounds s = 16 := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hn⟩, -⟩ := hs
  exact hn

include h₁

theorem seqPreF_of (up : Bool) {n : Nat} : SeqPre (dirCore up n) byteMode s₁ := by
  obtain ⟨⟨-, hwr, -, -, dVD, -, fV, fD, al, sp, -, dSV, dSD, -⟩, -⟩ := hs
  simp only [stripConsts_gpr, stripConsts_wr, stripConsts_sp] at hwr dVD fV fD al sp dSV dSD
  have eS : Proof.Modes.RISCV64.scrRegion (dirCore up n) (Proof.Modes.RISCV64.Fb s₁ (dirCore up n)) =
      ⟨s.sp - frameBytes, frameBytes⟩ := by
    simp only [Proof.Modes.RISCV64.scrRegion, Proof.Modes.RISCV64.Fb, h₁.sp]; rfl
  have eV : Proof.Modes.RISCV64.ivR s₁ (dirCore up n) = ⟨s.gpr .a2, 8⟩ := by
    simp only [Proof.Modes.RISCV64.ivR, Proof.Modes.RISCV64.P, h₁.a1]; rfl
  have eD : Proof.Modes.RISCV64.dataRegion (Proof.Modes.RISCV64.Dp s₁) byteMode.step (Proof.Modes.RISCV64.N s₁) =
      ⟨s.gpr .a3, (s.gpr .a4).toNat⟩ := by
    simp only [Proof.Modes.RISCV64.dataRegion, Proof.Modes.RISCV64.Dp, Proof.Modes.RISCV64.N, h₁.a2, h₁.a3,
      byteMode, Nat.one_mul]
  have hwr₁ : s₁.wr = [⟨s.gpr .a2, 8⟩, ⟨s.gpr .a3, (s.gpr .a4).toNat⟩] := by rw [h₁.wr, hwr]
  refine ⟨by rw [h₁.sp]; exact al, by rw [h₁.sp]; exact sp, by rw [eV, hwr₁]; simp,
    fun _ => by rw [eV, hwr₁]; simp,
    by simp only [Proof.Modes.RISCV64.P, h₁.a1]; exact fV, by rw [eD, hwr₁]; simp,
    by simp only [Proof.Modes.RISCV64.Dp, Proof.Modes.RISCV64.N, h₁.a2, h₁.a3, byteMode, Nat.one_mul]; exact fD,
    by rw [eD, eS]; exact dSD.symm, by rw [eV, eS]; exact dSV.symm, fun _ => by rw [eV, eD]; exact dVD,
    ⟨by decide, show 1 ≤ 8 by decide⟩, layout up n⟩

theorem keyArgsF_of (up : Bool) {n : Nat} :
    KeyArgs s₁ (Proof.Modes.RISCV64.wrs0 (dirCore up n) byteMode s₁) (keyOf s) := by
  obtain ⟨⟨hrd, hwr, -, dKD, -, fK, -, -, -, -, dSK, -, -, -⟩, hk⟩ := hs
  simp only [stripConsts_gpr, stripConsts_wr, stripConsts_sp] at hrd hwr dKD fK dSK
  have trd : (⟨s.syms s1234Sym, 4096⟩ : Region) ∈ s.rd := s1234_len ▸ ConstsOk.rd1 hk
  have twr : ∀ r ∈ s.wr, Region.Disjoint ⟨s.syms s1234Sym, 4096⟩ r := s1234_len ▸ ConstsOk.wr1 hk
  have tst : Region.Disjoint ⟨s.syms s1234Sym, 4096⟩ ⟨s.sp - frameBytes, frameBytes⟩ := by
    have := (hk.2.2.1 _ List.mem_cons_self).2.2 ⟨s.sp - BitVec.ofNat 64 frameBytes, frameBytes⟩ (by
      simp [abi, stackBelow])
    simp only [s1234_len] at this; exact this
  have ews : Proof.Modes.RISCV64.wrs0 (dirCore up n) byteMode s₁ =
      [⟨s.gpr .a3, (s.gpr .a4).toNat⟩, ⟨s.sp - frameBytes, frameBytes⟩] := by
    simp only [Proof.Modes.RISCV64.wrs0, Proof.Modes.RISCV64.wrs, Proof.Modes.RISCV64.dataRegion,
      Proof.Modes.RISCV64.scrRegion, Proof.Modes.RISCV64.Dp, Proof.Modes.RISCV64.N, Proof.Modes.RISCV64.Fb,
      h₁.a2, h₁.a3, h₁.sp, byteMode, Nat.one_mul]
    rfl
  refine ⟨by rw [h₁.mem, h₁.a0], ?_, by rw [h₁.a0]; exact fK, fun r hr => ?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · rw [h₁.rd, h₁.wr, Mode.keyR, h₁.a0]
    exact List.mem_append_left _ (stripConsts_rd_mem (by rw [hrd]; simp))
  · rw [ews] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [Mode.keyR, h₁.a0]; exact dKD
    · rw [Mode.keyR, h₁.a0]; exact dSK.symm
  · rw [h₁.rd, h₁.wr, Mode.tblR, h₁.syms]; exact List.mem_append_left _ trd
  · rw [h₁.syms]; exact ConstsOk.aligned hk List.mem_cons_self
  · rw [h₁.mem, h₁.syms]; exact ConstsOk.held1 hk
  · rw [ews] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [Mode.tblR, h₁.syms]; exact twr _ (by rw [hwr]; simp)
    · rw [Mode.tblR, h₁.syms]; exact tst

end

/-- The final functions' arguments from the modes' proof, in the functions'
terms. -/
theorem argsF_eq {s s₁ : State} (h₁ : Shifted s s₁) :
    Proof.Modes.RISCV64.P s₁ = s.gpr .a2 ∧ Proof.Modes.RISCV64.Dp s₁ = s.gpr .a3 ∧
      Proof.Modes.RISCV64.N s₁ = (s.gpr .a4).toNat :=
  ⟨h₁.a1, h₁.a2, by simp only [Proof.Modes.RISCV64.N, h₁.a3]⟩

theorem cfbEncryptFinal_correct (s : State) (hs : (finalPC encFinalPost).pre s) :
    ∃ t s', Exec isa cfbEncryptFinal s t s' ∧ abiPreserved s s' ∧ encFinalPost s s' := by
  refine modeFn_wp (roundsF_of hs) fun s₁ h₁ => WP.mono (Proof.Modes.RISCV64.cfbEncFinal_wp
    (dirCoreSpec true _ (roundsF_of hs)) (seqPreF_of hs h₁ true) (keyArgsF_of hs h₁ true))
    fun s' ⟨h1, h2, _⟩ => ⟨h₁.abi h1, ?_⟩
  obtain ⟨e1, e2, e3⟩ := argsF_eq h₁
  simp only [dirCore, dirCoreSpec, inlineCore, Proof.Cast5.dirCipher, ↓reduceIte] at h2
  rw [e1, e2, e3, h₁.mem] at h2
  exact h2

theorem cfbDecryptFinal_correct (s : State) (hs : (finalPC decFinalPost).pre s) :
    ∃ t s', Exec isa cfbDecryptFinal s t s' ∧ abiPreserved s s' ∧ decFinalPost s s' := by
  refine modeFn_wp (roundsF_of hs) fun s₁ h₁ => WP.mono (Proof.Modes.RISCV64.cfbDecFinal_wp
    (dirCoreSpec true _ (roundsF_of hs)) (seqPreF_of hs h₁ true) (keyArgsF_of hs h₁ true))
    fun s' ⟨h1, h2, _⟩ => ⟨h₁.abi h1, ?_⟩
  obtain ⟨e1, e2, e3⟩ := argsF_eq h₁
  simp only [dirCore, dirCoreSpec, inlineCore, Proof.Cast5.dirCipher, ↓reduceIte] at h2
  rw [e1, e2, e3, h₁.mem] at h2
  exact h2

theorem ofbFinal_correct (s : State) (hs : (finalPC ofbFinalPost).pre s) :
    ∃ t s', Exec isa ofbFinal s t s' ∧ abiPreserved s s' ∧ ofbFinalPost s s' := by
  refine modeFn_wp (roundsF_of hs) fun s₁ h₁ => WP.mono (Proof.Modes.RISCV64.ofbFinal_wp
    (dirCoreSpec true _ (roundsF_of hs)) (seqPreF_of hs h₁ true) (keyArgsF_of hs h₁ true))
    fun s' ⟨h1, h2, _⟩ => ⟨h₁.abi h1, ?_⟩
  obtain ⟨e1, e2, e3⟩ := argsF_eq h₁
  simp only [dirCore, dirCoreSpec, inlineCore, Proof.Cast5.dirCipher, ↓reduceIte] at h2
  rw [e1, e2, e3, h₁.mem] at h2
  exact h2

/-! ## Constant time -/

theorem cfbEncryptFinal_constantTime (pre : State → Prop) : ConstantTime isa pre modePub cfbEncryptFinal :=
  VG.Taint.constantTime (A := taintSym [s1234Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4])
    (fun _ _ _ _ hp => modes_agree _ _ hp) (by taint_decide)

theorem cfbDecryptFinal_constantTime (pre : State → Prop) : ConstantTime isa pre modePub cfbDecryptFinal :=
  VG.Taint.constantTime (A := taintSym [s1234Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4])
    (fun _ _ _ _ hp => modes_agree _ _ hp) (by taint_decide)

theorem ofbFinal_constantTime (pre : State → Prop) : ConstantTime isa pre modePub ofbFinal :=
  VG.Taint.constantTime (A := taintSym [s1234Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4])
    (fun _ _ _ _ hp => modes_agree _ _ hp) (by taint_decide)

/-! ## The contracts -/

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post' : sig.Post abi.ptrBits}
  {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {post : State → State → Prop}

/-- A final function's contract with the table, from `finalP`'s implying it
without. -/
theorem final_implies_consts (h : (finalP post).Implies (sig.contract abi pre post' true frameBytes leak))
    (hpost : ∀ s s', post s s' → post (stripConsts ecbConsts s) s')
    (hsat : ∃ s, (sig.contract (abi.withConsts ecbConsts) pre post' true frameBytes leak).pre s) :
    (finalPC post).Implies (sig.contract (abi.withConsts ecbConsts) pre post' true frameBytes leak) where
  pre s hs := ⟨h.pre _ (pre_consts.mp hs).1, (pre_consts.mp hs).2⟩
  post s s' hs hp := post_consts.mpr (post_stripConsts.mp (h.post (stripConsts ecbConsts s) s'
    (pre_consts.mp hs).1 (hpost s s' hp)))
  pub s₁ s₂ h₁ h₂ hp := by
    have a := h.pub (stripConsts ecbConsts s₁) (stripConsts ecbConsts s₂) (pre_consts.mp h₁).1
      (pre_consts.mp h₂).1 (pub_stripConsts.mpr (pub_consts.mp hp).1)
    obtain ⟨hsp, e0, e1, e2, e3, e4⟩ := a
    exact ⟨hsp, by simp only [stripConsts_gpr] at e0 e1 e2 e3 e4; simp [e0, e1, e2, e3, e4],
      (pub_consts.mp hp).2 _ List.mem_cons_self⟩
  sat := hsat

end

/-- `finalP`'s precondition and public data follow from the contract's, and
the contract's postcondition from `finalP`'s, with the table, as
`ModesVerified.lean`'s `mode_implies` for the whole-block functions. `ls`
unfolds the contract and its signature. -/
local macro "final_implies " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine final_implies_consts
    { pre := by
        intro s h
        sig_pre [$ls,*, abi, argRegs, stackBelow] at h
        obtain ⟨al, sp, hrd, hwr, dKV, dKD, dVD, dSK, dSV, dSD, fK, fV, fD, hn⟩ := h
        exact ⟨hrd, hwr, dKV, dKD, dVD, fK, fV, fD, al, sp, dSK, dSV, dSD, hn⟩
      post := fun s s' _ h => by sig_post [$ls,*, abi, argRegs]; exact h
      pub := by sig_implies_pub [$ls,*, abi, argRegs, argPub]
      sat := by sig_implies_sat [$ls,*, abi, argRegs, stackBelow] [modeSat] using modeSat }
    (fun _ _ h => h) ⟨modeSatC, ?_⟩
  have hl : s1234.length = 512 := by rw [Impl.Cast5.s1234, table_length]
  have held := ecbSatMem_held
  rw [ecbConsts_eq]
  generalize s1234 = W at hl held ⊢
  generalize e : modeSatC = s
  sig_pre [$ls,*, abi, argRegs, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  subst e
  rw [hl]
  repeat' apply And.intro
  all_goals first
    | exact fun i hi => held i (by rw [hl]; exact hi)
    | rfl
    | decide
    | exact Or.inr rfl
    | exact Region.disjoint_of_sep (by decide)
    | (intro r hr
       change r ∈ [(⟨0x2000, 8⟩ : Region), ⟨0x3000, 0⟩] at hr
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
       -- (A `rfl` pattern in a macro names a new variable, by hygiene.)
       rcases hr with hr | hr <;> (subst hr; exact Region.disjoint_of_sep (by decide)))))

theorem cfbEncFinal_implies : (finalPC encFinalPost).Implies
    (Proof.Cast5.cfbEncryptFinalRoundsContract (abi.withConsts ecbConsts) frameBytes) := by
  final_implies [Proof.Cast5.cfbEncryptFinalRoundsContract, Spec.Cast5.cfbFinalSig, Spec.Cast5.cfbFinalPre,
    Proof.Cast5.cfbEncFinalPost, encFinalPost]

theorem cfbDecFinal_implies : (finalPC decFinalPost).Implies
    (Proof.Cast5.cfbDecryptFinalRoundsContract (abi.withConsts ecbConsts) frameBytes) := by
  final_implies [Proof.Cast5.cfbDecryptFinalRoundsContract, Spec.Cast5.cfbFinalSig, Spec.Cast5.cfbFinalPre,
    Proof.Cast5.cfbDecFinalPost, decFinalPost]

theorem ofbFinal_implies : (finalPC ofbFinalPost).Implies
    (Proof.Cast5.ofbFinalRoundsContract (abi.withConsts ecbConsts) frameBytes) := by
  final_implies [Proof.Cast5.ofbFinalRoundsContract, Spec.Cast5.ofbFinalSig, Spec.Cast5.ofbFinalPre,
    Proof.Cast5.ofbFinalPost, ofbFinalPost]

/-! ## Verified -/

theorem cfbEncryptFinal_verified : Verified target cfbEncryptFinal
    (Proof.Cast5.cfbEncryptFinalRoundsContract (abi.withConsts ecbConsts) frameBytes) :=
  Verified.of_correct cfbEncryptFinal_correct (cfbEncryptFinal_constantTime _) cfbEncFinal_implies

theorem cfbDecryptFinal_verified : Verified target cfbDecryptFinal
    (Proof.Cast5.cfbDecryptFinalRoundsContract (abi.withConsts ecbConsts) frameBytes) :=
  Verified.of_correct cfbDecryptFinal_correct (cfbDecryptFinal_constantTime _) cfbDecFinal_implies

theorem ofbFinal_verified : Verified target ofbFinal
    (Proof.Cast5.ofbFinalRoundsContract (abi.withConsts ecbConsts) frameBytes) :=
  Verified.of_correct ofbFinal_correct (ofbFinal_constantTime _) ofbFinal_implies

end VG.Proof.Cast5.RISCV64.Modes

end

/-!
# CAST5 on RISC-V, without secret residue

The eleven CAST5 functions, each followed by `Impl.Scrub.RISCV64.scrubTail`
(`Impl.Cast5.RISCV64.Fn`, the functions as emitted), which clears the
caller-saved registers and the stack its frames used: none for key expansion and ECB, whose working space
is their caller's `scratch`, and the 144-byte frame of the modes, which holds
the chaining block. Their postconditions read the memory on return only
within the buffers (`RISCV64.Scrub.PostOut`): the schedule, the data and the
chaining block, as on x86-64 (`Proof/Cast5/X86_64/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.Cast5.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub VG.Proof.Aes.ScrubLocal VG.Proof.Cast5.ScrubLocal

/-- The data's length, under the tables' ABI. -/
theorem lenC (x : BitVec 64) (k : Nat) :
    ((ArgWord.int (RISCV64.abi.withConsts Impl.Cast5.ecbConsts).ptrBits).ofRaw x).toNat * k ≤ x.toNat * k :=
  Nat.le_refl _

theorem len1C (x : BitVec 64) :
    ((ArgWord.int (RISCV64.abi.withConsts Impl.Cast5.ecbConsts).ptrBits).ofRaw x).toNat ≤ x.toNat * Elem.u8.size :=
  Nat.le_of_eq (Nat.mul_one _).symm

/-! ## Postconditions -/

theorem expandKeyOut (stack : Nat) :
    PostOut (Spec.Cast5.expandKeyContract (RISCV64.abi.withConsts Impl.Cast5.keyConsts) stack)
      (Spec.Cast5.expandKeySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [k, kl, sch, sc], _ =>
      simp only [Spec.Cast5.expandKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show Spec.Cast5.scheduleAt m₂ sch = _
      rw [scheduleAt_of hb.2.1]
      exact h

theorem ecbOut (d : Spec.Cast5.Direction) (stack : Nat) :
    PostOut (Spec.Cast5.ecbContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) d stack)
      (Spec.Cast5.ecbSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, dt, ln, sc], _ =>
      simp only [Spec.Cast5.ecbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key → Spec.Cast5.blocksAt m₂ dt _ = _
      intro key hk
      rw [Cast5.ScrubLocal.blocksAt_of0 hb.2.1 (lenC ln 8)]
      exact h key hk

theorem cbcEncryptOut (stack : Nat) :
    PostOut (Spec.Cast5.cbcEncryptChainedContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) stack)
      (Spec.Cast5.cbcChainedSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cbcDecryptOut (stack : Nat) :
    PostOut (Spec.Cast5.cbcDecryptChainedContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) stack)
      (Spec.Cast5.cbcChainedSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptOut (stack : Nat) :
    PostOut (Spec.Cast5.cfbEncryptContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) stack)
      (Spec.Cast5.cfbSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptOut (stack : Nat) :
    PostOut (Spec.Cast5.cfbDecryptContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) stack)
      (Spec.Cast5.cfbSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbOut (stack : Nat) :
    PostOut (Spec.Cast5.ofbContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) stack)
      (Spec.Cast5.ofbSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.ofbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptFinalOut (stack : Nat) :
    PostOut (Spec.Cast5.cfbEncryptFinalContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) stack)
      (Spec.Cast5.cfbFinalSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2 (len1C ln), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptFinalOut (stack : Nat) :
    PostOut (Spec.Cast5.cfbDecryptFinalContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) stack)
      (Spec.Cast5.cfbFinalSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2 (len1C ln), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbFinalOut (stack : Nat) :
    PostOut (Spec.Cast5.ofbFinalContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) stack)
      (Spec.Cast5.ofbFinalSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.ofbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2 (len1C ln), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

/-! ## The functions as emitted

Each theorem states that a function as emitted (`Impl.Cast5.RISCV64.Fn`) meets its
contract in constant time and returns without secret residue
(`VerifiedScrubbed`, by `RISCV64.Scrub.verifiedScrubbedAll`, or
`verifiedScrubbedSel` for the selective cleanup, whose residue analysis the
kernel evaluates here): what its registration binds. -/

/-- `Spec.Cast5.expandKeyApi` as emitted (`Impl.Cast5.RISCV64.Fn.expandKey`) meets its contract
in constant time and returns without secret residue. -/
theorem expandKey_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.expandKey
      (Spec.Cast5.expandKeyContract (RISCV64.abi.withConsts Impl.Cast5.keyConsts)) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.expandKeyApi) (W := 0) (rb := 0)
    { code := Impl.Cast5.RISCV64.expandKey
      verified := Proof.Cast5.RISCV64.expandKey_verified }
    (expandKeyOut _) (by dsimp only; lit_decide)

/-- `Spec.Cast5.ecbEncryptApi` as emitted (`Impl.Cast5.RISCV64.Fn.ecbEncrypt`) meets its contract
in constant time and returns without secret residue. -/
theorem ecbEncrypt_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.ecbEncrypt
      (Spec.Cast5.ecbEncryptContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts)) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.ecbEncryptApi) (W := 0) (rb := 0)
    { code := Impl.Cast5.RISCV64.ecbEncrypt
      verified := Proof.Cast5.ecbEncrypt_keyed Proof.Cast5.RISCV64.ecbEncrypt_verified }
    (ecbOut .encrypt _) (by dsimp only; lit_decide)

/-- `Spec.Cast5.ecbDecryptApi` as emitted (`Impl.Cast5.RISCV64.Fn.ecbDecrypt`) meets its contract
in constant time and returns without secret residue. -/
theorem ecbDecrypt_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.ecbDecrypt
      (Spec.Cast5.ecbDecryptContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts)) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.ecbDecryptApi) (W := 0) (rb := 0)
    { code := Impl.Cast5.RISCV64.ecbDecrypt
      verified := Proof.Cast5.ecbDecrypt_keyed Proof.Cast5.RISCV64.ecbDecrypt_verified }
    (ecbOut .decrypt _) (by dsimp only; lit_decide)

/-- `Spec.Cast5.cbcEncryptChainedApi` as emitted (`Impl.Cast5.RISCV64.Fn.cbcEncryptChained`) meets its contract
in constant time and returns without secret residue. -/
theorem cbcEncryptChained_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.cbcEncryptChained
      (Spec.Cast5.cbcEncryptChainedContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) Proof.Cast5.RISCV64.Modes.frameBytes) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cbcEncryptChainedApi) (W := 144) (rb := 0)
    { code := Impl.Cast5.RISCV64.cbcEncryptChained
      verified := Proof.Cast5.cbcEncryptChained_keyed Proof.Cast5.RISCV64.Modes.cbcEncryptChained_verified }
    (cbcEncryptOut _) (by dsimp only; lit_decide)

/-- `Spec.Cast5.cbcDecryptChainedApi` as emitted (`Impl.Cast5.RISCV64.Fn.cbcDecryptChained`) meets its contract
in constant time and returns without secret residue. -/
theorem cbcDecryptChained_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.cbcDecryptChained
      (Spec.Cast5.cbcDecryptChainedContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) Proof.Cast5.RISCV64.Modes.frameBytes) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cbcDecryptChainedApi) (W := 144) (rb := 0)
    { code := Impl.Cast5.RISCV64.cbcDecryptChained
      verified := Proof.Cast5.cbcDecryptChained_keyed Proof.Cast5.RISCV64.Modes.cbcDecryptChained_verified }
    (cbcDecryptOut _) (by dsimp only; lit_decide)

/-- `Spec.Cast5.cfbEncryptApi` as emitted (`Impl.Cast5.RISCV64.Fn.cfbEncrypt`) meets its contract
in constant time and returns without secret residue. -/
theorem cfbEncrypt_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.cfbEncrypt
      (Spec.Cast5.cfbEncryptContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) Proof.Cast5.RISCV64.Modes.frameBytes) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cfbEncryptApi) (W := 144) (rb := 0)
    { code := Impl.Cast5.RISCV64.cfbEncrypt
      verified := Proof.Cast5.cfbEncrypt_keyed Proof.Cast5.RISCV64.Modes.cfbEncrypt_verified }
    (cfbEncryptOut _) (by dsimp only; lit_decide)

/-- `Spec.Cast5.cfbDecryptApi` as emitted (`Impl.Cast5.RISCV64.Fn.cfbDecrypt`) meets its contract
in constant time and returns without secret residue. -/
theorem cfbDecrypt_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.cfbDecrypt
      (Spec.Cast5.cfbDecryptContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) Proof.Cast5.RISCV64.Modes.frameBytes) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cfbDecryptApi) (W := 144) (rb := 0)
    { code := Impl.Cast5.RISCV64.cfbDecrypt
      verified := Proof.Cast5.cfbDecrypt_keyed Proof.Cast5.RISCV64.Modes.cfbDecrypt_verified }
    (cfbDecryptOut _) (by dsimp only; lit_decide)

/-- `Spec.Cast5.cfbEncryptFinalApi` as emitted (`Impl.Cast5.RISCV64.Fn.cfbEncryptFinal`) meets its contract
in constant time and returns without secret residue. -/
theorem cfbEncryptFinal_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.cfbEncryptFinal
      (Spec.Cast5.cfbEncryptFinalContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) Proof.Cast5.RISCV64.Modes.frameBytes) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cfbEncryptFinalApi) (W := 144) (rb := 0)
    { code := Impl.Cast5.RISCV64.cfbEncryptFinal
      verified := Proof.Cast5.cfbEncryptFinal_keyed Proof.Cast5.RISCV64.Modes.cfbEncryptFinal_verified }
    (cfbEncryptFinalOut _) (by dsimp only; lit_decide)

/-- `Spec.Cast5.cfbDecryptFinalApi` as emitted (`Impl.Cast5.RISCV64.Fn.cfbDecryptFinal`) meets its contract
in constant time and returns without secret residue. -/
theorem cfbDecryptFinal_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.cfbDecryptFinal
      (Spec.Cast5.cfbDecryptFinalContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) Proof.Cast5.RISCV64.Modes.frameBytes) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cfbDecryptFinalApi) (W := 144) (rb := 0)
    { code := Impl.Cast5.RISCV64.cfbDecryptFinal
      verified := Proof.Cast5.cfbDecryptFinal_keyed Proof.Cast5.RISCV64.Modes.cfbDecryptFinal_verified }
    (cfbDecryptFinalOut _) (by dsimp only; lit_decide)

/-- `Spec.Cast5.ofbApi` as emitted (`Impl.Cast5.RISCV64.Fn.ofb`) meets its contract
in constant time and returns without secret residue. -/
theorem ofb_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.ofb
      (Spec.Cast5.ofbContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) Proof.Cast5.RISCV64.Modes.frameBytes) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.ofbApi) (W := 144) (rb := 0)
    { code := Impl.Cast5.RISCV64.ofb
      verified := Proof.Cast5.ofb_keyed Proof.Cast5.RISCV64.Modes.ofb_verified }
    (ofbOut _) (by dsimp only; lit_decide)

/-- `Spec.Cast5.ofbFinalApi` as emitted (`Impl.Cast5.RISCV64.Fn.ofbFinal`) meets its contract
in constant time and returns without secret residue. -/
theorem ofbFinal_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Cast5.RISCV64.Fn.ofbFinal
      (Spec.Cast5.ofbFinalContract (RISCV64.abi.withConsts Impl.Cast5.ecbConsts) Proof.Cast5.RISCV64.Modes.frameBytes) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.ofbFinalApi) (W := 144) (rb := 0)
    { code := Impl.Cast5.RISCV64.ofbFinal
      verified := Proof.Cast5.ofbFinal_keyed Proof.Cast5.RISCV64.Modes.ofbFinal_verified }
    (ofbFinalOut _) (by dsimp only; lit_decide)

end VG.Proof.Cast5.RISCV64.Scrub
