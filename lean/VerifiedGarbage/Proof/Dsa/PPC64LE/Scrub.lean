module

public import VerifiedGarbage.Impl.Dsa.PPC64LE.Derive
public import VerifiedGarbage.Impl.Dsa.PPC64LE.Fn
public import VerifiedGarbage.Impl.Dsa.PPC64LE.Generation
public import VerifiedGarbage.Impl.Dsa.PPC64LE.Prevalidated
public import VerifiedGarbage.Impl.Dsa.PPC64LE.RandomSign
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Gen.Instances
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Generate.Verified
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Params.CT
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Params.Front
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Prevalidated.Contract
public import VerifiedGarbage.Proof.Dsa.PPC64LE.PrevalidatedSign.Verified
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Random.Save
public import VerifiedGarbage.Proof.Dsa.PPC64LE.VerifyCT
public import VerifiedGarbage.Proof.Dsa.ParameterPublic
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.InitCommon
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Variants.MillerRabin.PPC64LE
public import VerifiedGarbage.Spec.Dsa.Derive
public import VerifiedGarbage.Spec.Dsa.Prevalidated
public import VerifiedGarbage.Spec.Dsa.PrevalidatedSign
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Dsa.PPC64LE.CheckKey
import VerifiedGarbage.Proof.Dsa.PPC64LE.Derive.CT
import VerifiedGarbage.Proof.Dsa.PPC64LE.Derive.Fn
import VerifiedGarbage.Proof.Dsa.PPC64LE.Derive.Implies
import VerifiedGarbage.Proof.Dsa.PPC64LE.Params.Fn
import VerifiedGarbage.Proof.Dsa.PPC64LE.Prevalidated.CT
import VerifiedGarbage.Proof.Dsa.PPC64LE.Prevalidated.Implies
import VerifiedGarbage.Proof.Dsa.PPC64LE.Prevalidated.Setup
import VerifiedGarbage.Proof.Dsa.PPC64LE.RandomSign.CT
import VerifiedGarbage.Proof.Dsa.PPC64LE.Validate.Spec
import VerifiedGarbage.Proof.Dsa.PPC64LE.VerifyBody
import VerifiedGarbage.Proof.Dsa.PPC64LE.VerifyFn
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
import VerifiedGarbage.Proof.Dsa.Local
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Residue
import VerifiedGarbage.Proof.Framework.PPC64LE.RunR
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Impl.Dsa.PPC64LE.Generation
meta import VerifiedGarbage.Impl.Dsa.PPC64LE.Prevalidated
meta import VerifiedGarbage.Proof.Ffdh.PPC64LE.InitCommon
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Residue
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RunR
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-! # Starting the DSA parameter search on PPC64LE: correctness, constant time

`init` writes `[4096, p_len, 32769 p_len, 512 p_len]` and returns 1 for a
supported width, else zeros and 0; it branches on `p_len` alone, which is
public, as is the state's address.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Gen

open VG VG.PPC64LE VG.Proof.Ffdh.PPC64LE VG.Impl.Dsa.PPC64LE.Generation

/-- The state's 32 bytes, the only region the code may write. -/
def InitWr (s : State) : Prop :=
  s.wr = [⟨s.gpr .r3, 32⟩] ∧ (s.gpr .r3).toNat + 32 ≤ 2 ^ 64

theorem InitWr.st {s : State} (h : InitWr s) (d : Nat) (hd : d + 8 ≤ 32) :
    InRegions s.wr (s.gpr .r3 + BitVec.ofNat 64 d) 8 := by
  rw [h.1]
  exact ⟨_, List.mem_singleton_self _, Offset.contains_base _ hd (by omega_using [hd])⟩

theorem InitWr.st0 {s : State} (h : InitWr s) : InRegions s.wr (s.gpr .r3) 8 := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h.st 0 (by decide)

theorem initWords_ok {s : State} (h : InitWr s) {L : Nat} (hL : s.gpr .r4 = BitVec.ofNat 64 L) :
    WP isa (.block initWords) s fun t => t.gpr .r3 = 1 ∧
      t.mem = initWritten s.mem (s.gpr .r3) (BitVec.ofNat 64 4096) (BitVec.ofNat 64 L)
        (BitVec.ofNat 64 (32769 * L)) (BitVec.ofNat 64 (512 * L)) := by
  have hc : BitVec.ofNat 64 L <<< 15 + BitVec.ofNat 64 L = BitVec.ofNat 64 (32769 * L) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega_using []
  have hr : BitVec.ofNat 64 L <<< 9 = BitVec.ofNat 64 (512 * L) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega_using []
  unfold initWords initWritten
  crunr [hL, hc, hr, h.st0, h.st 8 (by decide), h.st 16 (by decide), h.st 24 (by decide)]
  rfl

theorem initZeros_ok {s : State} (h : InitWr s) :
    WP isa (.block initZeros) s fun t => t.gpr .r3 = 0 ∧ t.mem = initWritten s.mem (s.gpr .r3) 0 0 0 0 := by
  unfold initZeros initWritten
  crunr [h.st0, h.st 8 (by decide), h.st 16 (by decide), h.st 24 (by decide)]
  rfl

/-- `subi r0, r4, c`: whether `p_len` is `c`. -/
theorem initGuard_ok (s : State) {L : Nat} (hL : s.gpr .r4 = BitVec.ofNat 64 L) (hl : L < 2 ^ 64) {c : Nat}
    (hc : c ≤ 2 ^ 15) :
    WP isa (.block [.subi .r0 .r4 c]) s fun t =>
      isa.eval (.zero .d .r0) t = some (decide (L = c)) ∧ Keep [.r0] s t ∧ t.mem = s.mem := by
  refine wp_subi (d := .r0) (by decide) hc fun t u => WP.block_nil ⟨?_, ⟨fun r hr => u.other r (by simpa using hr),
    u.rd, u.wr⟩, u.mem⟩
  rw [eval_zero, u.gpr, hL]
  by_cases e : L = c
  · subst e; simp
  · rw [decide_eq_false e]
    refine congrArg some (beq_false_of_ne fun e' => e ?_)
    have e'' : BitVec.ofNat 64 L = BitVec.ofNat 64 c := by
      rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 L) (BitVec.ofNat 64 c), e']; simp
    have := congrArg BitVec.toNat e''
    simp only [BitVec.toNat_ofNat] at this
    omega_using [hl, hc, this]

def initPre (s : State) : Prop := s.rd = [] ∧ InitWr s

def initPost (s t : State) : Prop :=
  match Spec.Dsa.parameterInit (s.gpr .r4).toNat with
  | none => ((t.gpr .r3).setWidth 32).toNat = 0 ∧ Spec.Rsa.wordsAt t.mem (s.gpr .r3) 4 = List.replicate 4 0
  | some values => ((t.gpr .r3).setWidth 32).toNat = 1 ∧ ∃ first,
      Spec.Rsa.wordsAt t.mem (s.gpr .r3) 4 = (values ++ [first]).map (BitVec.ofNat 64) ∧
      Proof.Dsa.Generation.FirstAsked (s.gpr .r4).toNat first

def initPub (s t : State) : Prop := s.sp = t.sp ∧ s.gpr .r3 = t.gpr .r3 ∧ s.gpr .r4 = t.gpr .r4

def initContract : Contract isa where
  pre := initPre
  post := initPost
  pub := initPub

theorem initWords_post {s u : State} {rs : List Reg} (h : InitWr s) (k : Keep rs s u) (hr : .r3 ∉ rs)
    (h4 : .r4 ∉ rs) (hm : u.mem = s.mem) (hv : Spec.Dsa.generationPLenValid (s.gpr .r4).toNat = true) :
    WP isa (.block initWords) u (initPost s) := by
  have h3 : u.gpr .r3 = s.gpr .r3 := k.gpr hr
  have hu : InitWr u := by rw [InitWr, k.2.2, h3]; exact h
  have hp : 0 < (s.gpr .r4).toNat := by
    simp only [Spec.Dsa.generationPLenValid, Bool.or_eq_true, beq_iff_eq] at hv; omega_using [hv]
  refine WP.mono (initWords_ok hu (L := (s.gpr .r4).toNat) (by rw [k.gpr h4, BitVec.ofNat_toNat,
    BitVec.setWidth_eq])) fun t ⟨ht, hmt⟩ => ?_
  simp only [initPost, Spec.Dsa.parameterInit, hv, ↓reduceIte]
  refine ⟨by rw [ht]; rfl, 512 * (s.gpr .r4).toNat, ?_, ?_⟩
  · rw [hmt, hm, h3, initWritten_words]; rfl
  · exact Proof.Dsa.Generation.firstAsked hp

theorem initZeros_post {s u : State} {rs : List Reg} (h : InitWr s) (k : Keep rs s u) (hr : .r3 ∉ rs)
    (hm : u.mem = s.mem) (hv : Spec.Dsa.generationPLenValid (s.gpr .r4).toNat = false) :
    WP isa (.block initZeros) u (initPost s) := by
  have h3 : u.gpr .r3 = s.gpr .r3 := k.gpr hr
  have hu : InitWr u := by rw [InitWr, k.2.2, h3]; exact h
  refine WP.mono (initZeros_ok hu) fun t ⟨ht, hmt⟩ => ?_
  simp only [initPost, Spec.Dsa.parameterInit, hv, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by rw [ht]; rfl, by rw [hmt, hm, h3, initWritten_words]; rfl⟩

theorem init_ok {s : State} (h : InitWr s) : WP isa init s (initPost s) := by
  have hL : s.gpr .r4 = BitVec.ofNat 64 (s.gpr .r4).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl := (s.gpr .r4).isLt
  unfold init
  refine WP.seq (WP.mono (initGuard_ok s hL hl (c := 128) (by decide)) fun u ⟨e₁, k₁, m₁⟩ => ?_)
  refine WP.ite _ e₁ (fun h₁ => initWords_post h k₁ (by decide) (by decide) m₁ (by
    simp [Spec.Dsa.generationPLenValid, of_decide_eq_true h₁])) fun h₁ => ?_
  have hu : u.gpr .r4 = BitVec.ofNat 64 (s.gpr .r4).toNat := (k₁.gpr (by decide)).trans hL
  refine WP.seq (WP.mono (initGuard_ok u hu hl (c := 256) (by decide)) fun v ⟨e₂, k₂, m₂⟩ => ?_)
  have k₂' := k₁.trans k₂
  refine WP.ite _ e₂ (fun h₂ => initWords_post h k₂' (by decide) (by decide) (m₂.trans m₁) (by
    simp [Spec.Dsa.generationPLenValid, of_decide_eq_true h₂])) fun h₂ => ?_
  have hv : v.gpr .r4 = BitVec.ofNat 64 (s.gpr .r4).toNat := (k₂.gpr (by decide)).trans hu
  refine WP.seq (WP.mono (initGuard_ok v hv hl (c := 384) (by decide)) fun w ⟨e₃, k₃, m₃⟩ => ?_)
  have k₃' := k₂'.trans k₃
  refine WP.ite _ e₃ (fun h₃ => initWords_post h k₃' (by decide) (by decide)
    (m₃.trans (m₂.trans m₁)) (by simp [Spec.Dsa.generationPLenValid, of_decide_eq_true h₃])) fun h₃ => ?_
  refine initZeros_post h k₃' (by decide) (m₃.trans (m₂.trans m₁)) ?_
  simp [Spec.Dsa.generationPLenValid, of_decide_eq_false h₁, of_decide_eq_false h₂, of_decide_eq_false h₃]

theorem init_correct (s : State) (h : initPre s) :
    ∃ tr t, Exec isa init s tr t ∧ abiPreserved s t ∧ initPost s t := by
  obtain ⟨tr, t, he, hp, k⟩ := WP.keep [.r0, .r3, .r5] (init_ok h.2) (by decide +kernel)
  exact ⟨tr, t, he, abiPreserved_of_keep he k (by decide) (by decide +kernel)
    (by rw [← Code.allInstrs_eq]; decide +kernel), hp⟩

theorem init_relCT (B : Addr) (L : BitVec 64) (sp : Addr) :
    RelCT isa (fun s₁ s₂ => (s₁.gpr .r3 = B ∧ s₁.gpr .r4 = L ∧ s₁.sp = sp) ∧
      (s₂.gpr .r3 = B ∧ s₂.gpr .r4 = L ∧ s₂.sp = sp)) init fun _ _ => True :=
  RelCT.taint (A := VG.PPC64LE.taint) (Taint.ofRegs [.r3, .r4]) (fun s₁ s₂ ⟨⟨a3, a4, asp⟩, ⟨b3, b4, bsp⟩⟩ =>
    ⟨asp.trans bsp.symm, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact a3.trans b3.symm
      · exact a4.trans b4.symm⟩) (by taint_decide)

private def initSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 128 | _ => 0
  lr := 0
  sp := 0x3000
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 32⟩]

theorem init_verified : Verified target init (Proof.Dsa.parameterInitAskedContract abi) := by
  refine Verified.of_correct (k := initContract) init_correct ?_ ?_
  · intro s₁ s₂ tr₁ tr₂ t₁ t₂ _ _ hp e₁ e₂
    obtain ⟨hsp, h3, h4⟩ := hp
    exact (init_relCT (s₁.gpr .r3) (s₁.gpr .r4) s₁.sp _ _ _ _ _ _ ⟨⟨rfl, rfl, rfl⟩, ⟨h3.symm, h4.symm, hsp.symm⟩⟩
      e₁ e₂).1
  · sig_implies [Proof.Dsa.parameterInitAskedContract, Spec.Dsa.parameterInitSig,
      initContract, initPre, initPost, initPub, InitWr, abi, argRegs] [initSat] using initSat

/-- `vg_dsa_parameter_search_init` returns without secret residue: it
reads no memory, so what it leaves is a function of its arguments (`Residue.noResidue_of_blind`). -/
theorem init_noResidue (k : Contract isa) (r : Nat) : NoResidue init k r :=
  Residue.noResidue_of_blind (by decide) k r

end VG.Proof.Dsa.PPC64LE.Gen

end

/-! ### `Dsa.PPC64LE.Validate.Contract`, which only this module used -/

section

/-!
# DSA public-key validation on PPC64LE: the contract on the registers

`vkContract`: `vg_dsa_validate_public_key(key = r3, key_len = r4, p_len = r5,
q_len = r6, scratch = r7, scratch_len = r8)`, `pcContract`'s registers with
the packed key p||q||g||y in place of the domain.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE

/-- `vg_dsa_validate_public_key`, on the registers. -/
def vkContract : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .r3, (s.gpr .r4).toNat⟩
    let scr : Region := ⟨s.gpr .r7, (s.gpr .r8).toNat * 8⟩
    s.rd = [key] ∧ s.wr = [scr] ∧ key.Disjoint scr ∧
      (s.gpr .r3).toNat + (s.gpr .r4).toNat ≤ 2 ^ 64 ∧ (s.gpr .r7).toNat + (s.gpr .r8).toNat * 8 ≤ 2 ^ 64 ∧
      Spec.Dsa.lengthsValid (s.gpr .r5).toNat (s.gpr .r6).toNat ∧
      (s.gpr .r4).toNat = 3 * (s.gpr .r5).toNat + (s.gpr .r6).toNat ∧
      Spec.Dsa.scratchWords (s.gpr .r5).toNat ≤ (s.gpr .r8).toNat
  post s t :=
    ((t.gpr .r3).setWidth 32).toNat = if Spec.Dsa.validatePublicKeyBytes (s.gpr .r5).toNat (s.gpr .r6).toNat
      (Spec.Rsa.bytesAt s.mem (s.gpr .r3) (s.gpr .r4).toNat) then 1 else 0
  pub s₁ s₂ :=
    s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
      s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
      Spec.Dsa.publicBytesLeak (s₁.gpr .r5).toNat (s₁.gpr .r6).toNat
          (Spec.Rsa.bytesAt s₁.mem (s₁.gpr .r3) (s₁.gpr .r4).toNat) =
        Spec.Dsa.publicBytesLeak (s₂.gpr .r5).toNat (s₂.gpr .r6).toNat
          (Spec.Rsa.bytesAt s₂.mem (s₂.gpr .r3) (s₂.gpr .r4).toNat)

theorem vkContract_lay {s : State} (h : vkContract.pre s) : (playOf s).Ok :=
  playOf_ok_of h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2

end VG.Proof.Dsa.PPC64LE

end

end

/-! ### `Dsa.PPC64LE.Validate.Implies`, which only this module used -/

section

/-!
# `vg_dsa_validate_public_key` on PPC64LE: the contract on the registers

`validate_implies`: `vkContract` implies the shared contract.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE

/-- A state meeting `vkContract.pre`: 1024-bit p and 160-bit q, the key at
`0x1000` and the working space at `0x10000`. -/
def validateSatState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 404 | .r5 => 128 | .r6 => 20 | .r7 => 0x10000 | .r8 => 2048 | _ => 0
  lr := 0
  sp := 0x9000
  mem _ := 0
  rd := [⟨0x1000, 404⟩]
  wr := [⟨0x10000, 16384⟩]

theorem validate_implies : vkContract.Implies (Spec.Dsa.validatePublicKeyContract abi) := by
  sig_implies [Spec.Dsa.validatePublicKeyContract, Spec.Dsa.validatePublicKeySig, abi, argRegs, vkContract,
    List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts, List.filterMap_cons,
    List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false, List.cons_append,
    List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append]
    [validateSatState] using validateSatState

end VG.Proof.Dsa.PPC64LE

end

end

/-! ### `Dsa.PPC64LE.Validate.CT`, which only this module used -/

section

/-!
# DSA public-key validation on PPC64LE: constant time

`validate_ct`: two runs from states that satisfy `vkContract` and agree on its
public data (the arguments' registers and the key, all of it public) leak
the same trace. The entry is `vg_dsa_check_parameters`'s (`pentry_taint`,
`pfront_S0_of`, for the public data `vkvdOf`: the key's octets), the check
of the key verification's (`checkKey_rel`), then the result and `restore`.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Taint VG.Proof.Mont VG.Proof.Bignum.PPC64LE
open VG.Impl.Dsa.PPC64LE

/-- A call's public data: the layout and the key's octets. -/
def vkvdOf (s : State) : VD := pvdN (3 * (s.gpr .r5).toNat + (s.gpr .r6).toNat) s

/-- On entry. -/
def VK0 (v : VD) (s : State) : Prop := vkContract.pre s ∧ vkvdOf s = v

theorem vfront_S0 {v : VD} {s : State} (h : VK0 v s) :
    WP isa (.block Params.entry) s fun t => S0 v t ∧ KY v := by
  obtain ⟨hp, rfl⟩ := h
  have hL := vkContract_lay hp
  obtain ⟨hrd, hwr, dKS, -, nw, -, hkl, -⟩ := hp
  exact (pfront_S0_of hL hwr nw (fun hr hw => psrc_of hrd dKS (by omega_using [hkl]) hr hw)
    (by simp only [playOf]; omega_using [])).mono fun _ h => ⟨h, by simp only [KY, vkvdOf, pvdN, playOf]; omega_using []⟩

theorem validate_rel : RelCT isa (Two VK0) Prevalidated.validate fun _ _ => True := by
  unfold Prevalidated.validate
  exact RelCT.seq (two_post (pentry_taint (pins_pvd fun _ _ h => h.2)) fun _ _ h => vfront_S0 h)
    (RelCT.seq (checkKey_rel (one_rel fun _ _ h => h.1)) (two_taint _ pins_End (by taint_decide)))

/-- Runs that agree on the contract's public data have the same public data `vkvdOf`. -/
theorem vkvdOf_eq {s t : State} (hs : vkContract.pre s) (hp : vkContract.pub s t) : vkvdOf s = vkvdOf t := by
  obtain ⟨-, h3, h4, h5, h6, h7, h8, hl⟩ := hp
  have hk := hs.2.2.2.2.2.2.1
  simp only [Spec.Dsa.publicBytesLeak, bytesAt_take] at hl
  have e := map_toNat_inj hl
  rw [← h3, ← h4, ← h5, ← h6, Nat.min_eq_right (by omega_using [hk])] at e
  simp only [vkvdOf, pvdN, playOf, ← h3, ← h5, ← h6, ← h7, ← h8, e]

theorem validate_ct : ConstantTime isa vkContract.pre vkContract.pub Prevalidated.validate :=
  RelCT.constantTime (validate_rel.mono (fun s _ ⟨hs, ht, hp⟩ =>
    ⟨vkvdOf s, ⟨hs, rfl⟩, ⟨ht, (vkvdOf_eq hs hp).symm⟩, hp.1⟩) fun _ _ h => h)

end VG.Proof.Dsa.PPC64LE

end

end

/-! ### `Dsa.PPC64LE.Validate.Fn`, which only this module used -/

section

/-!
# DSA public-key validation on PPC64LE: the function

`validate_correct`: `vg_dsa_validate_public_key` meets `vkContract`. After
`vg_dsa_check_parameters`'s entry, `checkKey` leaves 1 or 0 as the key passes
`KeyOk` or not (`checkLike_ok`, with `checkKey_ok`), which is the
specification's validation (`validate_spec`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Dsa.PPC64LE

theorem validate_correct (s : State) (h : vkContract.pre s) :
    ∃ tr t, Exec isa Prevalidated.validate s tr t ∧ abiPreserved s t ∧ vkContract.post s t := by
  show WP isa Prevalidated.validate s fun t => abiPreserved s t ∧ vkContract.post s t
  have hL := vkContract_lay h
  obtain ⟨hrd, hwr, dKS, -, nw, hv, hkl, -⟩ := h
  have hplq : 3 * (playOf s).pl + (playOf s).ql = (s.gpr .r4).toNat := by simp only [playOf]; omega_using [hkl]
  have hspec : Spec.Dsa.validatePublicKeyBytes (s.gpr .r5).toNat (s.gpr .r6).toNat
      (Spec.Rsa.bytesAt s.mem (s.gpr .r3) (s.gpr .r4).toNat) = decide (KeyOk s.mem (playOf s) (s.gpr .r3)) := by
    rw [← hplq]; exact validate_spec hv
  have src : ∀ {t : State}, t.rd = s.rd → t.wr = s.wr →
      Src t (playOf s) (s.gpr .r3) (3 * (playOf s).pl + (playOf s).ql) :=
    fun hr hw => psrc_of hrd dKS (Nat.le_of_eq hplq) hr hw
  unfold Prevalidated.validate
  refine WP.mono (checkLike_ok (X := checkKey) (Ok := KeyOk) hL hwr nw src (fun Out => ?_)
    (fun hs hr h2 hk hrest hfail => checkKey_ok hL hs hr h2 (by decide) hk hrest hfail))
    fun w ⟨hab, w3⟩ => ⟨hab, ?_⟩
  · obtain ⟨ep, eq, eg, ey⟩ := key_kept (src rfl rfl) Out
    simp only [KeyOk, ep, eq, eg, ey]
  · show ((w.gpr .r3).setWidth 32).toNat = _
    rw [w3, hspec]
    simp only [decide_eq_true_eq]

end VG.Proof.Dsa.PPC64LE

end

end

/-!
# `vg_dsa_validate_public_key` on PPC64LE: verified against the shared contract

`vkContract` states the shared contract on the registers
(`validate_implies`, `Validate/Implies.lean`); with correctness
(`validate_correct`) and constant time (`validate_ct`),
`Prevalidated.validate` is verified (`validate_verified`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Dsa.PPC64LE

/-- `vg_dsa_validate_public_key`. -/
theorem validate_verified :
    Verified target Prevalidated.validate (Spec.Dsa.validatePublicKeyContract abi) :=
  Verified.of_correct validate_correct validate_ct validate_implies

end VG.Proof.Dsa.PPC64LE

end

/-!
# `vg_dsa_derive_key` on PPC64LE: verified against the shared contract

`dContract` states the shared contract on the registers and the stack
(`deriveKey_implies`, `Derive/Implies.lean`); with correctness
(`deriveKey_correct`) and constant time (`deriveKey_ct`), `Derive.derive` is
verified (`deriveKey_verified`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Dsa.PPC64LE

/-- `vg_dsa_derive_key`. -/
theorem deriveKey_verified : Verified target Derive.derive (Spec.Dsa.deriveKeyContract abi) :=
  Verified.of_correct deriveKey_correct deriveKey_ct deriveKey_implies

end VG.Proof.Dsa.PPC64LE

end

/-! ### `Dsa.PPC64LE.Prevalidated.Fn`, which only this module used -/

section

/-!
# DSA prevalidated verification on PPC64LE: the function

`prevalidated_correct`: `vg_dsa_verify_prevalidated` meets `vpContract`. The
key passes `KeyOk` (`validate_spec`), so after `vg_dsa_verify`'s entry,
`Prevalidated.setup` leaves what `checkKey` would (`setup_ok`), and the rest
is verification's (`verifyLike_ok`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Dsa.PPC64LE

theorem prevalidated_correct (s : State) (h : vpContract.pre s) :
    ∃ tr t, Exec isa Prevalidated.verify s tr t ∧ abiPreserved s t ∧ vpContract.post s t := by
  show WP isa Prevalidated.verify s fun t => abiPreserved s t ∧ vContract.post s t
  obtain ⟨hp, hval⟩ := h
  have hv := hp.2.2.2.2.2.2.2.2.2.2.2.1
  have hkl := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK : KeyOk s.mem (layOf s) (s.gpr .r3) := by
    have e := validate_spec (m := s.mem) (L := layOf s) (key := s.gpr .r3) hv
    rw [show 3 * (layOf s).pl + (layOf s).ql = (s.gpr .r4).toNat by simp only [layOf]; omega_using [hkl]] at e
    exact of_decide_eq_true (e.symm.trans hval)
  unfold Prevalidated.verify
  exact verifyLike_ok (X := Prevalidated.setup) (V := True)
    (fun hL hs hr h2 hd hk hV hrest _ => setup_ok hL hs hr h2 hd hk (hV trivial) hrest) hp fun _ => hK

end VG.Proof.Dsa.PPC64LE

end

end

/-!
# `vg_dsa_verify_prevalidated` on PPC64LE: verified against the shared contract

`vpContract` states the shared contract on the registers and the stack
(`prevalidated_implies`, `Prevalidated/Implies.lean`); with correctness
(`prevalidated_correct`) and constant time (`prevalidated_ct`),
`Prevalidated.verify` is verified (`prevalidated_verified`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Dsa.PPC64LE

/-- `vg_dsa_verify_prevalidated`. -/
theorem prevalidated_verified :
    Verified target Prevalidated.verify (Spec.Dsa.verifyPrevalidatedContract abi) :=
  Verified.of_correct prevalidated_correct prevalidated_ct prevalidated_implies

end VG.Proof.Dsa.PPC64LE

end

/-!
# `vg_dsa_sign_random_prevalidated` on PPC64LE: verified against the shared contract

`rsContract` states the shared contract on the registers and the stack
(`randomSign_implies`); with correctness (`randomSign_correct`) and constant
time (`randomSign_ct`), `RandomSign.code` is verified with its 304 bytes of
stack (`randomSign_verified`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE

/-- `vg_dsa_sign_random_prevalidated`. -/
theorem randomSign_verified :
    Verified target Impl.Dsa.PPC64LE.RandomSign.code (Spec.Dsa.randomSignPrevalidatedContract abi rsStack) :=
  Verified.of_correct RS.randomSign_correct RS.randomSign_ct randomSign_implies

end VG.Proof.Dsa.PPC64LE

end

/-!
# DSA on PPC64LE, without secret residue

`vg_dsa_derive_key`, `vg_dsa_generate_key`, `vg_dsa_sign_random_prevalidated`,
`vg_dsa_validate_public_key`, `vg_dsa_validate_private_key`,
`vg_dsa_verify_prevalidated` and `vg_dsa_parameter_search`, each followed by
`Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the
volatile registers and the stack their frames used, which they do not wipe
themselves. Their postconditions read the memory on return only within
their outputs, as x86-64's (`Proof/Dsa/X86_64/Scrub.lean`): the validations
and verification not at all, the others the octets at `out` and the words at
`used` (and the parameter search's counter).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub

/-! ## Postconditions -/

/-- The byte `k` of a region of more than `k` bytes at `o`. -/
theorem contains_of {o : Addr} {k N : Nat} (hk : k < N) : Region.Contains ⟨o, N⟩ (o + BitVec.ofNat 64 k) 1 := by
  simp only [Region.Contains]
  rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le k (2 ^ 64)
  omega_using [hk]

/-- The `n` octets at `o` read the memory only within `⟨o, n * 1⟩`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat}
    (h : ∀ a, Region.Contains ⟨o, n * 1⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (contains_of (by omega_using [this]))).symm

/-- The `n` words at `o` read the memory only within `⟨o, N⟩`, `n * 8 ≤ N`. -/
theorem wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) (hN : n * 8 ≤ N := by omega) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have := List.mem_range.mp hi
    rw [Offset.add_add]
    exact (h _ (contains_of (by simp only [Nat.reduceDiv] at ht; omega_using [hN, ht, this]))).symm

theorem toNat_sw (cs : List (String × List (BitVec 64))) (x : BitVec 64) :
    (x.setWidth (abi.withConsts cs).ptrBits).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, (ScrubAbi.consts cs).ptrBits]
  exact Nat.mod_eq_of_lt x.isLt

theorem validatePublicKeyOut (stack : Nat) :
    PostOut (Spec.Dsa.validatePublicKeyContract abi stack) (Spec.Dsa.validatePublicKeySig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [_, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem validatePrivateKeyOut (stack : Nat) :
    PostOut (Spec.Dsa.validatePrivateKeyContract abi stack) (Spec.Dsa.validatePrivateKeySig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [_, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem verifyPrevalidatedOut (stack : Nat) :
    PostOut (Spec.Dsa.verifyPrevalidatedContract abi stack) (Spec.Dsa.verifySig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [_, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem randomSignPrevalidatedOut (stack : Nat) :
    PostOut (Spec.Dsa.randomSignPrevalidatedContract abi stack) (Spec.Dsa.randomSignSig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [out, outLen, _, _, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.randomSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1]
      · exact h
      · exact toNat_sw [] outLen

theorem generateKeyOut (stack : Nat) :
    PostOut (Spec.Dsa.generateKeyContract abi stack) (Spec.Dsa.generateKeySig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [out, outLen, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.generateKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1]
      · exact h
      · exact toNat_sw [] outLen

theorem deriveKeyOut (stack : Nat) :
    PostOut (Spec.Dsa.deriveKeyContract abi stack) (Spec.Dsa.deriveKeySig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [out, outLen, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.deriveKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX]
      · exact h
      · exact toNat_sw [] outLen

theorem parameterSearchOut (cs : List (String × List (BitVec 64))) (stack : Nat) :
    PostOut (Proof.Dsa.parameterSearchAskedContract (abi.withConsts cs) stack)
      (Spec.Dsa.parameterSearchSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
      · exact h
      · exact toNat_sw cs outLen

/-! ## The functions as emitted -/

/-- What the cleanups need of the code, in one declaration, so that the kernel walks what the functions
share once. -/
theorem sides :
    scrubSide (Impl.Dsa.PPC64LE.Derive.derive) 0 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Impl.Dsa.PPC64LE.RandomSign.code) 304 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Impl.Dsa.PPC64LE.Generate.code) 304 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Impl.Dsa.PPC64LE.Prevalidated.validate) 0 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Impl.Dsa.PPC64LE.PrevalidatedSign.validate) 0 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Impl.Dsa.PPC64LE.Prevalidated.verify) 0 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true := by
  lit_decide

/-- `vg_dsa_derive_key` as emitted (`Impl.Dsa.PPC64LE.Fn.deriveKey`) meets its
contract in constant time and returns without secret residue. -/
theorem deriveKey_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Dsa.PPC64LE.Fn.deriveKey
      (Spec.Dsa.deriveKeyContract PPC64LE.abi 168) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Dsa.deriveKey_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Dsa.deriveKeyApi) {
        code := Impl.Dsa.PPC64LE.Derive.derive
        verified := Proof.Dsa.PPC64LE.deriveKey_verified }
      0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (deriveKeyOut _)
      (by exact sides.1))
    (by exact sides.1) Proof.Dsa.PPC64LE.deriveKeyArgsSat

/-- `vg_dsa_sign_random_prevalidated` as emitted
(`Impl.Dsa.PPC64LE.Fn.randomSignPrevalidated`) meets its contract in constant
time and returns without secret residue. -/
theorem randomSignPrevalidated_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Dsa.PPC64LE.Fn.randomSignPrevalidated
      (Spec.Dsa.randomSignPrevalidatedContract PPC64LE.abi 504) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Dsa.randomSignPrevalidated_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Dsa.randomSignPrevalidatedApi) {
        code := Impl.Dsa.PPC64LE.RandomSign.code
        verified := Proof.Dsa.PPC64LE.randomSign_verified }
      304 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (randomSignPrevalidatedOut _)
      (by exact sides.2.1))
    (by exact sides.2.1) Proof.Dsa.PPC64LE.randomSignPrevalidatedArgsSat

/-- `vg_dsa_generate_key` as emitted (`Impl.Dsa.PPC64LE.Fn.generateKey`) meets its
contract in constant time and returns without secret residue. -/
theorem generateKey_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Dsa.PPC64LE.Fn.generateKey
      (Spec.Dsa.generateKeyContract PPC64LE.abi 488) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Dsa.generateKey_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Dsa.generateKeyApi) {
        code := Impl.Dsa.PPC64LE.Generate.code
        verified := Proof.Dsa.PPC64LE.generate_verified }
      304 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (generateKeyOut _)
      (by exact sides.2.2.1))
    (by exact sides.2.2.1) Proof.Dsa.PPC64LE.generateKeyArgsSat

/-- `vg_dsa_validate_public_key` as emitted
(`Impl.Dsa.PPC64LE.Fn.validatePublicKey`) meets its contract in constant time
and returns without secret residue. -/
theorem validatePublicKey_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Dsa.PPC64LE.Fn.validatePublicKey
      (Spec.Dsa.validatePublicKeyContract PPC64LE.abi 56) 32 :=
  framedScrubbedAll (api := Spec.Dsa.validatePublicKeyApi) {
      code := Impl.Dsa.PPC64LE.Prevalidated.validate
      verified := Proof.Dsa.PPC64LE.validate_verified }
    0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (validatePublicKeyOut _)
    (by exact sides.2.2.2.1)
    (hsat := by ppc_frame_sat [0, 404, 128, 20, 0, 2048])

/-- `vg_dsa_validate_private_key` as emitted
(`Impl.Dsa.PPC64LE.Fn.validatePrivateKey`) meets its contract in constant time
and returns without secret residue. -/
theorem validatePrivateKey_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Dsa.PPC64LE.Fn.validatePrivateKey
      (Spec.Dsa.validatePrivateKeyContract PPC64LE.abi 56) 32 :=
  framedScrubbedAll (api := Spec.Dsa.validatePrivateKeyApi) {
      code := Impl.Dsa.PPC64LE.PrevalidatedSign.validate
      verified := Proof.Dsa.PPC64LE.validatePrivate_verified }
    0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (validatePrivateKeyOut _)
    (by exact sides.2.2.2.2.1)
    (hsat := by ppc_frame_sat [0, 424, 128, 20, 0, 2048])

/-- `vg_dsa_verify_prevalidated` as emitted
(`Impl.Dsa.PPC64LE.Fn.verifyPrevalidated`) meets its contract in constant time
and returns without secret residue. -/
theorem verifyPrevalidated_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Dsa.PPC64LE.Fn.verifyPrevalidated
      (Spec.Dsa.verifyPrevalidatedContract PPC64LE.abi 168) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Dsa.verifyPrevalidated_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Dsa.verifyPrevalidatedApi) {
        code := Impl.Dsa.PPC64LE.Prevalidated.verify
        verified := Proof.Dsa.PPC64LE.prevalidated_verified }
      0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (verifyPrevalidatedOut _)
      (by exact sides.2.2.2.2.2))
    (by exact sides.2.2.2.2.2) Proof.Dsa.PPC64LE.verifyPrevalidatedArgsSat

/-- What `verifiedScrubbedAll` needs of the parameter search with each Miller-Rabin
round: evaluated here. -/
theorem parameterSearchSide (v : Proof.MillerRabin.PPC64LE.RoundImpl)
    (hv : v ∈ Proof.Variants.MillerRabin.PPC64LE.variants) :
    scrubSide (Impl.Dsa.PPC64LE.Generation.code (Gen.gen1 v) (Gen.gen2 v)) 176
      (Spec.Dsa.parameterSearchSig.retBits 64) Impl.Scrub.PPC64LE.Clear.all = true := by
  have h : (Proof.Variants.MillerRabin.PPC64LE.variants.all fun v =>
      scrubSide (Impl.Dsa.PPC64LE.Generation.code (Gen.gen1 v) (Gen.gen2 v)) 176
        (Spec.Dsa.parameterSearchSig.retBits 64) Impl.Scrub.PPC64LE.Clear.all) = true := by lit_decide
  exact List.all_eq_true.mp h v hv

/-- `vg_dsa_parameter_search` as emitted (`Impl.Dsa.PPC64LE.Fn.parameterSearch`),
with the Miller-Rabin round `v`, meets its contract in constant time and
returns without secret residue. -/
theorem parameterSearch_asked (v : Proof.MillerRabin.PPC64LE.RoundImpl)
    (hv : v ∈ Proof.Variants.MillerRabin.PPC64LE.variants) :
    VerifiedScrubbed PPC64LE.target (Impl.Dsa.PPC64LE.Fn.parameterSearch v.suffix v.code)
      (Proof.Dsa.parameterSearchAskedContract (PPC64LE.abi.withConsts Impl.RsaKeyGen.TrialTable32.consts) (176 + 56)) 32 :=
  framedScrubbedAll (api := Proof.Dsa.parameterSearchAskedApi) {
      code := Impl.Dsa.PPC64LE.Generation.code (Gen.gen1 v) (Gen.gen2 v)
      verified := Gen.search_params v }
    176 Impl.Scrub.PPC64LE.Clear.all
    (parameterSearchOut Impl.RsaKeyGen.TrialTable32.consts 176)
    (parameterSearchSide v hv)
    (hsat := Gen.search_satisfiable56)

theorem parameterSearch_scrubbed (v : Proof.MillerRabin.PPC64LE.RoundImpl)
    (hv : v ∈ Proof.Variants.MillerRabin.PPC64LE.variants) :
    VerifiedScrubbed PPC64LE.target (Impl.Dsa.PPC64LE.Fn.parameterSearch v.suffix v.code)
      (Spec.Dsa.parameterSearchContract (PPC64LE.abi.withConsts Impl.RsaKeyGen.TrialTable32.consts) (176 + 56)) 32 :=
  Proof.Dsa.parameterSearch_imp (parameterSearch_asked v hv) id

theorem parameterSearch_public (v : Proof.MillerRabin.PPC64LE.RoundImpl)
    (hv : v ∈ Proof.Variants.MillerRabin.PPC64LE.variants) :
    Spec.Dsa.parameterSearchOut.Of PPC64LE.abi (Impl.Dsa.PPC64LE.Fn.parameterSearch v.suffix v.code)
      (Spec.Dsa.parameterSearchContract (PPC64LE.abi.withConsts Impl.RsaKeyGen.TrialTable32.consts) (176 + 56)) :=
  Proof.Dsa.parameterSearch_public (parameterSearch_asked v hv)

/-- `vg_dsa_parameter_init` needs no cleanup: it reads no memory, so what it leaves is a function of its
arguments. It meets its contract in constant time and returns without secret residue. -/
theorem parameterInit_asked :
    VerifiedScrubbed PPC64LE.target Impl.Dsa.PPC64LE.Generation.init
      (Proof.Dsa.parameterInitAskedContract PPC64LE.abi) 32 :=
  ⟨Proof.Dsa.PPC64LE.Gen.init_verified, Proof.Dsa.PPC64LE.Gen.init_noResidue _ _,
    PPC64LE.Scrub.retAbi_of_endsLi (by decide), Code.fpSafe_of_forall (fun _ => rfl) _⟩

theorem parameterInit_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Dsa.PPC64LE.Generation.init
      (Spec.Dsa.parameterInitContract PPC64LE.abi) 32 :=
  Proof.Dsa.parameterInit_imp parameterInit_asked id

theorem parameterInit_public :
    Spec.Dsa.parameterInitOut.Of PPC64LE.abi Impl.Dsa.PPC64LE.Generation.init
      (Spec.Dsa.parameterInitContract PPC64LE.abi) :=
  Proof.Dsa.parameterInit_public parameterInit_asked

end VG.Proof.Dsa.PPC64LE.Scrub
