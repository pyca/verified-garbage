module

public import VerifiedGarbage.Impl.Ecdsa.X86.VerifyHash
public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombFunction
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.Hash
public import VerifiedGarbage.Proof.Ecdsa.X86.CombSat
public import VerifiedGarbage.Spec.Ecdsa.P256
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
import VerifiedGarbage.Proof.Ecdsa.X86.CombFacts
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.TaintSum
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86.Hash
meta import VerifiedGarbage.Impl.Ecdsa.X86.VerifyHash
public meta import VerifiedGarbage.Spec.Ecdsa.P256

/-! # Shared verification contract for the x86 fixed-base comb -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Ecdsa.X86

abbrev vCombSpec : Contract isa := Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (X86.abi.withConsts p256Comb.combConsts) 24

def vCombLocal : Contract isa where
  pre := VCombPre p256Comb
  post := VPost p256Comb
  pub := VCombPub

def vCombRd (s : State) : List Region := [⟨ptr s 0, 65⟩, ⟨ptr s 1, 32⟩, ⟨ptr s 2, 64⟩, ⟨argAddr s 0, 16⟩] ++
  Abi.constRegions (fun n => (s.syms n).setWidth 64) p256Comb.combConsts

def vCombWr (s : State) : List Region := [⟨ptr s 3, 8192⟩]

theorem vComb_pre {s : State} (h : vCombSpec.pre s) :
    vCombLocal.pre (s.withRegions (vCombRd s) (vCombWr s)) := by
  sig_pre [vCombSpec, Spec.Ecdsa.P256.inst, Proof.Ecdsa.verifyContract,
    Proof.Ecdsa.verifySig, Spec.P256.curve, Spec.Ecdsa.scratchWords, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes, p256Comb_consts,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
  obtain ⟨lo, sp, _drop, held, fit, dw, _ret, st, -, _take, wr,
    ps, _pa, ds, _da, ss, _sia, sa, _rp, _rd, _rsi, rs, _ra,
    spk, sdg, ssi, _ss, _sa, fp, fd, fsi, fs⟩ := h
  have hb : below (s.gpr .esp) 24 = ⟨(s.gpr .esp).setWidth 64 - 24#64, 24⟩ := by
    unfold below
    rw [VG.X86.Taint.sub_setWidth lo]
  rw [← hb] at st spk sdg ssi
  have h4 := VG.Proof.Weierstrass.X86.below_le_sub (sp := s.gpr .esp) (a := 4) (b := 24) (by decide) lo
  refine ⟨⟨rfl, rfl, ps, ds, ss, sa.symm, rs, fp, fd, fsi, fs, sp, lo, _ss⟩, ?_, ?_, ?_, ?_⟩
  · change TblsHeld p256Comb (s.withRegions (vCombRd s) (vCombWr s))
      (below (s.gpr .esp) 24 :: vCombWr s)
    simp only [TblsHeld, p256Comb_consts, Abi.constRegions_cons, Abi.constRegions_nil,
      Sig.forall_mem_const_single]
    simp only [Abi.constsHeld, List.mem_singleton, forall_eq, State.withRegions_mem]
    change (∀ i < p256W.length, s.mem.readW ((s.syms "VG_P256_COMB").setWidth 64 +
      BitVec.ofNat 64 (8 * i)) 64 = p256W.getD i 0) ∧
      ((s.syms "VG_P256_COMB").setWidth 64).toNat + 8 * p256W.length ≤ 2 ^ 32 ∧
      ∀ r ∈ below (s.gpr .esp) 24 :: vCombWr s,
        Region.Disjoint ⟨(s.syms "VG_P256_COMB").setWidth 64, 8 * p256W.length⟩ r
    refine ⟨held, ?_, ?_⟩
    · simp only [BitVec.toNat_setWidth]; omega_using [fit]
    · intro r hr
      simp only [vCombWr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact st
      · exact dw _ (by rw [wr]; simp [ptr])
  · exact spk.symm.sub_right h4
  · exact sdg.symm.sub_right h4
  · exact ssi.symm.sub_right h4

theorem vComb_regions {s : State} (h : vCombSpec.pre s) :
    s.rd = [⟨ptr s 0, 65⟩, ⟨ptr s 1, 32⟩, ⟨ptr s 2, 64⟩] ++ Abi.constRegions (fun n => (s.syms n).setWidth 64) p256Comb.combConsts ∧
    s.wr = [⟨ptr s 3, 8192⟩, ⟨argAddr s 0, 16⟩] := by
  sig_pre [vCombSpec, Spec.Ecdsa.P256.inst, Proof.Ecdsa.verifyContract,
    Proof.Ecdsa.verifySig, Spec.P256.curve, Spec.Ecdsa.scratchWords, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes, p256Comb_consts,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
  obtain ⟨_, _, hd, _, _, _, _, _, _, ht, hw, _⟩ := h
  refine ⟨?_, hw⟩
  rw [← List.take_append_drop (s.rd.length - 1) s.rd, ht, hd]
  simp only [p256Comb_consts, Abi.constRegions_cons, Abi.constRegions_nil, ptr]

end VG.Proof.Ecdsa.Verify.X86

end

/-! # Verified P-256 signature verification using the x86 comb -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Ecdsa.X86 VG.Proof.Weierstrass

def vCombSatState : State := { combSatState with
  rd := [⟨0x1000, 65⟩, ⟨0x2000, 32⟩, ⟨0x3000, 64⟩, ⟨0x100000, 73856⟩]
  wr := [⟨0x4000, 8192⟩, ⟨0x20004, 16⟩] }

theorem vCombSat_spec : vCombSpec.pre vCombSatState := by
  have a0 : arg vCombSatState 0 = 0x1000 := (combSat_arg 0 (by decide)).trans (by decide)
  have a1 : arg vCombSatState 1 = 0x2000 := (combSat_arg 1 (by decide)).trans (by decide)
  have a2 : arg vCombSatState 2 = 0x3000 := (combSat_arg 2 (by decide)).trans (by decide)
  have a3 : arg vCombSatState 3 = 0x4000 := (combSat_arg 3 (by decide)).trans (by decide)
  have held : ∀ i < p256W.length, vCombSatState.mem.readW
      ((vCombSatState.syms "VG_P256_COMB").setWidth 64 + BitVec.ofNat 64 (8 * i)) 64 = p256W.getD i 0 :=
    combSatMem_held
  generalize e : vCombSatState = s
  sig_pre [vCombSpec, Spec.Ecdsa.P256.inst, Proof.Ecdsa.verifyContract,
    Proof.Ecdsa.verifySig, Spec.P256.curve, Spec.Ecdsa.scratchWords, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes, p256Comb_consts,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  subst s
  refine ⟨by decide, by decide, ?_, held, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p256W_length]; rfl
  · rw [p256W_length]; decide
  · rw [p256W_length]
    intro r hr
    change r ∈ [⟨0x4000, 8192⟩, ⟨0x20004, 16⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · rw [p256W_length]; exact Region.disjoint_of_sep (by decide)
  · rw [p256W_length]; exact Region.disjoint_of_sep (by decide)
  · rw [a0, a1, a2, a3]
    refine ⟨rfl, rfl, ?_⟩
    repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide

theorem vComb_verified (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86.Inv.InvSounds) : Verified X86.target vCombCode vCombSpec := by
  have hs : ∃ s, vCombSpec.pre s := ⟨vCombSatState, vCombSat_spec⟩
  have sl : ∃ s, vCombLocal.pre s := ⟨_, vComb_pre vCombSat_spec⟩
  have hv : Verified X86.target vCombCode vCombLocal := Verified.of_correct (k := vCombLocal)
    (fun s h => by obtain ⟨tr, t, e, a, p⟩ := vComb_ok hL hI h; exact ⟨tr, t, e, a, p⟩)
    (vComb_ct hL hI) (.refl sl)
  refine Verified.narrowTo hv vCombRd vCombWr (fun _ h => vComb_pre h) ?_ ?_ ?_ ?_ hs
  · intro s h a n ⟨r, hr, hc⟩
    obtain ⟨rd, wr⟩ := vComb_regions h
    refine ⟨r, ?_, hc⟩
    rw [rd, wr]
    simp only [vCombRd, vCombWr] at hr
    generalize Abi.constRegions (fun n => (s.syms n).setWidth 64) p256Comb.combConsts = C at hr ⊢
    simp only [List.cons_append, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | h | rfl <;> simp [h]
  · intro s h a n ⟨r, hr, hc⟩
    refine ⟨r, ?_, hc⟩
    rw [(vComb_regions h).2]
    simp only [vCombWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst r
    exact List.mem_cons_self ..
  · intro s t _ h
    sig_post [vCombSpec, Spec.Ecdsa.P256.inst, Proof.Ecdsa.verifyContract,
      Proof.Ecdsa.verifySig, Spec.P256.curve, Spec.Ecdsa.scratchWords, X86.abi,
      X86.argSlots, X86.argVal, X86.argBytes, Abi.withConsts]
    have er : (t.gpr .edx ++ t.gpr .eax).setWidth 32 = t.gpr .eax := BitVec.setWidth_append_eq_right
    rw [er]
    simpa only [vCombLocal, VPost, State.withRegions_mem, State.withRegions_gpr,
      arg_withRegions, ptr, show p256Comb.C = Spec.P256.curve from rfl,
      Spec.P256.curve, Nat.reduceMul, Nat.reduceAdd] using h
  · intro s t _ _ h
    sig_pub [vCombSpec, Spec.Ecdsa.P256.inst, Proof.Ecdsa.verifyContract,
      Proof.Ecdsa.verifySig, Spec.P256.curve, Spec.Ecdsa.scratchWords, X86.abi,
      X86.argSlots, X86.argVal, X86.argBytes, p256Comb_consts, Abi.withConsts] at h
    obtain ⟨he, hy, inputs, a0, a1, a2, a3⟩ := h
    have eqBytes := (List.map_inj_right (fun (a b : BitVec 8) h => BitVec.eq_of_toNat_eq h)).mp inputs
    have parts := List.append_inj eqBytes (by simp only [List.length_append,Weierstrass.length_bytesAt])
    have key := (List.append_inj parts.1 (by simp only [Weierstrass.length_bytesAt])).1
    refine ⟨he,?_,hy,?_,?_⟩
    · intro j hj
      have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega_using [hj]
      rcases hj' with rfl|rfl|rfl|rfl
      · exact a0
      · exact a1
      · exact a2
      · exact a3
    · simpa only [State.withRegions_mem,ptr,arg_withRegions,
        show 1+2*p256Comb.C.len=65 from rfl,show 2*p256Comb.C.len=64 from rfl] using key
    · simpa only [State.withRegions_mem,ptr,arg_withRegions,
        show 1+2*p256Comb.C.len=65 from rfl,show 2*p256Comb.C.len=64 from rfl] using parts.2

/-- A state satisfying `verifyHashContract`'s precondition: `vCombSatState`'s
memory and table, with five arguments, `0x3000` bytes of hash at `0x2000`. -/
def vCombHashSatState : State := { combSatState with
  rd := [⟨0x1000, 65⟩, ⟨0x2000, 0x3000⟩, ⟨0x4000, 64⟩, ⟨0x100000, 73856⟩]
  wr := [⟨0x8000, 8192⟩, ⟨0x20004, 20⟩] }

theorem vCombHashSat_pre :
    (Spec.Ecdsa.P256.inst.verifyHashContract (X86.abi.withConsts p256Comb.combConsts)
      (24 + Impl.Ecdsa.X86.VerifyHash.frameBytes)).pre vCombHashSatState := by
  have a0 : arg vCombHashSatState 0 = 0x1000 := (combSat_arg 0 (by decide)).trans (by decide)
  have a1 : arg vCombHashSatState 1 = 0x2000 := (combSat_arg 1 (by decide)).trans (by decide)
  have a2 : arg vCombHashSatState 2 = 0x3000 := (combSat_arg 2 (by decide)).trans (by decide)
  have a3 : arg vCombHashSatState 3 = 0x4000 := (combSat_arg 3 (by decide)).trans (by decide)
  have a4 : arg vCombHashSatState 4 = 0x8000 := (combSat_arg 4 (by decide)).trans (by decide)
  have held : ∀ i < p256W.length, vCombHashSatState.mem.readW
      ((vCombHashSatState.syms "VG_P256_COMB").setWidth 64 + BitVec.ofNat 64 (8 * i)) 64 = p256W.getD i 0 :=
    combSatMem_held
  generalize e : vCombHashSatState = s
  sig_pre [Spec.Ecdsa.P256.inst, Spec.Ecdsa.Instance.verifyHashContract,
    Spec.Ecdsa.Instance.verifyHashSig, Spec.P256.curve, Spec.Ecdsa.scratchWords, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes, p256Comb_consts,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  subst s
  refine ⟨by decide, by decide, ?_, held, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p256W_length]; rfl
  · rw [p256W_length]; decide
  · rw [p256W_length]
    intro r hr
    change r ∈ [⟨0x8000, 8192⟩, ⟨0x20004, 20⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · rw [p256W_length]; exact Region.disjoint_of_sep (by decide)
  · rw [p256W_length]; exact Region.disjoint_of_sep (by decide)
  · decide
  · rw [a0, a1, a2, a3, a4]
    refine ⟨rfl, rfl, ?_⟩
    repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide

/-- `vg_ecdsa_p256_verify`, taking the hash function's output: the comb's
verification, run on the `len` bytes of the hash, in a frame of `frameBytes`
more bytes of stack (`Hash.verifyHash_verifiedC`, for its table). -/
theorem vCombHash_verified (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86.Inv.InvSounds) :
    Verified X86.target
      (Impl.Ecdsa.X86.VerifyHash.verifyHash Spec.Ecdsa.P256.inst.curve.len false vCombCode)
      (Spec.Ecdsa.P256.inst.verifyHashContract (X86.abi.withConsts p256Comb.combConsts)
        (24 + Impl.Ecdsa.X86.VerifyHash.frameBytes)) :=
  Hash.verifyHash_verifiedC Proof.Ecdsa.Verify.p256_len (by decide) (vComb_verified hL hI)
    vComb_sp.1 vComb_sp.2 (by taint_decide) ⟨_, vCombHashSat_pre⟩

end VG.Proof.Ecdsa.Verify.X86
