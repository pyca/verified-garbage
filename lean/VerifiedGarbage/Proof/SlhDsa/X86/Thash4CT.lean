module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Correct
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
import VerifiedGarbage.Proof.Sha3.X86.Lit
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Correct
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.Sha3.X86.Lit
meta import VerifiedGarbage.Proof.MlKem.X86.Common
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Contract

/-!
# SLH-DSA on x86 (32-bit), `thash4`: constant time, and `Verified`

The taint analysis proves `thash4` constant time from its entry (`τ₀`): `esp`
and `ebx` public, the writable regions the lanes, `work` (whose base `ebx`
holds) and `ks`, and the 16 bytes of arguments above the return address,
public, the first and the fourth the bases of the lanes and of `ks`. The
permutation's calls take `work` and `ks` from them, so that the analysis
places every store of the permutation, and keeps the registers its frame
saves. `thash4`'s own stores to the outputs it cannot place, after which it
knows nothing of memory but the arguments, which no store reaches.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Thash4

open VG VG.X86
open VG.Proof.MlKem.X86 (E0)
open VG.Impl.SlhDsa.X86.Thash4 (thash4)

/-- The taint at `thash4`'s entry. -/
def τ₀ : VG.X86.Taint.T :=
  { regs := .ofList [.esp, .ebx], flags := false, lens := [0, 200, 512], bases := [(.ebx, 1, 0)],
    argLen := 20, argBases := [(4, 0), (16, 2)], room := 28 }

theorem addr_zero (x : BitVec 32) : addr x 0 = x.setWidth 64 := by simp [addr]

theorem wf₀ {n : Nat} {s : State} (hp : Pre n s) : VG.X86.Taint.Wf τ₀ s := by
  have hs := hp.sp'
  have h28 := hp.sp
  refine VG.X86.Taint.Wf.entryRoom rfl ⟨fun _ => ⟨?_, ?_, ?_⟩, fun p hp' => ?_, fun _ h => (List.not_mem_nil h).elim,
    fun _ => ⟨by simp only [τ₀]; omega_using [hs], ?_⟩, fun p hp' => ?_⟩ fun _ => ⟨by simp only [τ₀]; omega_using [h28], ?_⟩
  · rw [hp.wr]; simp [τ₀, workLen]
  · rw [hp.wr]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true]
    exact ⟨⟨hp.lanes_work, hp.lanes_ks⟩, hp.work_ks, fun _ h => h.elim⟩
  · rw [hp.wr]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have h₁ := hp.lanes_fit; have h₂ := hp.work_fit; have h₃ := hp.ks_fit
    rintro r (rfl | rfl | rfl) <;> simp only [BitVec.toNat_setWidth] <;> omega_arith
  · simp only [τ₀, List.mem_singleton] at hp'
    subst hp'
    rw [addr_zero, VG.X86.Taint.region, hp.wr]; rfl
  · rw [hp.wr]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl)
    · exact VG.X86.Taint.frame_disjoint (n := 16) (by omega_using [hs]) hp.ret_lanes hp.args_lanes
    · exact VG.X86.Taint.frame_disjoint (n := 16) (by omega_using [hs]) hp.ret_work hp.args_work
    · exact VG.X86.Taint.frame_disjoint (n := 16) (by omega_using [hs]) hp.ret_ks hp.args_ks
  · simp only [τ₀, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> refine ⟨by decide, ?_⟩ <;>
      rw [addr_zero, VG.X86.Taint.region, hp.wr] <;> rfl
  · rw [hp.wr]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have e : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 28, 28⟩ : Region) = below (s.gpr .esp) 28 := by
      simp only [below]; rw [VG.X86.Taint.sub_setWidth h28]
    rw [show τ₀.room = 28 from rfl, show BitVec.ofNat 64 28 = 28#64 from rfl, e]
    rintro r (rfl | rfl | rfl)
    exacts [hp.stk_lanes, hp.stk_work, hp.stk_ks]

theorem agree₀ {n : Nat} {s₁ s₂ : State} (h₁ : Pre n s₁) (h₂ : Pre n s₂)
    (hpub : (thash4Contract shakeFam n 28).pub s₁ s₂) : VG.X86.sseTaint.Agree τ₀ s₁ s₂ := by
  obtain ⟨hesp, hbx, a0, a1, a2, a3⟩ := hpub
  have f₁ := h₁.sp'; have f₂ := h₂.sp'
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun _ => ?_, wf₀ h₁, wf₀ h₂,
    VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty, fun _ => hesp, fun k h4 hk => ?_⟩
  · simp only [τ₀, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [hesp, hbx]
  · rw [h₁.wr, h₂.wr]
    simp only [lanesR, workR, ksR, lanes, stride, work, ks, a0, a1, a3, hbx]
  · simp only [τ₀] at hk
    rw [show VG.X86.Taint.depth τ₀.stk = 0 from rfl, Nat.zero_add,
      VG.X86.Taint.argByte_eq (n := 20) (by omega_using [f₁]) h4 hk,
      VG.X86.Taint.argByte_eq (n := 20) (by omega_using [f₂]) h4 hk,
      Mem.readW_byte s₁.mem _ (Nat.mod_lt _ (by omega_using [])),
      Mem.readW_byte s₂.mem _ (Nat.mod_lt _ (by omega_using []))]
    have ha : ∀ i, i < 4 → arg s₁ i = arg s₂ i := fun i hi => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega_using [hi]
      rcases this with rfl | rfl | rfl | rfl
      exacts [a0, a1, a2, a3]
    exact congrArg _ (ha _ (by omega_using [h4, hk]))

/-! ## A state satisfying the precondition, and `Verified` -/

/-- `thash4(0x10000, 128, 64, 0x20000)`, with `work` at 0. -/
def sat : State :=
  Proof.MlKem.X86.satState (fun a => bif Nat.beq a.toNat 0x5006 then 0x01 else bif Nat.beq a.toNat 0x5008 then 0x80
      else bif Nat.beq a.toNat 0x500C then 0x40 else bif Nat.beq a.toNat 0x5012 then 0x02 else 0)
    [⟨0x5004, 12⟩, ⟨0x5010, 4⟩] [⟨0x10000, 512⟩, ⟨0, 2400⟩, ⟨0x20000, 512⟩]

theorem sat_pre {n : Nat} (hn : n ≤ 32) : Pre n sat := by
  obtain a0 : arg sat 0 = 0x10000 := by decide
  obtain a1 : arg sat 1 = 128 := by decide
  obtain a2 : arg sat 2 = 64 := by decide
  obtain a3 : arg sat 3 = 0x20000 := by decide
  obtain e0 : argAddr sat 0 = 0x5004 := by decide
  obtain e3 : argAddr sat 3 = 0x5010 := by decide
  obtain esp : sat.gpr .esp = 0x5000 := rfl
  obtain ebx : sat.gpr .ebx = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨[], trivial⟩,
    trivial⟩ <;>
    simp only [argsR, kargR, lanesR, workR, ksR, retR, lanes, stride, msgLen, ks, work, a0, a1, a2, a3, e0, e3, esp,
      ebx, workLen]
  all_goals first
    | rfl
    | decide
    | (rw [show BitVec.toNat (128 : BitVec 32) = 128 from rfl]; omega_using [hn])
    | (apply Region.disjoint_of_sep; decide)

theorem verified16 : Verified X86.target (thash4 16) (thash4Contract shakeFam 16 28) :=
  ⟨fun s hs => correct (by decide) (by decide) s hs,
    VG.Taint.constantTime (A := VG.X86.sseTaint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp)
      (by taint_decide_weak VG.Proof.Sha3.X86.dropRC),
    ⟨sat, sat_pre (by decide)⟩⟩

theorem verified32 : Verified X86.target (thash4 32) (thash4Contract shakeFam 32 28) :=
  ⟨fun s hs => correct (by decide) (by decide) s hs,
    VG.Taint.constantTime (A := VG.X86.sseTaint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp)
      (by taint_decide_weak VG.Proof.Sha3.X86.dropRC),
    ⟨sat, sat_pre (by decide)⟩⟩

/-- `thash4`'s calls and frames take 28 bytes of stack: its frame (16), the
permutation's arguments (8) and return address (4). -/
theorem thash4_stack (n : Nat) : stackUse (thash4 n) = 28 := by
  simp only [thash4, Impl.MlKem.X86.leaf, Impl.SlhDsa.X86.Thash4.lane, Impl.SlhDsa.X86.Thash4.block,
    Impl.SlhDsa.X86.Thash4.permuteCall, Impl.MlKem.X86.callWith, Impl.SlhDsa.X86.Thash4.pad,
    Impl.SlhDsa.X86.Thash4.padRows, Impl.SlhDsa.X86.Thash4.absorbRows, Impl.SlhDsa.X86.Thash4.padRow,
    Impl.SlhDsa.X86.Thash4.absorbRow, stackUse, frameBytes, Proof.Sha3.X86.permute_stack]
  decide

end VG.Proof.SlhDsa.X86.Thash4
