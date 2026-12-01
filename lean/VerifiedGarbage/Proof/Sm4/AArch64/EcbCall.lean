module
public import VerifiedGarbage.Impl.Sm4.AArch64.Fn
public meta import VerifiedGarbage.Impl.Sm4.AArch64.Fn
public import VerifiedGarbage.Proof.Sm4.AArch64.Ecb
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.Depth

public import VerifiedGarbage.Proof.Sm4.AArch64.CbcVerified
public import VerifiedGarbage.Impl.Sm4.AArch64.EcbFew
public import VerifiedGarbage.Proof.Modes.Ctr
public import VerifiedGarbage.Proof.Sm4.CtrCipher
public import VerifiedGarbage.Proof.Sm4.Scratch
meta import VerifiedGarbage.Impl.Sm4.AArch64.EcbFew
meta import VerifiedGarbage.Proof.Sm4.AArch64.CbcVerified
meta import VerifiedGarbage.Proof.Sm4.AArch64.Link
meta import VerifiedGarbage.Proof.Modes.AArch64.Ecb
import VerifiedGarbage.Proof.Sm4.AArch64.Link
import VerifiedGarbage.Proof.Modes.AArch64.Ecb
import VerifiedGarbage.Proof.Framework.AArch64.StackScratchWipe
import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Sm4.AArch64.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sm4.AArch64.CryptSum
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.RegSet
meta import VerifiedGarbage.Proof.Framework.AArch64.StackScratchWipe
import VerifiedGarbage.Proof.Sm4.AArch64.LayersLit
meta import VerifiedGarbage.Proof.Sm4.AArch64.Ecb
meta import VerifiedGarbage.Impl.StackScratch.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.Depth
meta import VerifiedGarbage.Proof.Framework.AArch64.Call
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Sm4.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Sm4.AArch64.CryptSum
meta import VerifiedGarbage.Proof.Sm4.AArch64.LayersLit
public import VerifiedGarbage.Proof.Sm4.Contract

/-!
# SM4 ECB on AArch64 meets its contracts

`vg_sm4_ecb_encrypt` and `vg_sm4_ecb_decrypt` (`ecbFew`) are the modes'
generic ECB (`Proof.Modes.AArch64.ecb_wp`): fewer than seven blocks over the
one-block core of the direction (`ecbShort_wp`), otherwise over the bitsliced
core (`ecbLong_wp`). `ecbFew_verified` proves the two together with their
working space as an argument, constant time by the taint analysis;
`ecbFew_framed` has it on the stack, zeroed on return: 3264 bytes, 408 words.
-/

@[expose] public section

namespace VG.Proof.Sm4.AArch64

open VG VG.AArch64 VG.Impl.Sm4.AArch64
open VG.Proof.Sm4 (specDirA)

/-! ## A few blocks, one at a time -/

open VG.Proof.Modes.AArch64 (KeepsReg)

/-- The ECB contracts with `scratch: *mut [u64; 408]`, as `sig_pre` evaluates
them. -/
def ecbShortAArch64 (d : Spec.Sm4.Direction) : Contract AArch64.isa where
  pre s :=
    let sched : Region := ⟨s.gpr .x0, 128⟩
    let data : Region := ⟨s.gpr .x1, (s.gpr .x2).toNat * 16⟩
    let scr : Region := ⟨s.gpr .x3, 3264⟩
    s.rd = [sched] ∧ s.wr = [data, scr] ∧ sched.Disjoint data ∧ sched.Disjoint scr ∧ data.Disjoint scr ∧
      (s.gpr .x0).toNat + 128 ≤ 2 ^ 64 ∧ (s.gpr .x1).toNat + (s.gpr .x2).toNat * 16 ≤ 2 ^ 64 ∧
      (s.gpr .x3).toNat + 3264 ≤ 2 ^ 64
  post s s' :=
    Spec.Sm4.blocksAt s'.mem (s.gpr .x1) (s.gpr .x2).toNat =
      Spec.Sm4.ecb (Spec.Sm4.scheduleAt s.mem (s.gpr .x0)) d
        (Spec.Sm4.blocksAt s.mem (s.gpr .x1) (s.gpr .x2).toNat)
  pub s₁ s₂ :=
    s₁.sp = s₂.sp ∧ s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
      s₁.gpr .x3 = s₂.gpr .x3

attribute [local irreducible] Spec.Sm4.cipher Spec.Sm4.invCipher in
/-- The bitsliced core's cipher is the contract's, without unfolding it. -/
theorem longCipher_eq (d : Spec.Sm4.Direction) :
    ((dirCoreSpec (callDir d)).toBlock rfl).cipher = Serial.dirCipher d := by cases d <;> rfl

/-- The modes' ECB of the blocks' bytes is the contract's of the blocks. -/
theorem ecb_of_blocks {K : Spec.Sm4.Schedule} {d : Spec.Sm4.Direction} {m m' : Mem} {D : Addr} {n : Nat}
    (h : Proof.Modes.blocksOf 16 m' D n = (Proof.Modes.blocksOf 16 m D n).map (Serial.dirCipher d K)) :
    Spec.Sm4.blocksAt m' D n = Spec.Sm4.ecb K d (Spec.Sm4.blocksAt m D n) := by
  have hb : ∀ j < n, Spec.Sm4.blockAt m' (D + BitVec.ofNat 64 (16 * j)) =
      (match d with | .encrypt => Spec.Sm4.encryptBlock K | .decrypt => Spec.Sm4.decryptBlock K)
        (Spec.Sm4.blockAt m (D + BitVec.ofNat 64 (16 * j))) := fun j hj => by
    have e := congrArg (fun l => l[j]?) h
    simp only [Proof.Modes.blocksOf, List.map_map, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Function.comp_apply, Option.some.injEq] at e
    rw [Proof.Sm4.bytesAt_eq_blockAt, Proof.Sm4.bytesAt_eq_blockAt] at e
    cases d
    · simp only [Serial.dirCipher, Spec.Sm4.cipher, Proof.Sm4.ofFn_toList] at e
      exact Vector.toList_inj.mp e
    · simp only [Serial.dirCipher, Spec.Sm4.invCipher, Proof.Sm4.ofFn_toList] at e
      exact Vector.toList_inj.mp e
  simp only [Spec.Sm4.blocksAt, Spec.Sm4.ecb, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  rw [Function.comp_apply, hb j (List.mem_range.mp hj)]
  cases d <;> rfl

/-- The one-block core of each direction, and what it computes. -/
theorem ecbShort_wp (d : Spec.Sm4.Direction) {s₀ : State} (hs : (ecbShortAArch64 d).pre s₀) :
    WP isa (ecbShort d) s₀ fun s' => (∀ i < 10, s'.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19) =
      s₀.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19)) ∧ (ecbShortAArch64 d).post s₀ s' := by
  obtain ⟨hrd, hwr, dKD, dKS, dDS, fitK, fitD, fitS⟩ := hs
  have hwS : (⟨s₀.gpr .x3, 8 * 408⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  have e16 : 8 * 2 * (s₀.gpr .x2).toNat = (s₀.gpr .x2).toNat * 16 := by omega_using []
  cases d
  · refine WP.mono (Proof.Modes.AArch64.ecb_wp Serial.blockSpec (data := .x1) (nR := .x2) (scr := .x3)
      (by decide) (by decide) (by decide)
      (B := s₀.gpr .x3) (D := s₀.gpr .x1) (n := (s₀.gpr .x2).toNat)
      (k := Spec.Sm4.scheduleAt s₀.mem (s₀.gpr .x0)) rfl rfl rfl ⟨hwS, fitS⟩
      (by rw [hwr, Serial.core_bw, e16]; exact List.mem_cons_self) (by rw [Serial.core_bw, e16]; exact dDS)
      (by rw [Serial.core_bw, e16]; exact fitD)
      ⟨s₀.gpr .x0, rfl, rfl, by rw [hrd]; simp, fitK, fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dKS⟩) fun s' ⟨hcs, hdata, _, _, _⟩ => ⟨hcs, ?_⟩
    rw [Serial.core_bw, show 8 * 2 = 16 from rfl] at hdata
    exact ecb_of_blocks (d := .encrypt) (by
      rw [hdata]; exact congrArg (fun f => List.map f _) (funext fun b => Serial.cipher_eq _ ▸ rfl))
  · refine WP.mono (Proof.Modes.AArch64.ecb_wp Serial.decBlockSpec (data := .x1) (nR := .x2) (scr := .x3)
      (by decide) (by decide) (by decide)
      (B := s₀.gpr .x3) (D := s₀.gpr .x1) (n := (s₀.gpr .x2).toNat)
      (k := Spec.Sm4.scheduleAt s₀.mem (s₀.gpr .x0)) rfl rfl rfl ⟨hwS, fitS⟩
      (by rw [hwr, Serial.decCore_bw, e16]; exact List.mem_cons_self) (by rw [Serial.decCore_bw, e16]; exact dDS)
      (by rw [Serial.decCore_bw, e16]; exact fitD)
      ⟨s₀.gpr .x0, rfl, rfl, by rw [hrd]; simp, fitK, fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dKS⟩) fun s' ⟨hcs, hdata, _, _, _⟩ => ⟨hcs, ?_⟩
    rw [Serial.decCore_bw, show 8 * 2 = 16 from rfl] at hdata
    exact ecb_of_blocks (d := .decrypt) (by
      rw [hdata]; exact congrArg (fun f => List.map f _) (funext fun b => Serial.invCipher_eq _ ▸ rfl))

/-- Seven blocks or more. -/
theorem ecbLong_wp (d : Spec.Sm4.Direction) {s₀ : State} (hs : (ecbShortAArch64 d).pre s₀) :
    WP isa (ecbLong d) s₀ fun s' => (∀ i < 10, s'.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19) =
      s₀.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19)) ∧ (ecbShortAArch64 d).post s₀ s' := by
  obtain ⟨hrd, hwr, dKD, dKS, dDS, fitK, fitD, fitS⟩ := hs
  have hwS : (⟨s₀.gpr .x3, 8 * 408⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  have e16 : 8 * 2 * (s₀.gpr .x2).toNat = (s₀.gpr .x2).toNat * 16 := by omega_using []
  refine WP.mono (Proof.Modes.AArch64.ecb_wp ((dirCoreSpec (callDir d)).toBlock rfl) (data := .x1) (nR := .x2)
    (scr := .x3) (by decide) (by decide) (by cases d <;> decide)
    (B := s₀.gpr .x3) (D := s₀.gpr .x1) (n := (s₀.gpr .x2).toNat)
    (k := Spec.Sm4.scheduleAt s₀.mem (s₀.gpr .x0)) rfl rfl rfl ⟨hwS, fitS⟩
    (by rw [hwr, dirCore_bw, e16]; exact List.mem_cons_self) (by rw [dirCore_bw, e16]; exact dDS)
    (by rw [dirCore_bw, e16]; exact fitD)
    ⟨s₀.gpr .x0, rfl, rfl, by rw [hrd]; simp, fitK, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact dKS⟩) fun s' ⟨hcs, hdata, _, _, _⟩ => ⟨hcs, ?_⟩
  rw [longCipher_eq] at hdata
  exact ecb_of_blocks hdata

/-- The two together. -/
theorem ecbFew_wp (d : Spec.Sm4.Direction) {s₀ : State} (hp : (ecbShortAArch64 d).pre s₀) :
    WP isa (ecbFew d) s₀ fun s' => (∀ i < 10, s'.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19) =
      s₀.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19)) ∧ (ecbShortAArch64 d).post s₀ s' := by
  have hsv : ∀ i < 10, Impl.Modes.AArch64.Core.savedRegs.getD i .x19 ≠ .x13 := by decide
  refine few7_wp fun s₁ g₁ m₁ rd₁ wr₁ _ _ => ?_
  have hp₁ : (ecbShortAArch64 d).pre s₁ := by
    simpa only [ecbShortAArch64, rd₁, wr₁, g₁ .x0 (by decide), g₁ .x1 (by decide),
      g₁ .x2 (by decide), g₁ .x3 (by decide)] using hp
  have transfer {s' : State}
      (h : (∀ i < 10, s'.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19) =
        s₁.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19)) ∧ (ecbShortAArch64 d).post s₁ s') :
      (∀ i < 10, s'.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19) =
        s₀.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19)) ∧ (ecbShortAArch64 d).post s₀ s' := by
    refine ⟨fun i hi => (h.1 i hi).trans (g₁ _ (hsv i hi)), ?_⟩
    simpa only [ecbShortAArch64, m₁, g₁ .x0 (by decide), g₁ .x1 (by decide), g₁ .x2 (by decide)] using h.2
  exact ⟨WP.mono (ecbShort_wp d hp₁) fun _ h => transfer h, WP.mono (ecbLong_wp d hp₁) fun _ h => transfer h⟩

theorem ecbFew_keeps_x30 (d : Spec.Sm4.Direction) : KeepsReg .x30 (ecbFew d) := by
  cases d <;> sm4_keeps_x30

theorem ecbFew_keepsV (d : Spec.Sm4.Direction) : (ecbFew d).allInstrs keepsV = true := by
  cases d <;> lit_decide

theorem ecbShortTaint_agree (d : Spec.Sm4.Direction) (s₁ s₂ : State) (_ : (ecbShortAArch64 d).pre s₁)
    (_ : (ecbShortAArch64 d).pre s₂) (hp : (ecbShortAArch64 d).pub s₁ s₂) :
    VectorTaint.Agree (VectorTaint.ofRegs [.x0, .x1, .x2, .x3]) s₁ s₂ := by
  obtain ⟨hsp, h1, h2, h3, h4⟩ := hp
  refine ⟨⟨hsp, fun r hr => ?_⟩, fun v hv => by simp [VectorTaint.ofRegs, RegSet.mem_ofList] at hv⟩
  simp only [VectorTaint.ofRegs, VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem ecbFew_ct (d : Spec.Sm4.Direction) :
    ConstantTime isa (ecbShortAArch64 d).pre (ecbShortAArch64 d).pub (ecbFew d) := by
  cases d
  · exact VG.Taint.constantTime_of_exists (A := VectorTaint.taint) (VectorTaint.ofRegs [.x0, .x1, .x2, .x3])
      (ecbShortTaint_agree .encrypt) (by taint_decide_sum [cryptSum])
  · exact VG.Taint.constantTime_of_exists (A := VectorTaint.taint) (VectorTaint.ofRegs [.x0, .x1, .x2, .x3])
      (ecbShortTaint_agree .decrypt) (by taint_decide_sum [cryptSum])

/-- A state satisfying `ecbShortAArch64`'s precondition. -/
def ecbShortSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x3000 | .x2 => 1 | .x3 => 0x4000 | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 128⟩]
  wr := [⟨0x3000, 16⟩, ⟨0x4000, 3264⟩]

theorem ecbFew_verified (d : Spec.Sm4.Direction) :
    Verified AArch64.target (ecbFew d) (Proof.Sm4.ecbScratchContract AArch64.abi d 408) :=
  Verified.of_correct (fun s hs => by
      obtain ⟨t, s', he, ⟨h₁, h₂⟩, h₃⟩ := WP.gprs' (ecbFew_keeps_x30 d) (ecbFew_wp d hs)
      exact ⟨t, s', he, modeAbi_of he h₁ h₃ (ecbFew_keepsV d), h₂⟩)
    (ecbFew_ct d) (by
    sig_implies [Proof.Sm4.ecbScratchContract, Proof.Sm4.ecbScratchSig, Spec.Sm4.ecbPost, ecbShortAArch64,
      AArch64.abi, AArch64.argRegs] [ecbShortSat] using ecbShortSat)

/-- `vg_sm4_ecb_encrypt` and `vg_sm4_ecb_decrypt`, with the working space on
the stack: 3264 bytes. -/
theorem ecbFew_framed (d : Spec.Sm4.Direction) :
    Verified AArch64.target (Impl.StackScratch.AArch64.withStackScratchWiped 3264 .x3 408 (ecbFew d))
      (Spec.Sm4.ecbContract AArch64.abi d 3264) :=
  AArch64.Verified.stackScratchWiped (sig := Spec.Sm4.ecbSig) (nm := "scratch") (e := .u64)
    (n := 408) (post := Spec.Sm4.ecbPost d AArch64.abi.ptrBits) (wa := true) (stack := 0)
    (bytes := 3264) (ecbFew_verified d) (by decide) (by decide) (by decide) (Proof.Sm4.ecbPostOut_local _ d)
    (AArch64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

end VG.Proof.Sm4.AArch64
