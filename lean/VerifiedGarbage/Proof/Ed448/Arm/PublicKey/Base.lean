module

public import VerifiedGarbage.Proof.Ed448.Arm.PublicKey.Hash
import VerifiedGarbage.Proof.Ed448.Arm.BaseLit
public import VerifiedGarbage.Proof.Ed448.Arm.BaseStep
import VerifiedGarbage.Proof.Framework.Arm.TaintSym
import VerifiedGarbage.Proof.Framework.Arm.TaintUmaal
import VerifiedGarbage.Proof.Ed25519.Arm.Whole.Wipe
public import VerifiedGarbage.Proof.Ed25519.Arm.Whole.Wrap
public import VerifiedGarbage.Proof.Framework.Arm.Contract
public import VerifiedGarbage.Impl.Ed448.Arm.PublicKey
import VerifiedGarbage.Proof.Ed448.PruneBytes
import VerifiedGarbage.Proof.X448.Arm.BitWrite
import VerifiedGarbage.Proof.Ed448.Scalar
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Ed448.Arm.BaseEncode
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.BitByte
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sha256.Stream
import VerifiedGarbage.Proof.Sha3.Arm.Stream.Pad
import VerifiedGarbage.Proof.X25519.Arm.Pass
import VerifiedGarbage.Proof.X448.Arm.Iter
import VerifiedGarbage.Proof.X448.Arm.Carry
import VerifiedGarbage.Proof.X448.Arm.Copy
import VerifiedGarbage.Proof.X448.Arm.Counters
import VerifiedGarbage.Proof.X448.Arm.Decode
import VerifiedGarbage.Proof.X448.Arm.DecodeAll
import VerifiedGarbage.Proof.X448.Arm.Fill
import VerifiedGarbage.Proof.X448.Arm.Finish
import VerifiedGarbage.Proof.X448.Arm.Initial
import VerifiedGarbage.Proof.X448.Arm.Normalize
import VerifiedGarbage.Proof.X448.Arm.Setup
import VerifiedGarbage.Proof.X448.Arm.Step
import VerifiedGarbage.Proof.X448.Bytes
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Spec.Ed448.Contract
import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Ed25519.Arm.Whole.Layout
public import VerifiedGarbage.Proof.Ed448.Arm.BaseMain
public import VerifiedGarbage.Proof.Framework.Arm.ViaSlot
import VerifiedGarbage.Proof.Framework.Arm.TaintUmaal
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ed448.Arm.BaseMain
meta import VerifiedGarbage.Proof.Framework.Arm.Exec
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Arm.TaintUmaal
meta import VerifiedGarbage.Proof.Ed448.Arm.BaseLit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData

/-! ### `Ed448.Arm.BaseVerified`, which this module and modules that import it used -/

section

/-!
# Ed448 base-point multiplication on ARMv7: `Verified`

Constant time (by taint tracking: the only branches are on the loop counters,
and every address is an argument plus a constant or a counter; with `umaal`,
by `taintU`, on the code itself), satisfiability,
and the shared contract of `Spec/`, given that the comb the code computes
encodes as `[k]B` (`Proof.Ed448.BaseCombOk`, proven with the group law in
`Proof/Ed448/CombFacts.lean`, which only the registration file imports).
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm

open VG VG.Arm VG.Impl.Ed448.Arm
open VG.Proof.Ed448 (BaseCombOk decodeLE_below)

variable {fv : Bool}

/-- `vg_ed448_scalar_base(out = r0, scalar = r1, scratch = r2)`. -/
def scalarBaseLocal : Contract Arm.isa where
  pre s :=
    let out : Region := ⟨State.addr (s.gpr .r0), 57⟩
    let scalar : Region := ⟨State.addr (s.gpr .r1), 57⟩
    let ws : Region := ⟨State.addr (s.gpr .r2), 8192⟩
    s.rd = [scalar, TBL (s.syms combSym)] ∧ s.wr = [out, ws] ∧ out.Disjoint ws ∧ scalar.Disjoint ws ∧
      (s.gpr .r0).toNat + 57 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 57 ≤ 2 ^ 32 ∧
      (s.gpr .r2).toNat + 8192 ≤ 2 ^ 32 ∧ (s.syms combSym).toNat + 1792 ≤ 2 ^ 32 ∧
      (∀ j < 224, s.mem.readW (State.addr (s.syms combSym) + BitVec.ofNat 64 (8 * j)) 64 = combWord j) ∧
      (TBL (s.syms combSym)).Disjoint ws
  post s t := Spec.Ed448.bytesAt t.mem (State.addr (s.gpr .r0)) 57 =
    Spec.Ed448.scalarBase (Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r1)) 57)
  pub s t := s.gpr .r0 = t.gpr .r0 ∧ s.gpr .r1 = t.gpr .r1 ∧ s.gpr .r2 = t.gpr .r2 ∧ s.sp = t.sp ∧
    s.syms combSym = t.syms combSym

theorem BasePre.of {s : State} (h : scalarBaseLocal.pre s) : BasePre s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem scalarBase_ok (hl : BaseCombOk) (s : State) (hs : scalarBaseLocal.pre s) :
    ∃ t s', Exec isa (scalarBase fv) s t s' ∧ abiPreserved s s' ∧ scalarBaseLocal.post s s' := by
  obtain ⟨t, s', he, h⟩ := scalarBase_comb (BasePre.of hs)
  refine ⟨t, s', he, ⟨h.1, Exec.sp he⟩, ?_⟩
  change Spec.Ed448.bytesAt s'.mem (State.addr (s.gpr .r0)) 57 =
    Spec.Ed448.encodePoint (Spec.Ed448.pointMul _ Spec.Ed448.basePoint)
  rw [h.2, hl _ (decodeLE_below (by simp [Spec.Ed448.bytesAt]))]

theorem scalarBase_ct : ConstantTime isa scalarBaseLocal.pre scalarBaseLocal.pub (scalarBase fv) := by
  obtain ha : ∀ s₁ s₂, scalarBaseLocal.pre s₁ → scalarBaseLocal.pre s₂ → scalarBaseLocal.pub s₁ s₂ →
      VG.Arm.Taint.AgreeS [combSym] (Taint.ofRegs [.r0, .r1, .r2]) s₁ s₂ := by
    intro s₁ s₂ _ _ ⟨h1, h2, h3, _, h5⟩
    refine ⟨Taint.agree_ofRegs fun r hr => ?_, fun n hn => by rw [List.mem_singleton.mp hn]; exact h5⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  cases fv
  · exact VG.Taint.constantTime (A := taintSym [combSym]) (Taint.ofRegs [.r0, .r1, .r2]) ha (by native_taint_decide)
  · exact VG.Taint.constantTime (A := taintSymU [combSym]) (Taint.ofRegs [.r0, .r1, .r2]) ha (by native_taint_decide)

end VG.Proof.Ed448.Arm

end

end

/-!
# `vg_ed448_scalar_base` for either multiplication, by the address in its caller's frame

`vg_ed448_scalar_base` is the same code for either multiplication of the
field (`Impl.Ed448.Arm.scalarBaseSlot`): it calls it by the address its
caller stores at `sp + BASESLOT` (`baseSlot`), under the lifted contract
(`baseSlotLocal`, `Proof/Framework/Arm/ViaSlot.lean`).
-/

section

@[expose] public section

namespace VG.Proof.Ed448.Arm

open VG VG.Arm VG.Impl.Ed448.Arm
open VG.Proof.Ed448 (BaseCombOk)
open VG.Proof.Arm (Contract.slot Exec.viaSlotAt_ok ConstantTime.viaSlotAt noFrames_viaSlotAt)
open VG.Proof.Ed25519.Arm (Whole.FR)
open VG.Impl.Ed448.Arm (combSym combWord)

variable {fv : Bool}

/-- The lifted contract of `vg_ed448_scalar_base`, which calls the
multiplication by the address at `sp + BASESLOT`. -/
abbrev baseSlotLocal (fv : Bool) : Contract isa :=
  Contract.slot (Impl.X448.Arm.mulName fv) BASESLOT scalarBaseLocal

theorem scalarBase_icallFree : VG.Proof.Arm.Code.icallFree (scalarBase fv) = true := by
  cases fv <;> lit_decide

theorem scalarBase_noFrames : (scalarBase fv).noFrames = true := by cases fv <;> lit_decide

theorem scalarBaseS_noFrames : (scalarBaseSlot fv).noFrames = true := by
  rw [scalarBaseSlot, noFrames_viaSlotAt]; exact scalarBase_noFrames

theorem scalarBaseS_ok (hl : BaseCombOk) : ∀ s, (baseSlotLocal fv).pre s →
    ∃ t s', Exec isa (scalarBaseSlot fv) s t s' ∧ abiPreserved s s' ∧ (baseSlotLocal fv).post s s' :=
  Exec.viaSlotAt_ok (by decide) scalarBase_noFrames (scalarBase_ok hl)

theorem scalarBaseS_ct (hl : BaseCombOk) :
    ConstantTime isa (baseSlotLocal fv).pre (baseSlotLocal fv).pub (scalarBaseSlot fv) :=
  ConstantTime.viaSlotAt (by decide) scalarBase_icallFree scalarBase_noFrames (scalarBase_ok hl)
    scalarBase_ct fun _ _ h => h.2.2.2.1

/-- The slot of the caller's frame (at `E`) that holds the multiplication's address. -/
def baseSlotR (E : BitVec 32) : Region := ⟨State.addr E + BitVec.ofNat 64 BASESLOT, 4⟩

theorem baseSlotR_sub (E : BitVec 32) : Region.Sub (baseSlotR E) (Whole.FR E) :=
  Offset.sub_base _ (by decide : BASESLOT + 4 ≤ 248)

/-- The multiplication's address, stored in the frame by `baseSlot`, which
writes only `r3`, `r12` and the slot. -/
theorem baseSlot_ok {E : BitVec 32} {g : Reg → BitVec 32} {m₀ : Mem} {R W : List Region} {t : State}
    (hc : VG.Proof.Ed25519.Arm.Whole.Ctx E g m₀ R W t) (htop : E.toNat + 272 ≤ 2 ^ 32) :
    WP isa (.block (baseSlot fv)) t fun u => VG.Proof.Ed25519.Arm.Whole.Ctx E g m₀ R W u ∧
      Frame [baseSlotR E] t.mem u.mem ∧
      u.mem.readW (State.addr E + BitVec.ofNat 64 BASESLOT) 32 = u.syms (Impl.X448.Arm.mulName fv) ∧
      (∀ r, r ≠ .r3 → r ≠ .r12 → u.gpr r = t.gpr r) := by
  have hw : InRegions t.wr (State.addr E + BitVec.ofNat 64 BASESLOT) 4 :=
    hc.writable_frame (Offset.contains_base _ (by decide) (by decide))
  have ha : State.addr (E + BitVec.ofNat 32 BASESLOT) = State.addr E + BitVec.ofNat 64 BASESLOT :=
    addr_add (by simp only [BASESLOT]; omega_using [htop])
  apply WP.of_runBlock
  simp only [baseSlot, runBlock_cons, runStep_some, runBlock_nil, exec, show BASESLOT < 256 by decide,
    show (0 : Nat) < 4096 by decide, ite_true, State.store32, RegUpd.gpr_setReg, RegUpd.wr_setReg,
    RegUpd.sp_setReg, reduceCtorEq, ite_false, BitVec.add_zero, hc.sp, ha, hw, RegUpd.mem_setReg,
    Option.some.injEq, exists_eq_left']
  refine ⟨hc.of_frame rfl rfl hc.sp.symm (fun r hr _ => ?_) (ws := [baseSlotR E])
      ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _))
      (fun R hR => by rw [List.mem_singleton.mp hR]; exact .inl (baseSlotR_sub E)),
    (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _),
    by rw [Mem.readW_writeW_self32]; rfl, fun r h3 h12 => ?_⟩
  · have h3 : r ≠ .r3 := fun h => by subst h; exact (by decide : Reg.r3 ∉ preserved) hr
    have h12 : r ≠ .r12 := fun h => by subst h; exact (by decide : Reg.r12 ∉ preserved) hr
    simp only [RegUpd.gpr_setReg_of_ne _ _ h12, RegUpd.gpr_setReg_of_ne _ _ h3]
  · simp only [h12, h3, ite_false]

end VG.Proof.Ed448.Arm

end

end

/-! ### `Ed448.Arm.PublicKey.Prune`, which this module and modules that import it used -/

section

/-!
# Ed448 public-key derivation on ARMv7: pruning the hash in place

`pruneOps` clears bits 0–1 of byte 0 of the hash, sets bit 7 of byte 55 and
clears byte 56, from `r12`; the 57 bytes are then `Spec.Ed448.prune` of the
hash (`prune_step`, by `Proof.Ed448.prune_bytes`).
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm.PublicKey

open VG VG.Arm VG.Impl.Ed448.Arm.PublicKey VG.Impl.Ed25519.Arm.Whole
open VG.Proof.X25519.Arm (wp_ldrb wp_strb wp_dp wp_movw op2_imm)
open VG.Proof.X448.Arm (writeW8_apply)
open VG.Proof.Ed25519.Arm (Whole.FR)
open VG.Impl.Ed448.Arm (combSym combWord)

variable {fv : Bool}

/-! ## The bytes -/

theorem bytesAt_split (m : Mem) (q : Addr) :
    Spec.Ed448.bytesAt m q 57 = m q :: (Spec.Ed448.bytesAt m (q + BitVec.ofNat 64 1) 54 ++
      [m (q + BitVec.ofNat 64 55), m (q + BitVec.ofNat 64 56)]) := by
  have b1 : Spec.X25519.bytesAt m q 1 = [m q] := by
    simp [Spec.X25519.bytesAt]
  have b2 : ∀ p : Addr, Spec.X25519.bytesAt m p 2 = [m p, m (p + BitVec.ofNat 64 1)] := fun p => by
    simp [Spec.X25519.bytesAt, List.range_succ]
  rw [Proof.Ed448.bytesAt_eq, show 57 = 1 + (54 + 2) from rfl, VG.Proof.X25519.bytesAt_add,
    VG.Proof.X25519.bytesAt_add, b1, b2, Offset.add_add, Offset.add_add]
  rfl

theorem decodeLE_split (m : Mem) (q : Addr) :
    Spec.Ed448.decodeLE (Spec.Ed448.bytesAt m q 57) = (m q).toNat + 256 *
      (Spec.Ed448.decodeLE (Spec.Ed448.bytesAt m (q + BitVec.ofNat 64 1) 54) + 2 ^ 432 *
        ((m (q + BitVec.ofNat 64 55)).toNat + 256 * (m (q + BitVec.ofNat 64 56)).toNat)) := by
  rw [bytesAt_split, Spec.Ed448.decodeLE, Proof.Ed448.decodeLE_append]
  have hl : (Spec.Ed448.bytesAt m (q + BitVec.ofNat 64 1) 54).length = 54 := by simp [Spec.Ed448.bytesAt]
  rw [hl, show (256 : Nat) ^ 54 = 2 ^ 432 by decide +kernel]
  simp only [Spec.Ed448.decodeLE, Nat.mul_zero, Nat.add_zero]

/-! ## The instructions -/

theorem and_fc : ∀ x : BitVec 8, (x.setWidth 32 &&& 0xfc#32).setWidth 8 = BitVec.ofNat 8 (x.toNat &&& 252) := by
  decide

theorem or_80 : ∀ x : BitVec 8, (x.setWidth 32 ||| 0x80#32).setWidth 8 = BitVec.ofNat 8 (x.toNat ||| 128) := by
  decide

theorem pruneOps_ok {s : State} {q : Addr} (hq : State.addr (s.gpr .r12) = q)
    (hfit : (s.gpr .r12).toNat + 57 ≤ 2 ^ 32) (hw : ∀ j < 57, InRegions s.wr (q + BitVec.ofNat 64 j) 1) :
    WP isa (.block pruneOps) s fun t =>
      t.mem = ((s.mem.writeW q (BitVec.ofNat 8 ((s.mem q).toNat &&& 252))).writeW
        (q + BitVec.ofNat 64 55) (BitVec.ofNat 8 ((s.mem (q + BitVec.ofNat 64 55)).toNat ||| 128))).writeW
          (q + BitVec.ofNat 64 56) (0 : BitVec 8) ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ ∀ r, r ≠ .r0 → t.gpr r = s.gpr r := by
  have hr : ∀ j < 57, InRegions (s.rd ++ s.wr) (q + BitVec.ofNat 64 j) 1 := fun j hj => by
    obtain ⟨R, hR, hc⟩ := hw j hj
    exact ⟨R, List.mem_append_right _ hR, hc⟩
  have ea : ∀ j < 57, State.addr (s.gpr .r12 + BitVec.ofNat 32 j) = q + BitVec.ofNat 64 j := fun j hj => by
    rw [addr_add (by omega_using [hfit, hj]), hq]
  have e0 : q + BitVec.ofNat 64 0 = q := BitVec.add_zero q
  have ne55 : q + BitVec.ofNat 64 55 ≠ q := by
    intro h
    have := congrArg (fun x => (x - q).toNat) h
    simp only [BitVec.sub_self, Offset.add_sub_cancel_left] at this
    exact absurd this (by decide)
  unfold pruneOps
  refine wp_ldrb (a := q) (by decide) (by rw [ea 0 (by decide), e0]) (by rw [← e0]; exact hr 0 (by decide))
    fun s1 v1 => ?_
  refine wp_dp (op2_imm (by decide)) fun s2 v2 => ?_
  refine wp_strb (a := q) (by decide)
    (by rw [v2.other _ (by decide), v1.other _ (by decide), ea 0 (by decide), e0])
    (by rw [v2.wr, v1.wr, ← e0]; exact hw 0 (by decide)) fun s3 v3 => ?_
  refine wp_ldrb (a := q + BitVec.ofNat 64 55) (by decide)
    (by rw [v3.gpr, v2.other _ (by decide), v1.other _ (by decide), ea 55 (by decide)])
    (by rw [v3.rd, v3.wr, v2.rd, v2.wr, v1.rd, v1.wr]; exact hr 55 (by decide)) fun s4 v4 => ?_
  refine wp_dp (op2_imm (by decide)) fun s5 v5 => ?_
  refine wp_strb (a := q + BitVec.ofNat 64 55) (by decide)
    (by rw [v5.other _ (by decide), v4.other _ (by decide), v3.gpr, v2.other _ (by decide),
      v1.other _ (by decide), ea 55 (by decide)])
    (by rw [v5.wr, v4.wr, v3.wr, v2.wr, v1.wr]; exact hw 55 (by decide)) fun s6 v6 => ?_
  refine wp_movw fun s7 v7 => ?_
  refine wp_strb (a := q + BitVec.ofNat 64 56) (by decide)
    (by rw [v7.other _ (by decide), v6.gpr, v5.other _ (by decide), v4.other _ (by decide), v3.gpr,
      v2.other _ (by decide), v1.other _ (by decide), ea 56 (by decide)])
    (by rw [v7.wr, v6.wr, v5.wr, v4.wr, v3.wr, v2.wr, v1.wr]; exact hw 56 (by decide)) fun t vt =>
      WP.block_nil ⟨?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · have r2 : s2.gpr .r0 = (s.mem q).setWidth 32 &&& 0xfc#32 := by
      rw [v2.gpr]; change s1.gpr .r0 &&& _ = _; rw [v1.gpr]; rfl
    have m3 : s3.mem = s.mem.writeW q ((s2.gpr .r0).setWidth 8) := by rw [v3.mem, v2.mem, v1.mem]
    have r5 : s5.gpr .r0 = (s.mem (q + BitVec.ofNat 64 55)).setWidth 32 ||| 0x80#32 := by
      rw [v5.gpr]; change s4.gpr .r0 ||| _ = _
      rw [v4.gpr, m3, writeW8_apply, ite_eq_right ne55]; rfl
    rw [vt.mem, v7.mem, v6.mem, v5.mem, v4.mem, m3, v7.gpr, r5, r2, and_fc, or_80]
    rfl
  · rw [vt.sp, v7.sp, v6.sp, v5.sp, v4.sp, v3.sp, v2.sp, v1.sp]
  · rw [vt.rd, v7.rd, v6.rd, v5.rd, v4.rd, v3.rd, v2.rd, v1.rd]
  · rw [vt.wr, v7.wr, v6.wr, v5.wr, v4.wr, v3.wr, v2.wr, v1.wr]
  · rw [vt.gpr, v7.other r hr, v6.gpr, v5.other r hr, v4.other r hr, v3.gpr, v2.other r hr, v1.other r hr]

end VG.Proof.Ed448.Arm.PublicKey

end

end

/-!
# Ed448 public-key derivation on ARMv7: the pruning, the scalar's call, and the whole

`prune_step`: the hash's first 57 bytes pruned in place (`Spec.Ed448.prune`);
`base_step`: `vg_ed448_scalar_base` called on them, given the reference
comb's agreement with the specification (`BaseCombOk`, a hypothesis);
`wipe_step`: the frame cleared. `publicKey_ok`: the whole function, in
Ed25519's frame on this target (`Whole.wrap_ok`).
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm.PublicKey

open VG VG.Arm VG.Impl.Ed448.Arm.PublicKey VG.Impl.Ed25519.Arm.Whole
open VG.Proof.Ed25519.Arm (Whole.Within Whole.FR Whole.valid Whole.call_ok Whole.Ctx.zeroWords
  Whole.base Whole.base_addr Whole.base_top Whole.stack Whole.Saved Whole.entered Whole.saved_ctx
  Whole.saved_words Whole.saved_frame Whole.bodyRd Whole.bodyWr Whole.wrap_ok)
open VG.Proof.X448.Arm (writeW8_apply off_eq_iff)
open VG.Proof.Ed448 (BaseCombOk)
open VG.Proof.Arm (Contract.slot_pre Contract.slot_post slotReg slotAddr)

variable {fv : Bool}

variable {L : Lay} {g : Reg → BitVec 32} {m₀ : Mem} {t : State}

/-- Where the hash, and then the scalar, is. -/
abbrev hq (L : Lay) : Addr := State.addr L.E + BitVec.ofNat 64 HASH

/-! ## Pruning -/

theorem bytesAt_take57 (m : Mem) (p : Addr) :
    (Spec.Ed448.bytesAt m p 114).take 57 = Spec.Ed448.bytesAt m p 57 := by
  simp [Spec.Ed448.bytesAt, ← List.map_take, List.take_range]

theorem pruned_value {m : Mem} {q : Addr} :
    Spec.Ed448.decodeLE (Spec.Ed448.bytesAt (((m.writeW q (BitVec.ofNat 8 ((m q).toNat &&& 252))).writeW
        (q + BitVec.ofNat 64 55) (BitVec.ofNat 8 ((m (q + BitVec.ofNat 64 55)).toNat ||| 128))).writeW
          (q + BitVec.ofNat 64 56) (0 : BitVec 8)) q 57) =
      (Spec.Ed448.decodeLE (Spec.Ed448.bytesAt m q 57) &&& (2 ^ 448 - 4)) ||| 2 ^ 447 := by
  have ne : ∀ i j, i < 57 → j < 57 → i ≠ j → q + BitVec.ofNat 64 i ≠ q + BitVec.ofNat 64 j :=
    fun i j hi hj h e => h ((off_eq_iff q (by omega_using [hi]) (by omega_using [hj])).mp e)
  have z : q + BitVec.ofNat 64 0 = q := BitVec.add_zero q
  have ne0 : ∀ j, 0 < j → j < 57 → q + BitVec.ofNat 64 j ≠ q := fun j h1 h2 e =>
    absurd ((off_eq_iff q (d := j) (e := 0) (by omega_using [h2]) (by omega_using [])).mp (e.trans z.symm)) (by omega_using [h1])
  generalize hm' : ((m.writeW q (BitVec.ofNat 8 ((m q).toNat &&& 252))).writeW
        (q + BitVec.ofNat 64 55) (BitVec.ofNat 8 ((m (q + BitVec.ofNat 64 55)).toNat ||| 128))).writeW
          (q + BitVec.ofNat 64 56) (0 : BitVec 8) = m'
  have mid : Spec.Ed448.bytesAt m' (q + BitVec.ofNat 64 1) 54 = Spec.Ed448.bytesAt m (q + BitVec.ofNat 64 1) 54 := by
    unfold Spec.Ed448.bytesAt
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [← hm', Offset.add_add, writeW8_apply, ite_eq_right (ne (1 + i) 56 (by omega_using [hi]) (by omega_using []) (by omega_using [hi])),
      writeW8_apply, ite_eq_right (ne (1 + i) 55 (by omega_using [hi]) (by omega_using []) (by omega_using [hi])), writeW8_apply,
      ite_eq_right (ne0 (1 + i) (by omega_using []) (by omega_using [hi]))]
  have e0 : m' q = BitVec.ofNat 8 ((m q).toNat &&& 252) := by
    rw [← hm', writeW8_apply, ite_eq_right (ne0 56 (by omega_using []) (by omega_using [])).symm,
      writeW8_apply, ite_eq_right (ne0 55 (by omega_using []) (by omega_using [])).symm,
      writeW8_apply, ite_eq_left rfl]
  have e55 : m' (q + BitVec.ofNat 64 55) = BitVec.ofNat 8 ((m (q + BitVec.ofNat 64 55)).toNat ||| 128) := by
    rw [← hm', writeW8_apply, ite_eq_right (ne 55 56 (by omega_using []) (by omega_using []) (by omega_using [])),
      writeW8_apply, ite_eq_left rfl]
  have e56 : m' (q + BitVec.ofNat 64 56) = BitVec.ofNat 8 0 := by
    rw [← hm', writeW8_apply, ite_eq_left rfl]; rfl
  rw [decodeLE_split, decodeLE_split, mid, e0, e55, e56]
  have h0 := (m q).isLt
  have h55 := (m (q + BitVec.ofNat 64 55)).isLt
  have hl : (Spec.Ed448.bytesAt m (q + BitVec.ofNat 64 1) 54).length = 54 := by simp [Spec.Ed448.bytesAt]
  have hM' := Proof.Ed448.decodeLE_lt' (Spec.Ed448.bytesAt m (q + BitVec.ofNat 64 1) 54)
  rw [hl] at hM'
  have hM : Spec.Ed448.decodeLE (Spec.Ed448.bytesAt m (q + BitVec.ofNat 64 1) 54) < 2 ^ 432 :=
    Nat.lt_of_lt_of_le hM' (Nat.le_of_eq (by decide +kernel))
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left h0),
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow (n := 8) h55 (by decide))]
  have kk := Proof.Ed448.prune_bytes (b56 := (m (q + BitVec.ofNat 64 56)).toNat) h0 hM h55
  exact kk.symm

theorem prune_step (hc : Ctx L g m₀ t) (hL : L.Ok) :
    WP isa prune t fun u => Ctx L g m₀ u ∧
      Spec.Ed448.decodeLE (Spec.Ed448.bytesAt u.mem (hq L) 57) =
        Spec.Ed448.prune (Spec.Ed448.bytesAt t.mem (hq L) 114) := by
  unfold prune
  refine WP.seq (VG.Proof.X25519.Arm.WP.cons (s' := t.setReg .r12 (t.sp + BitVec.ofNat 32 HASH))
    (by simp [exec, HASH]) (WP.block_nil ?_))
  have hsp := hc.sp
  have ht := hL.top
  have e12 : (t.setReg .r12 (t.sp + BitVec.ofNat 32 HASH)).gpr .r12 = L.E + BitVec.ofNat 32 HASH := by
    simp [State.setReg, hsp]
  refine WP.mono (pruneOps_ok (q := hq L) (by rw [e12]; exact hash_addr hL)
    (by rw [e12, BitVec.toNat_add_of_lt (by change L.E.toNat + 24 < 2 ^ 32; omega_using [ht])]
        change L.E.toNat + 24 + 57 ≤ 2 ^ 32; omega_using [ht])
    (fun j hj => by
      have h := hc.writable_frame (Offset.contains_base (State.addr L.E) (d := HASH + j) (n := 1)
        (k := 248) (by simp only [HASH]; omega_using [hj]) (by simp only [HASH]; omega_using [hj]))
      rw [← Offset.add_add] at h
      exact h))
    fun u ⟨um, usp, urd, uwr, ug⟩ => ⟨?_, ?_⟩
  · refine hc.of_frame urd uwr usp ?_ (ws := [⟨hq L, 57⟩]) ?_ ?_
    · intro r hr _
      rw [ug r (by rintro rfl; simp [preserved] at hr)]
      exact RegUpd.gpr_setReg_of_ne _ _ (by rintro rfl; simp [preserved] at hr)
    · rw [um]
      refine (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _
        ?_).writeW (List.mem_singleton_self _) _ ?_
      · have h := Offset.contains_base (hq L) (d := 0) (n := 1) (k := 57) (by omega_using []) (by omega_using [])
        rw [show hq L + BitVec.ofNat 64 0 = hq L from BitVec.add_zero _] at h
        exact h
      · exact Offset.contains_base _ (by omega_using []) (by omega_using [])
      · exact Offset.contains_base _ (by omega_using []) (by omega_using [])
    · intro r hr
      rw [List.mem_singleton.mp hr]
      exact .inl (Offset.sub_base _ (by simp only [HASH]; omega_using []))
  · rw [um, pruned_value]
    unfold Spec.Ed448.prune
    rw [bytesAt_take57]
    rfl

/-! ## `vg_ed448_scalar_base` -/

theorem base_noFrames : (Impl.Ed448.Arm.scalarBase fv).noFrames = true := by cases fv <;> lit_decide

def BaseArgs (L : Lay) (t : State) : Prop :=
  t.gpr .r0 = L.out ∧ t.gpr .r1 = L.E + BitVec.ofNat 32 HASH ∧ t.gpr .r2 = L.scr

theorem base_pre (hL : L.Ok) (ha : BaseArgs L t) (hsy : t.syms VG.Impl.Ed448.Arm.combSym = L.T) (hw : Tbl L t.mem) :
    scalarBaseLocal.pre (t.callEntry.withRegions [⟨hq L, 57⟩, L.TB] L.outputs) := by
  obtain ⟨h0, h1, h2⟩ := ha
  have e0 : (t.callEntry.withRegions [⟨hq L, 57⟩, L.TB] L.outputs).gpr .r0 = L.out := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide : Reg.r0 ∉ linkRegs), h0]
  have e1 : (t.callEntry.withRegions [⟨hq L, 57⟩, L.TB] L.outputs).gpr .r1 = L.E + BitVec.ofNat 32 HASH := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide : Reg.r1 ∉ linkRegs), h1]
  have e2 : (t.callEntry.withRegions [⟨hq L, 57⟩, L.TB] L.outputs).gpr .r2 = L.scr := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide : Reg.r2 ∉ linkRegs), h2]
  have sy : (t.callEntry.withRegions [⟨hq L, 57⟩, L.TB] L.outputs).syms VG.Impl.Ed448.Arm.combSym = L.T := hsy
  simp only [scalarBaseLocal]
  rw [e0, e1, e2, sy, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, State.callEntry_mem,
    hash_addr hL]
  have h := hL.top
  refine ⟨rfl, rfl, hL.oc, hL.kc.sub_left (Offset.sub_base _ (by decide : 24 + 57 ≤ 280)), hL.no, ?_, hL.nc,
    hL.tfit, hw, hL.tscr⟩
  rw [BitVec.toNat_add_of_lt (by change L.E.toNat + 24 < 2 ^ 32; omega_using [h])]
  change L.E.toNat + 24 + 57 ≤ 2 ^ 32
  omega_using [h]

/-- The table in a memory the body leaves it in. -/
theorem Ctx.tbl (hc : Ctx L g m₀ t) (hL : L.Ok) (hw : Tbl L m₀) : Tbl L t.mem := fun j hj => by
  rw [← hw j hj]
  refine hc.frame.readW (r := L.TB) (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])) ?_ (by decide)
  simp only [Lay.outputs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl)
  · exact hL.tout
  · exact hL.tscr
  · exact hL.tstk.sub_right (frame_sub L)


theorem base_writes (L : Lay) : ∀ r ∈ L.outputs,
    Whole.Within r (Whole.FR L.E) ∨ ∃ R ∈ L.outputs, Whole.Within r R :=
  fun r hr => .inr ⟨r, hr, 0, (BitVec.add_zero _).symm, by simp⟩

theorem slot_addrPK (hL : L.Ok) :
    State.addr (L.E + BitVec.ofNat 32 Impl.Ed448.Arm.BASESLOT) =
      State.addr L.E + BitVec.ofNat 64 Impl.Ed448.Arm.BASESLOT :=
  addr_add (by have := hL.top; simp only [Impl.Ed448.Arm.BASESLOT]; omega_using [this])

/-- The precondition of the call, its slot holding the multiplication's address. -/
theorem baseS_pre (hL : L.Ok) (hc : Ctx L g m₀ t) (ha : BaseArgs L t)
    (hm : t.mem.readW (State.addr L.E + BitVec.ofNat 64 Impl.Ed448.Arm.BASESLOT) 32 =
      t.syms (Impl.X448.Arm.mulName fv)) (hsy : t.syms VG.Impl.Ed448.Arm.combSym = L.T) (hw : Tbl L t.mem) :
    (baseSlotLocal fv).pre (t.callEntry.withRegions ([⟨hq L, 57⟩, L.TB] ++ [baseSlotR L.E]) L.outputs) := by
  have hs : slotReg Impl.Ed448.Arm.BASESLOT t.callEntry = baseSlotR L.E := by
    simp only [slotReg, slotAddr, baseSlotR, State.callEntry_sp, hc.sp, slot_addrPK hL]
  rw [← hs]
  refine Contract.slot_pre (base_pre hL ha hsy hw) ?_ ?_
  · rw [show slotAddr Impl.Ed448.Arm.BASESLOT t.callEntry = (baseSlotR L.E).base from congrArg Region.base hs,
      State.callEntry_mem]
    exact hm
  · intro w hw
    rw [hs]
    simp only [Lay.outputs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hL.ko.sub_left (Offset.sub_base _ (by decide : Impl.Ed448.Arm.BASESLOT + 4 ≤ 280))
    · exact hL.kc.sub_left (Offset.sub_base _ (by decide : Impl.Ed448.Arm.BASESLOT + 4 ≤ 280))

theorem baseS_covers (L : Lay) :
    Covers (([⟨hq L, 57⟩, L.TB] ++ [baseSlotR L.E]) ++ L.outputs) (L.inputs ++ Whole.FR L.E :: L.outputs) := by
  refine Covers.of_sub fun r hr => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | hr
  · exact ⟨Whole.FR L.E, List.mem_append_right _ List.mem_cons_self, 24, rfl, by change 24 + 57 ≤ 248; decide⟩
  · exact ⟨L.TB, by simp [Lay.inputs], 0, by simp⟩
  · exact ⟨Whole.FR L.E, List.mem_append_right _ List.mem_cons_self, 8, rfl, by change 8 + 4 ≤ 248; decide⟩
  · exact ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), 0, by simp⟩

def baseValues : List (Reg × Value) := [(.r0, .caller 0 0), (.r1, .frame HASH), (.r2, .caller 2 0)]

theorem base_step (hl : BaseCombOk) (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀) (hw : Tbl L m₀)
    (hsy : t.syms VG.Impl.Ed448.Arm.combSym = L.T) :
    WP isa (baseCall fv) t fun u =>
      Ctx L g m₀ u ∧ Spec.Ed448.bytesAt u.mem (State.addr L.out) 57 =
        Spec.Ed448.scalarBase (Spec.Ed448.bytesAt t.mem (hq L) 57) := by
  refine WP.seq (WP.mono_syms (setup_ok hc hL ha (args := baseValues) (stk := [])
    (by decide) (by simp [baseValues, Whole.valid, HASH]) (by simp [baseValues]) (by simp [baseValues, preserved])
    (by decide) (by simp) (by simp)) fun u ⟨hu, hm, hav, _⟩ syu => ?_)
  have h0 := hav (.r0, .caller 0 0) (by simp [baseValues])
  have h1 := hav (.r1, .frame HASH) (by simp [baseValues])
  have h2 := hav (.r2, .caller 2 0) (by simp [baseValues])
  simp only [argValue, Lay.value, BitVec.add_zero] at h0 h1 h2
  have he : Spec.Ed448.bytesAt u.mem (hq L) 57 = Spec.Ed448.bytesAt t.mem (hq L) 57 := by
    unfold Spec.Ed448.bytesAt
    refine List.map_congr_left fun i hi => hm.bytes (R := ⟨hq L, 57⟩) ?_
      (by change 57 ≤ 2 ^ 64; decide) (List.mem_range.mp hi)
    rintro r hr
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint_base _ (by decide) (by decide)
  refine WP.seq (WP.mono_syms (baseSlot_ok (fv := fv) hu hL.top) fun w ⟨hw', hf, hsl, hg⟩ syw => ?_)
  have e0 : w.gpr .r0 = L.out := (hg .r0 (by decide) (by decide)).trans h0
  have e1 : w.gpr .r1 = L.E + BitVec.ofNat 32 HASH := (hg .r1 (by decide) (by decide)).trans h1
  have e2 : w.gpr .r2 = L.scr := (hg .r2 (by decide) (by decide)).trans h2
  have he' : Spec.Ed448.bytesAt w.mem (hq L) 57 = Spec.Ed448.bytesAt u.mem (hq L) 57 := by
    unfold Spec.Ed448.bytesAt
    refine List.map_congr_left fun i hi => hf.bytes (R := ⟨hq L, 57⟩) ?_
      (by change 57 ≤ 2 ^ 64; decide) (List.mem_range.mp hi)
    rintro r hr
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (by right; decide) (by decide) (by decide)
  refine Whole.call_ok hw' (scalarBaseS_ok hl) scalarBaseS_noFrames (baseS_pre hL hw' ⟨e0, e1, e2⟩ hsl
      (by rw [syw, syu]; exact hsy) (Ctx.tbl hw' hL hw))
    (baseS_covers L) (base_writes L) fun v hv _ hp => ⟨hv, ?_⟩
  have hp := Contract.slot_post hp
  change Spec.Ed448.bytesAt v.mem (State.addr (w.callEntry.gpr .r0)) 57 =
    Spec.Ed448.scalarBase (Spec.Ed448.bytesAt w.mem (State.addr (w.callEntry.gpr .r1)) 57) at hp
  rw [State.callEntry_gpr _ (by decide : Reg.r0 ∉ linkRegs),
    State.callEntry_gpr _ (by decide : Reg.r1 ∉ linkRegs), e0, e1, hash_addr hL, he', he] at hp
  exact hp

/-! ## The frame, cleared -/

theorem wipe_step (hc : Ctx L g m₀ t) (hL : L.Ok) :
    WP isa (.block wipe) t fun u => Ctx L g m₀ u ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.out) 57 = Spec.Ed448.bytesAt t.mem (State.addr L.out) 57 := by
  refine WP.mono (Whole.Ctx.zeroWords hc (by have := hL.top; omega_using [this]) (start := 6) (count := 56) (by decide))
    fun u ⟨hu, hf, _⟩ => ⟨hu, ?_⟩
  unfold Spec.Ed448.bytesAt
  refine List.map_congr_left fun i hi => hf.bytes (R := L.OUT) ?_
    (by change 57 ≤ 2 ^ 64; decide) (List.mem_range.mp hi)
  rintro r hr
  rw [List.mem_singleton.mp hr]
  exact (hL.ko.sub_left (Offset.sub_base _ (by decide : 4 * 6 + 4 * 56 ≤ 280))).symm

/-! ## The body -/

theorem body_ok (hl : BaseCombOk) (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀) (hw : Tbl L m₀)
    (hsy : t.syms VG.Impl.Ed448.Arm.combSym = L.T) :
    WP isa (body fv) t fun u => Ctx L g m₀ u ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.out) 57 =
        Spec.Ed448.publicKey (Spec.Ed448.bytesAt m₀ (State.addr L.seed) 57) := by
  refine WP.seq (WP.mono_syms (hash_ok hc hL ha) fun u ⟨hu, hh⟩ syu => ?_)
  refine WP.seq (WP.mono_syms (prune_step hu hL) fun u' ⟨hu', hs⟩ syu' => ?_)
  refine WP.seq (WP.mono (base_step hl hu' hL ha hw (by rw [syu', syu]; exact hsy)) fun u'' ⟨hu'', hp⟩ => ?_)
  refine WP.mono (wipe_step hu'' hL) fun w ⟨hw, hm⟩ => ⟨hw, ?_⟩
  rw [hm, hp, Spec.Ed448.scalarBase, hs, hh]
  rfl

theorem body_noFrames : (body fv).noFrames = true := by
  simp only [body, baseCall, Impl.Ed448.Arm.PublicKey.hash, zeroState, prune, callWith, Code.noFrames, Bool.and_self]
  rw [absorb_noFrames, pad_noFrames, squeeze_noFrames, scalarBaseS_noFrames]
  rfl

/-! ## The whole function -/

/-- `vg_ed448_public_key(out = r0, seed = r1, scratch = r2)`, with 280 bytes of stack. -/
def pkLocal : Contract isa where
  pre s :=
    let out : Region := ⟨State.addr (s.gpr .r0), 57⟩
    let seed : Region := ⟨State.addr (s.gpr .r1), 57⟩
    let scr : Region := ⟨State.addr (s.gpr .r2), 8192⟩
    let stk : Region := ⟨State.addr s.sp - 280, 280⟩
    let tb : Region := TBL (s.syms VG.Impl.Ed448.Arm.combSym)
    s.rd = [seed, tb] ∧ s.wr = [out, scr] ∧
      out.Disjoint seed ∧ out.Disjoint scr ∧ seed.Disjoint scr ∧
      stk.Disjoint out ∧ stk.Disjoint seed ∧ stk.Disjoint scr ∧
      (s.gpr .r0).toNat + 57 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 57 ≤ 2 ^ 32 ∧
      (s.gpr .r2).toNat + 8192 ≤ 2 ^ 32 ∧ 280 ≤ s.sp.toNat ∧
      (s.syms VG.Impl.Ed448.Arm.combSym).toNat + 1792 ≤ 2 ^ 32 ∧
      (∀ j < 224, s.mem.readW (State.addr (s.syms VG.Impl.Ed448.Arm.combSym) + BitVec.ofNat 64 (8 * j)) 64 = VG.Impl.Ed448.Arm.combWord j) ∧
      tb.Disjoint out ∧ tb.Disjoint scr ∧ tb.Disjoint stk
  post s t := Spec.Ed448.bytesAt t.mem (State.addr (s.gpr .r0)) 57 =
    Spec.Ed448.publicKey (Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r1)) 57)
  pub s t := s.sp = t.sp ∧ s.gpr .r0 = t.gpr .r0 ∧ s.gpr .r1 = t.gpr .r1 ∧ s.gpr .r2 = t.gpr .r2 ∧
    s.syms VG.Impl.Ed448.Arm.combSym = t.syms VG.Impl.Ed448.Arm.combSym

def lay (s : State) : Lay := ⟨s.gpr .r0, s.gpr .r1, s.gpr .r2, Whole.base s, s.syms VG.Impl.Ed448.Arm.combSym⟩

theorem lay_ok {s : State} (h : pkLocal.pre s) : (lay s).Ok := by
  obtain ⟨_, _, os, oc, sc, ko, ks, kc, no, ns, nc, hb, tf, _, tout, tscr, tstk⟩ := h
  have he := Whole.base_addr hb
  have top := Whole.base_top hb
  have hs := s.sp.isLt
  refine ⟨by change (Whole.base s).toNat + 272 ≤ 2 ^ 32; omega_using [top], os, oc, sc, ?_, ?_, ?_, no, ns, nc,
    tf, tout, tscr, ?_⟩
  · change (⟨State.addr (Whole.base s), 280⟩ : Region).Disjoint _
    rw [he]; exact ko
  · change (⟨State.addr (Whole.base s), 280⟩ : Region).Disjoint _
    rw [he]; exact ks
  · change (⟨State.addr (Whole.base s), 280⟩ : Region).Disjoint _
    rw [he]; exact kc
  · change Region.Disjoint _ (⟨State.addr (Whole.base s), 280⟩ : Region)
    rw [he]; exact tstk

theorem entry_below {s : State} (h : pkLocal.pre s) : 280 ≤ s.sp.toNat := h.2.2.2.2.2.2.2.2.2.2.2.1

/-- The table at the body's entry. -/
theorem entry_tbl {s p : State} (h : pkLocal.pre s) (hp : Whole.Saved (Whole.entered s) 3 p) :
    Tbl (lay s) p.mem := fun j hj => by
  have hf := Whole.saved_frame (entry_below h) hp
  have hw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj
  rw [← hw]
  refine hf.readW (r := TBL (s.syms VG.Impl.Ed448.Arm.combSym))
    (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])) ?_ (by decide)
  intro r hr
  rw [List.mem_singleton.mp hr]
  change Region.Disjoint _ (⟨State.addr (Whole.base s), 280⟩ : Region)
  rw [Whole.base_addr (entry_below h)]
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem entry_writes {s : State} (h : pkLocal.pre s) :
    ∀ r ∈ s.wr, (Whole.stack s).Disjoint r := by
  intro r hr
  rw [h.2.1] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (lay_ok h).ko
  · exact (lay_ok h).kc

theorem entry_ctx {s p : State} (h : pkLocal.pre s) (hp : Whole.Saved (Whole.entered s) 3 p) :
    Ctx (lay s) s.gpr p.mem (p.withRegions (Whole.bodyRd s) (Whole.bodyWr s)) := by
  have hc := Whole.saved_ctx hp
  simpa only [Whole.bodyRd, h.1, Whole.bodyWr, h.2.1, Ctx, Lay.inputs, Lay.outputs,
    Lay.SEED, Lay.OUT, Lay.SCR, Lay.ARGS, Lay.TB, lay, List.cons_append, List.nil_append] using hc

theorem entry_args {s p : State} (hs : 280 ≤ s.sp.toNat) (hp : Whole.Saved (Whole.entered s) 3 p) :
    Arguments (lay s) p.mem := by
  intro j hj
  have hw := Whole.saved_words hs (by decide : 3 ≤ 6)
    (by simp only [Nat.reduceSub, Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt s.sp.isLt) hp hj
  have he : j = 0 ∨ j = 1 ∨ j = 2 := by omega_using [hj]
  rcases he with rfl | rfl | rfl <;> exact hw

theorem publicKey_ok (hl : BaseCombOk) {s : State} (h : pkLocal.pre s) :
    WP isa (code fv) s fun u => abiPreserved s u ∧ pkLocal.post s u := by
  have hw := Whole.wrap_ok (body_noFrames (fv := fv)) (by decide : 3 ≤ 6) (entry_below h)
    (by simp only [Nat.reduceSub, Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt s.sp.isLt)
    (by intro j hj h4; omega) (entry_writes h)
    (P := fun m m' _ => Spec.Ed448.bytesAt m' (State.addr (s.gpr .r0)) 57 =
      Spec.Ed448.publicKey (Spec.Ed448.bytesAt m (State.addr (s.gpr .r1)) 57))
    (fun p hp => WP.mono (body_ok hl (entry_ctx h hp) (lay_ok h) (entry_args (entry_below h) hp)
        (entry_tbl h hp) (congrFun hp.step.syms _))
      fun u ⟨hu, ho⟩ => ⟨by
        simpa only [Whole.bodyRd, h.1, Ctx, Lay.inputs, Lay.outputs, Lay.SEED, Lay.OUT,
          Lay.SCR, Lay.ARGS, Lay.TB, lay, h.2.1, List.cons_append, List.nil_append] using hu, ho⟩)
    (hP := fun _ m₁ m₂ _ hf hp => by
      have e : Spec.Ed448.bytesAt m₂ (State.addr (s.gpr .r0)) 57 = Spec.Ed448.bytesAt m₁ (State.addr (s.gpr .r0)) 57 := by
        unfold Spec.Ed448.bytesAt
        refine List.map_congr_left fun i hi => hf.bytes (R := ⟨State.addr (s.gpr .r0), 57⟩) ?_
          (by change 57 ≤ 2 ^ 64; decide) (List.mem_range.mp hi)
        rintro r hr
        rw [List.mem_singleton.mp hr]
        exact (entry_writes h _ (by rw [h.2.1]; simp)).symm
      show Spec.Ed448.bytesAt m₂ _ _ = _
      rw [e]; exact hp)
  refine WP.mono hw fun u ⟨hu, m, hf, hp⟩ => ⟨hu, ?_⟩
  have hs : Spec.Ed448.bytesAt m (State.addr (s.gpr .r1)) 57 =
      Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r1)) 57 := by
    unfold Spec.Ed448.bytesAt
    refine List.map_congr_left fun i hi => hf.bytes (R := ⟨State.addr (s.gpr .r1), 57⟩) ?_
      (by change 57 ≤ 2 ^ 64; decide) (List.mem_range.mp hi)
    rintro r hr
    rw [List.mem_singleton.mp hr]
    exact (lay_ok h).ks.symm
  change Spec.Ed448.bytesAt u.mem (State.addr (s.gpr .r0)) 57 = _
  rw [hp, hs]

end VG.Proof.Ed448.Arm.PublicKey

