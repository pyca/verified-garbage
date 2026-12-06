module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointCachedDigit
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointInitLayout
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointPrepFields
public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64
public import VerifiedGarbage.Impl.P521.X86_64.Joint
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
import VerifiedGarbage.Proof.Framework.Apart

/-! Concrete separation checks for P-521's joint verifier's scratch allocation. -/

@[expose] public section

namespace VG.Proof.P521.X86_64
open VG VG.X86_64 VG.Impl.P521.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont VG.Proof.Weierstrass.X86_64

private theorem joint_lay : Lay publicJoint.K.M 16384 (·∈jointSlots publicJoint) := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  have h : ∀ x∈jointSlots publicJoint,∀ y∈jointSlots publicJoint,x≠y →
      x+8*publicJoint.K.M.n≤y ∨ y+8*publicJoint.K.M.n≤x := apart_of (by decide +kernel)
  exact fun x y hx hy => h x hx y hy

theorem joint_layout : JointLayout publicJoint 16384 :=
  ⟨joint_lay,Or.inr (Or.inr rfl),by decide +kernel,by decide +kernel,Or.inr rfl⟩

theorem joint_lookup_layout : JointLookupLayout publicJoint 16384 :=
  ⟨joint_layout,rfl,rfl,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩

theorem joint_add_layout : JointAddLayout publicJoint 16384 := by
  refine ⟨joint_lookup_layout,?_,by decide,by decide,by decide,by decide,⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩
  constructor <;> decide +kernel

theorem joint_adx_layout : JointLayout publicJointAdx 16384 :=
  ⟨⟨joint_lay.le,joint_lay.apart,joint_lay.mo,joint_lay.tmp⟩,Or.inr (Or.inr rfl),
    joint_layout.stableBounds,joint_layout.stableSep,joint_layout.gw⟩

theorem joint_adx_lookup_layout : JointLookupLayout publicJointAdx 16384 :=
  ⟨joint_adx_layout,rfl,rfl,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩

theorem joint_adx_add_layout : JointAddLayout publicJointAdx 16384 :=
  ⟨joint_adx_lookup_layout,joint_add_layout.addApart,joint_add_layout.cache2Apart,
    joint_add_layout.cache3Apart,joint_add_layout.accumNodup,joint_add_layout.copyApart,
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩

private theorem naf_lay : Lay publicJoint.K.M 16384 (·∈nafSlots publicJoint.K) := by
  have hs : ∀ x∈nafSlots publicJoint.K,x∈jointSlots publicJoint := fun _ hx =>
    List.mem_append_left _ (List.mem_append_left _ hx)
  exact ⟨fun x hx => joint_layout.lay.le x (hs x hx),
    fun x y hx hy => joint_layout.lay.apart x y (hs x hx) (hs y hy),
    fun x hx => joint_layout.lay.mo x (hs x hx),fun x hx => joint_layout.lay.tmp x (hs x hx)⟩

theorem joint_naf_layout : NafLay publicJoint.K 16384 :=
  ⟨Or.inr (Or.inr rfl),naf_lay,by decide +kernel,by decide +kernel,by decide +kernel,by decide,
    by decide +kernel,by decide,rfl,rfl,rfl,rfl⟩

theorem joint_init_layout : JointInitLayout publicJoint 16384 :=
  ⟨joint_layout,joint_naf_layout,by decide,by decide,by decide,by decide,by decide,by decide +kernel,
    by decide,by decide,fun _ _ h => by cases h⟩

theorem joint_adx_naf_layout : NafLay publicJointAdx.K 16384 :=
  ⟨Or.inr (Or.inr rfl),⟨naf_lay.le,naf_lay.apart,naf_lay.mo,naf_lay.tmp⟩,
    joint_naf_layout.ro,joint_naf_layout.nodup,joint_naf_layout.tbl,joint_naf_layout.bits,
    joint_naf_layout.bits_w,joint_naf_layout.bits_tmp,rfl,rfl,rfl,rfl⟩

theorem joint_adx_init_layout : JointInitLayout publicJointAdx 16384 :=
  ⟨joint_adx_layout,joint_adx_naf_layout,by decide,by decide,by decide,by decide,by decide,
    joint_init_layout.bitsSep,joint_init_layout.cacheSmall,joint_init_layout.cacheFar,
    fun _ _ h => by cases h⟩

theorem joint_prep_layout : JointPrepLayout publicJoint 16384
    (p521v.sl Impl.Ecdsa.Verify.X86_64.U)
    (p521v.sl Impl.Ecdsa.Verify.X86_64.V) := by
  constructor <;> decide

theorem joint_adx_prep_layout : JointPrepLayout publicJointAdx 16384
    (p521vx.sl Impl.Ecdsa.Verify.X86_64.U)
    (p521vx.sl Impl.Ecdsa.Verify.X86_64.V) := by
  constructor <;> decide

end VG.Proof.P521.X86_64
