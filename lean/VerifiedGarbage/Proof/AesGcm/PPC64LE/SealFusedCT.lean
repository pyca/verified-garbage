module

public import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTBase
public import VerifiedGarbage.Proof.Gcm.PPC64LE.Vpmsum.Groups
public import VerifiedGarbage.Impl.AesGcm.PPC64LE.SealFused
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SealFused
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Blocks
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.AesGcm.PPC64LE.TextAbsorb
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTFin
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTAbsorb
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTOne
public import VerifiedGarbage.Proof.Gcm.Contract
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTBase
meta import VerifiedGarbage.Proof.Gcm.PPC64LE.Vpmsum.Groups
meta import VerifiedGarbage.Impl.AesGcm.PPC64LE.SealFused
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.SealFused
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Blocks
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.TextAbsorb
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTFin
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTAbsorb
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTOne

-- separate module: isolate the taint checks from the functional seal composition proofs.
/-! # Constant time of the fused POWER8 AES-GCM seal body -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.SealFusedCT
open VG VG.PPC64LE VG.Proof.AesGcm.PPC64LE.SealFused

def BI (c st w sp : Addr) (R : Nat) (A D N : BitVec 64) (s : State) : Prop :=
  ∃ V : Reg → BitVec 64, V .r29=c ∧ V .r30=st ∧ V .r31=w ∧ V .r28=BitVec.ofNat 64 R ∧
    V .r22=A ∧ V .r27=D ∧ V .r23=N ∧ Env V sp s ∧ DataW c st w s D N.toNat

def GI (c st w sp : Addr) (R : Nat) (A D N : BitVec 64) (s : State) : Prop :=
  BI c st w sp R A D N s ∧ s.gpr .r24=D+BitVec.ofNat 64 (16*(N.toNat/16)) ∧
    s.gpr .r25=BitVec.ofNat 64 (N.toNat%16) ∧ s.gpr .r26=0

private theorem gi_crm {c st w sp : Addr} {R : Nat} {A D N : BitVec 64} {s : State}
    (hv : R=10 ∨ R=12 ∨ R=14) (hs : GI c st w sp R A D N s) :
    CrM c st w sp R (D+BitVec.ofNat 64 (16*(N.toNat/16))) (N.toNat%16) 0 0 s := by
  obtain ⟨⟨V,hc,hst,hw,hR,ha,hd,hn,he,hdata⟩,h24,h25,_⟩ := hs
  have hds := data_suffix hdata (j := 16*(N.toNat/16)) (by omega_using [])
  rw [show N.toNat-16*(N.toNat/16)=N.toNat%16 by omega_using []] at hds
  refine ⟨V,0,16*(N.toNat/16),s.mem,hc,hst,hw,by omega_using [],he,by omega_using [],?_,?_,hR,hv,?_,?_,?_,?_,.inr (by omega_using []),Frame.refl _ _⟩
  · simpa only [BitVec.add_zero] using h24
  · simpa only [Nat.sub_zero] using h25
  · rw [hc,hst,hw]; exact hds
  · intro hh; simpa only [Nat.add_zero] using hh
  · intro _; simp only [Spec.Aes.bytesAt,List.range_zero,List.map_nil,Proof.Gcm.xorKs_nil]
  · rfl

private theorem gi_abs {c st w sp : Addr} {R : Nat} {A D N : BitVec 64} {s : State}
    (hs : GI c st w sp R A D N s) :
    AbsI c st w sp 16 (D+BitVec.ofNat 64 (16*(N.toNat/16))) (N.toNat%16) 0 s := by
  obtain ⟨⟨V,hc,hst,hw,hR,ha,hd,hn,he,hdata⟩,h24,h25,h26⟩ := hs
  have hds := data_suffix hdata (j := 16*(N.toNat/16)) (by omega_using [])
  rw [show N.toNat-16*(N.toNat/16)=N.toNat%16 by omega_using []] at hds
  refine ⟨V,Spec.Gcm.blockAt s.mem (V .r29+BitVec.ofNat 64 240),[],hc,hst,hw,rfl,
    he,h24,h25,h26,?_,rfl⟩
  rw [hst,hw]; exact hds.ok

end VG.Proof.AesGcm.PPC64LE.SealFusedCT
