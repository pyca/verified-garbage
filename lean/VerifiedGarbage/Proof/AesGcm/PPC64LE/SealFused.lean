module

public import VerifiedGarbage.Impl.AesGcm.PPC64LE.SealFused
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.Buffers
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Env
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Crypt
public import VerifiedGarbage.Spec.Gcm.Contract
public import VerifiedGarbage.Proof.Gcm.PPC64LE.Ghash
public import VerifiedGarbage.Proof.Gcm.PPC64LE.Vpmsum.Groups
public import VerifiedGarbage.Proof.Gcm.Stream
public import VerifiedGarbage.Proof.Gcm.Compose
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Absorb
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Tag
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.OneShot
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Fn
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Proof.Gcm.Contract
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Blocks
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Ghash1
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CryptOk
import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamCrypt
import VerifiedGarbage.Proof.AesGcm.PPC64LE.FinTag
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.SigEval

-- separate module: the one-shot caller composes the block proof with tail and tag proofs.
/-! # The fused AES-GCM whole-block call from one-shot seal -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.SealFused
open VG VG.PPC64LE

/-- Facts that do not depend on the state, for the context at `c`, `W` at
`w` and the data (`n` bytes at `D`); the state is at `W + 16`. -/
structure KernS (c w D : Addr) (n : Nat) : Prop where
  fit : w.toNat + 1152 ≤ 2 ^ 64
  ctx : (⟨c, 256⟩ : Region).Disjoint ⟨w + 448, 704⟩
  data : (⟨D, n⟩ : Region).Disjoint ⟨w + 448, 704⟩

theorem fit_offset (p : Addr) {bound off n : Nat} (hf : p.toNat+bound≤2^64)
    (hb : bound<2^64) (ho : off+n≤bound) : (p+BitVec.ofNat 64 off).toNat+n≤2^64 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := off) (b := 2^64) (by omega_using [hb, ho])]
  have := Nat.mod_le (p.toNat+off) (2^64)
  omega_using [hf, ho]


theorem tailSetup_ok {V : Reg → BitVec 64} {sp : Addr} {s : State} (he : Env V sp s) :
    WP isa (.block Impl.AesGcm.PPC64LE.SealFused.tailSetup) s fun t =>
      t.gpr .r24=V .r27+BitVec.ofNat 64 (16*((V .r23).toNat/16)) ∧
      t.gpr .r25=BitVec.ofNat 64 ((V .r23).toNat%16) ∧
      t.gpr .r26=0 ∧
      (∀ r, r≠.r0 → r≠.r12 → r≠.r24 → r≠.r25 → r≠.r26 → t.gpr r=s.gpr r) ∧
      Keeps s t := by
  have h23 := he.fr .r23 (by decide)
  have h27 := he.fr .r27 (by decide)
  have hand := and15 (V .r23)
  have hsub : V .r23-BitVec.ofNat 64 ((V .r23).toNat%16)=
      BitVec.ofNat 64 (16*((V .r23).toNat/16)) := by
    calc
      _ = BitVec.ofNat 64 (V .r23).toNat-BitVec.ofNat 64 ((V .r23).toNat%16) := by
        rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
      _ = _ := by rw [ofNat_sub64 (Nat.mod_le _ _) (V .r23).isLt]; congr 1; omega_using []
  simp only [Impl.AesGcm.PPC64LE.SealFused.tailSetup]
  crun [h23,h27,hand,hsub]
  exact ⟨fun r a b c d e => by simp [a,b,c,d,e],⟨rfl,rfl,rfl,rfl,rfl⟩⟩

/-- A suffix may be empty when the text ends on a block boundary. -/
theorem data_suffix {c st w : Addr} {s : State} {D : Addr} {n j : Nat}
    (h : DataW c st w s D n) (hj : j≤n) : DataW c st w s (D+BitVec.ofNat 64 j) (n-j) :=
  h.drop hj

theorem data_tag_disjoint {V : Reg → BitVec 64} {s : State} {D : Addr} {n : Nat}
    (hd : DataOk (V .r30) (V .r31) s D n) :
    ∀ r ∈ tagFrame (V .r30) (V .r31) 0, (⟨D,n⟩ : Region).Disjoint r := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hd.st.sub_right (Region.sub_prefix (by decide))
  · exact hd.w.sub_right (Lay.wSub (by decide))
  · simpa only [BitVec.add_zero] using hd.w.sub_right (Region.sub_prefix (by decide : 16≤288))

end VG.Proof.AesGcm.PPC64LE.SealFused
