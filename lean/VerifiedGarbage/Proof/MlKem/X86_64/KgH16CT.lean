module

public import VerifiedGarbage.Proof.MlKem.X86_64.EncTop
import VerifiedGarbage.Proof.MlKem.X86_64.KgTop16
public import VerifiedGarbage.Proof.MlKem.X86_64.EkFused16
import VerifiedGarbage.Proof.Framework.X86_64.InlineCalls
import VerifiedGarbage.Proof.Framework.X86_64.CallFrame
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
public import VerifiedGarbage.Proof.MlKem.X86_64.Sample4Impl
public import VerifiedGarbage.Proof.MlKem.X86_64.Kg16
import VerifiedGarbage.Proof.MlKem.X86_64.FragC
public import VerifiedGarbage.Proof.MlKem.X86_64.KgRow
import VerifiedGarbage.Proof.MlKem.X86_64.FragKpke
public import VerifiedGarbage.Proof.MlKem.X86_64.EncBase
import VerifiedGarbage.Proof.MlKem.PolyW
public import VerifiedGarbage.Impl.MlKem.X86_64.Kem
public import VerifiedGarbage.Proof.MlKem.X86_64.FragOf
public import VerifiedGarbage.Impl.MlKem.X86_64.Kem16
public import VerifiedGarbage.Impl.MlKem.X86_64.KeyGenH16
public import VerifiedGarbage.Impl.MlKem.X86_64.KpkeKgRows
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeKg
import VerifiedGarbage.Proof.MlKem.X86_64.KgMul16
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Sound
import VerifiedGarbage.Impl.MlKem.X86_64.Ntt
import VerifiedGarbage.Impl.MlKem.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.MlKem.X86_64.Ntt
meta import VerifiedGarbage.Impl.MlKem.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Impl.MlKem.X86_64.NttAvx2
import VerifiedGarbage.Impl.MlKem.X86_64.Mul
import VerifiedGarbage.Impl.MlKem.X86_64.Arith
import VerifiedGarbage.Proof.Framework.PowLit
meta import VerifiedGarbage.Impl.MlKem.X86_64.NttAvx2
meta import VerifiedGarbage.Impl.MlKem.X86_64.Mul
meta import VerifiedGarbage.Impl.MlKem.X86_64.Arith
meta import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Sound
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeAcc
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Top
import VerifiedGarbage.Proof.MlKem.Kpke16Contract
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.ZmLit
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.ZmLit
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeBodiesY
public import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.MlKem.X86_64.DcDec

/-! ### `MlKem.X86_64.KgH16Base`, which this module and modules that import it used -/

section

/-! ### `MlKem.X86_64.FragKgRows`, which only this module used -/

section

/-!
# ML-KEM on x86-64: the calls of K-PKE key generation a row at a time

As the call of `vg_mlkem*_kpke_keygen` (`FragKpke.lean`): what a call of
`vg_mlkem*_kpke_keygen_ntt` or `vg_mlkem*_kpke_keygen_row`
(`KpkeKgRows.lean`) needs of the state (`KgNttH`, `KgRowH`) and of a layout
(`knChk`, `krChk`), what it computes, as of the caller's memory
(`kgNttAt_okL`, `kgRowAt_okL`), and that two runs leak the same
(`kgNttAt_trL`, `kgRowAt_trL`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- The two functions of K-PKE key generation a row at a time of the
parameter set `L`: each one's contract, met by its code. -/
structure KgRowsOk (V : KgRep) (L : Kem) (M : KMul) : Prop where
  ntt : CalleeOk (kgNttK V L.k) (M.kgNtt L)
  row : CalleeOk (kgRowK V L.k) (M.kgRow L)

/-! ## `vg_mlkem*_kpke_keygen_ntt` -/

/-- What a call of `vg_mlkem*_kpke_keygen_ntt` of rank `k` needs. -/
structure KgNttH (k : Nat) (dk s e se z : Ptr) (st : State) : Prop where
  off : dk.2 < 2 ^ 31 ∧ s.2 < 2 ^ 31 ∧ e.2 < 2 ^ 31 ∧ se.2 < 2 ^ 31 ∧ z.2 < 2 ^ 31
  red : VecReducedW 16 st.mem (pa st se) (2 * k)
  dS : Region.Disjoint ⟨pa st dk, 384 * k⟩ (vR (pa st s) k)
  dE : Region.Disjoint ⟨pa st dk, 384 * k⟩ (vR (pa st e) k)
  dR : Region.Disjoint ⟨pa st dk, 384 * k⟩ ⟨pa st se, 1024 * k⟩
  dC : Region.Disjoint ⟨pa st dk, 384 * k⟩ (cR (pa st z))
  sE : Region.Disjoint (vR (pa st s) k) (vR (pa st e) k)
  sR : Region.Disjoint (vR (pa st s) k) ⟨pa st se, 1024 * k⟩
  sC : Region.Disjoint (vR (pa st s) k) (cR (pa st z))
  eR : Region.Disjoint (vR (pa st e) k) ⟨pa st se, 1024 * k⟩
  eC : Region.Disjoint (vR (pa st e) k) (cR (pa st z))
  rC : Region.Disjoint ⟨pa st se, 1024 * k⟩ (cR (pa st z))
  kD : (below (st.gpr .rsp) 32).Disjoint ⟨pa st dk, 384 * k⟩
  kS : (below (st.gpr .rsp) 32).Disjoint (vR (pa st s) k)
  kE : (below (st.gpr .rsp) 32).Disjoint (vR (pa st e) k)
  kR : (below (st.gpr .rsp) 32).Disjoint ⟨pa st se, 1024 * k⟩
  kZ : (below (st.gpr .rsp) 32).Disjoint (cR (pa st z))
  nD : (pa st dk).toNat + 384 * k ≤ 2 ^ 64
  nS : (pa st s).toNat + 1024 * k ≤ 2 ^ 64
  nE : (pa st e).toNat + 1024 * k ≤ 2 ^ 64
  nR : (pa st se).toNat + 1024 * k ≤ 2 ^ 64
  nZ : (pa st z).toNat + 4096 ≤ 2 ^ 64
  c : Covers ([⟨pa st se, 1024 * k⟩] ++ [⟨pa st dk, 384 * k⟩, vR (pa st s) k, vR (pa st e) k, cR (pa st z)])
    (st.rd ++ st.wr)
  wc : Covers [⟨pa st dk, 384 * k⟩, vR (pa st s) k, vR (pa st e) k, cR (pa st z)] st.wr

theorem knPre {V : KgRep} {k : Nat} {dk s e se z : Ptr} {st s1 : State} (H : KgNttH k dk s e se z st)
    (hv : s1.gpr .rdi = pa st dk ∧ s1.gpr .rsi = pa st s ∧ s1.gpr .rdx = pa st e ∧ s1.gpr .rcx = pa st se ∧
      s1.gpr .r8 = pa st z)
    (hm : s1.mem = st.mem) (k1 : Keep argRegs st s1) :
    (kgNttK V k).pre (s1.callEntry.withRegions [⟨pa st se, 1024 * k⟩]
      [⟨pa st dk, 384 * k⟩, vR (pa st s) k, vR (pa st e) k, cR (pa st z)]) := by
  have hsp : s1.gpr .rsp = st.gpr .rsp := k1.gpr (by decide)
  simp only [kgNttK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
    ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp), ce_gpr' s1 (by decide : Reg.rcx ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.r8 ≠ .rsp), hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
  refine ⟨trivial, trivial, H.dS, H.dE, H.dR, H.dC, H.sE, H.sR, H.sC, H.eR, H.eC, H.rC,
    ret_disj s1 (by rw [hsp]; exact H.kD), ret_disj s1 (by rw [hsp]; exact H.kS),
    ret_disj s1 (by rw [hsp]; exact H.kE), ret_disj s1 (by rw [hsp]; exact H.kR),
    ret_disj s1 (by rw [hsp]; exact H.kZ), H.nD, H.nS, H.nE, H.nR, H.nZ, ?_⟩
  rw [vecReducedW16_congr (fun i hi => (ce_mem s1 (n := 1024 * k) (by have := H.nR; omega_using [this])
    (by rw [hsp]; exact H.kR) i (by omega_using [hi])).trans (by rw [hm]))]
  exact H.red

section
variable {V : KgRep} {L : Kem} {M : KMul} (hK : KgRowsOk V L M)
include hK

theorem kgNttAt_ok {dk s e se z : Ptr} (hs : NA s) (he : NA e) (hse : NA se) (hz : NA z) {st : State}
    (H : KgNttH L.k dk s e se z st) :
    WP isa (L.kgNttAt M dk s e se z) st fun s' =>
      Post st s' [⟨pa st dk, 384 * L.k⟩, vR (pa st s) L.k, vR (pa st e) L.k, cR (pa st z)] ∧
      (∀ j < L.k, V.S s'.mem (pa st s + BitVec.ofNat 64 (1024 * j)) (ntt (polyAtW 16 st.mem (pa st se + BitVec.ofNat 64 (512 * j))))) ∧
      (∀ j < L.k, V.E s'.mem (pa st e + BitVec.ofNat 64 (1024 * j)) (ntt (polyAtW 16 st.mem (pa st se + BitVec.ofNat 64 (512 * (L.k + j)))))) ∧
      bytesAt s'.mem (pa st dk) (384 * L.k) = encodeVec ((vecAtW 16 st.mem (pa st se) L.k).map ntt) := by
  refine WP.mono (glueCall_ok hK.ntt.ok hK.ntt.nosp (by rw [hK.ntt.depth]; decide)
    (kmGlue_ok dk s e se z H.off hs he hse hz st) (fun s1 hv hm k => knPre H hv hm k) H.c H.wc)
    fun s' ⟨hpost, s1, hV, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, ?_⟩
  have hsp : s1.gpr .rsp = st.gpr .rsp := k.gpr (by decide)
  have hR := H.nR
  have eS : vecAtW 16 s1.callEntry.mem (pa st se) L.k = vecAtW 16 st.mem (pa st se) L.k :=
    vecAtW16_congr fun i hi =>
      (ce_mem s1 (n := 1024 * L.k) (by omega_using [hR]) (by rw [hsp]; exact H.kR) i (by omega_using [hi])).trans (by rw [hm])
  have eP : ∀ N < 2 * L.k, polyAtW 16 s1.callEntry.mem (pa st se + BitVec.ofNat 64 (512 * N)) = polyAtW 16 st.mem (pa st se + BitVec.ofNat 64 (512 * N)) :=
    fun N hN => polyAtW16_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (ce_mem s1 (n := 1024 * L.k) (by omega_using [hR]) (by rw [hsp]; exact H.kR) _ (by omega_using [hi, hN])).trans (by rw [hm])
  simp only [kgNttK, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rcx ≠ .rsp), hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hm₂, eS] at hq
  exact ⟨fun j hj => by rw [← eP j (by omega_using [hj])]; exact hq.1 j hj, fun j hj => by rw [← eP (L.k + j) (by omega_using [hj])]; exact hq.2.1 j hj, hq.2.2⟩

theorem kgNttAt_tr {dk s e se z : Ptr} (hs : NA s) (he : NA e) (hse : NA se) (hz : NA z) :
    RelCT isa (fun x y' => KgNttH L.k dk s e se z x ∧ KgNttH L.k dk s e se z y' ∧ x.gpr dk.1 = y'.gpr dk.1 ∧
      x.gpr s.1 = y'.gpr s.1 ∧ x.gpr e.1 = y'.gpr e.1 ∧ x.gpr se.1 = y'.gpr se.1 ∧ x.gpr z.1 = y'.gpr z.1 ∧
      x.gpr .rsp = y'.gpr .rsp)
      (L.kgNttAt M dk s e se z) fun _ _ => True :=
  glueCall_tr hK.ntt.ok hK.ntt.ct (V := fun x x1 => ((x1.gpr .rdi = pa x dk ∧
      x1.gpr .rsi = pa x s ∧ x1.gpr .rdx = pa x e ∧ x1.gpr .rcx = pa x se ∧ x1.gpr .r8 = pa x z) ∧
      x1.mem = x.mem) ∧ Keep argRegs x x1)
    (block_nomem_tr (nomem_append (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _))
      (lea_nomem _ _)) (lea_nomem _ _)) (lea_nomem _ _)))
    (fun x y' ⟨hx, hy', _⟩ => ⟨kmGlue_ok dk s e se z hx.off hs he hse hz x,
      kmGlue_ok dk s e se z hy'.off hs he hse hz y'⟩)
    fun x y' x1 y1 ⟨hx, hy', e1, e2, e3, e4, e5, e6⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩ => by
      refine ⟨_, _, _, _, knPre hx hv1 hm1 k1, knPre hy' hv2 hm2 k2, ?_, by rw [k1.2.1, k1.2.2]; exact hx.c,
        by rw [k1.2.2]; exact hx.wc, by rw [k2.2.1, k2.2.2]; exact hy'.c, by rw [k2.2.2]; exact hy'.wc,
        by rw [k1.gpr (by decide), k2.gpr (by decide), e6]⟩
      simp only [kgNttK, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp),
        ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rdx ≠ .rsp),
        ce_gpr' _ (by decide : Reg.rcx ≠ .rsp), ce_gpr' _ (by decide : Reg.r8 ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2.1,
        hv1.2.2.2.1, hv1.2.2.2.2, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2, pa, e1, e2, e3, e4, e5,
        k1.gpr (r := .rsp) (by decide), k2.gpr (r := .rsp) (by decide), e6, and_self]

end

/-! ## `vg_mlkem*_kpke_keygen_row` -/

/-- What a call of `vg_mlkem*_kpke_keygen_row` of rank `k` needs. -/
structure KgRowH (V : KgRep) (k : Nat) (ek a s e z : Ptr) (st : State) : Prop where
  off : ek.2 < 2 ^ 31 ∧ a.2 < 2 ^ 31 ∧ s.2 < 2 ^ 31 ∧ e.2 < 2 ^ 31 ∧ z.2 < 2 ^ 31
  redA : VecReducedW 16 st.mem (pa st a) k
  repS : ∃ f : Nat → Poly, ∀ j < k, V.S st.mem (pa st s + BitVec.ofNat 64 (1024 * j)) (f j)
  repE : ∃ g, V.E st.mem (pa st e) g
  kA : Region.Disjoint ⟨pa st ek, 384⟩ ⟨pa st a, 512 * k⟩
  kS : Region.Disjoint ⟨pa st ek, 384⟩ (vR (pa st s) k)
  kE : Region.Disjoint ⟨pa st ek, 384⟩ (pR (pa st e))
  kC : Region.Disjoint ⟨pa st ek, 384⟩ (cR (pa st z))
  aE : Region.Disjoint ⟨pa st a, 512 * k⟩ (pR (pa st e))
  aC : Region.Disjoint ⟨pa st a, 512 * k⟩ (cR (pa st z))
  sE : Region.Disjoint (vR (pa st s) k) (pR (pa st e))
  sC : Region.Disjoint (vR (pa st s) k) (cR (pa st z))
  eC : Region.Disjoint (pR (pa st e)) (cR (pa st z))
  xK : (below (st.gpr .rsp) 32).Disjoint ⟨pa st ek, 384⟩
  xA : (below (st.gpr .rsp) 32).Disjoint ⟨pa st a, 512 * k⟩
  xS : (below (st.gpr .rsp) 32).Disjoint (vR (pa st s) k)
  xE : (below (st.gpr .rsp) 32).Disjoint (pR (pa st e))
  xZ : (below (st.gpr .rsp) 32).Disjoint (cR (pa st z))
  nK : (pa st ek).toNat + 384 ≤ 2 ^ 64
  nA : (pa st a).toNat + 512 * k ≤ 2 ^ 64
  nS : (pa st s).toNat + 1024 * k ≤ 2 ^ 64
  nE : (pa st e).toNat + 1024 ≤ 2 ^ 64
  nZ : (pa st z).toNat + 4096 ≤ 2 ^ 64
  c : Covers ([⟨pa st a, 512 * k⟩, vR (pa st s) k] ++ [⟨pa st ek, 384⟩, pR (pa st e), cR (pa st z)])
    (st.rd ++ st.wr)
  wc : Covers [⟨pa st ek, 384⟩, pR (pa st e), cR (pa st z)] st.wr

theorem krPre {V : KgRep} {k : Nat} {ek a s e z : Ptr} {st s1 : State} (H : KgRowH V k ek a s e z st)
    (hv : s1.gpr .rdi = pa st ek ∧ s1.gpr .rsi = pa st a ∧ s1.gpr .rdx = pa st s ∧ s1.gpr .rcx = pa st e ∧
      s1.gpr .r8 = pa st z)
    (hm : s1.mem = st.mem) (k1 : Keep argRegs st s1) :
    (kgRowK V k).pre (s1.callEntry.withRegions [⟨pa st a, 512 * k⟩, vR (pa st s) k]
      [⟨pa st ek, 384⟩, pR (pa st e), cR (pa st z)]) := by
  have hsp : s1.gpr .rsp = st.gpr .rsp := k1.gpr (by decide)
  simp only [kgRowK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
    ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp), ce_gpr' s1 (by decide : Reg.rcx ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.r8 ≠ .rsp), hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
  refine ⟨trivial, trivial, H.kA, H.kS, H.kE, H.kC, H.aE, H.aC, H.sE, H.sC, H.eC,
    ret_disj s1 (by rw [hsp]; exact H.xK), ret_disj s1 (by rw [hsp]; exact H.xA),
    ret_disj s1 (by rw [hsp]; exact H.xS), ret_disj s1 (by rw [hsp]; exact H.xE),
    ret_disj s1 (by rw [hsp]; exact H.xZ), H.nK, H.nA, H.nS, H.nE, H.nZ, ?_, ?_, ?_⟩
  · rw [vecReducedW16_congr (fun i hi => (ce_mem s1 (n := 512 * k) (by have := H.nA; omega_using [this])
      (by rw [hsp]; exact H.xA) i hi).trans (by rw [hm]))]
    exact H.redA
  · obtain ⟨f, hf⟩ := H.repS
    exact ⟨f, fun j hj => V.congS (fun i hi => (ce_mem s1 (n := 1024) (by decide) (by rw [hsp]; exact H.xS.sub_right (DecMul.sub_v _ hj)) i hi).trans
      (by rw [hm])) (hf j hj)⟩
  · obtain ⟨g, hg⟩ := H.repE
    exact ⟨g, V.congE (fun i hi => (ce_mem s1 (n := 1024) (by decide) (by rw [hsp]; exact H.xE) i hi).trans (by rw [hm])) hg⟩

section
variable {V : KgRep} {L : Kem} {M : KMul} (hK : KgRowsOk V L M)
include hK

theorem kgRowAt_ok {ek a s e z : Ptr} (ha : NA a) (hs : NA s) (he : NA e) (hz : NA z) {st : State}
    (H : KgRowH V L.k ek a s e z st) :
    WP isa (L.kgRowAt M ek a s e z) st fun s' =>
      Post st s' [⟨pa st ek, 384⟩, pR (pa st e), cR (pa st z)] ∧
      ∀ (f : Nat → Poly) (g : Poly), (∀ j < L.k, V.S st.mem (pa st s + BitVec.ofNat 64 (1024 * j)) (f j)) → V.E st.mem (pa st e) g →
        bytesAt s'.mem (pa st ek) 384 = encode12 (add (dot (vecAtW 16 st.mem (pa st a) L.k) ((List.range L.k).map f)) g) := by
  refine WP.mono (glueCall_ok hK.row.ok hK.row.nosp (by rw [hK.row.depth]; decide)
    (kmGlue_ok ek a s e z H.off ha hs he hz st) (fun s1 hv hm k => krPre H hv hm k) H.c H.wc)
    fun s' ⟨hpost, s1, hV, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, ?_⟩
  have hsp : s1.gpr .rsp = st.gpr .rsp := k.gpr (by decide)
  have hA := H.nA
  have eA : vecAtW 16 s1.callEntry.mem (pa st a) L.k = vecAtW 16 st.mem (pa st a) L.k :=
    vecAtW16_congr fun i hi =>
      (ce_mem s1 (n := 512 * L.k) (by omega_using [hA]) (by rw [hsp]; exact H.xA) i hi).trans (by rw [hm])
  simp only [kgRowK, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rcx ≠ .rsp), hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hm₂, eA] at hq
  exact fun f g hf hg => hq f g
    (fun j hj => V.congS (fun i hi => (ce_mem s1 (n := 1024) (by decide) (by rw [hsp]; exact H.xS.sub_right (DecMul.sub_v _ hj)) i hi).trans
      (by rw [hm])) (hf j hj))
    (V.congE (fun i hi => (ce_mem s1 (n := 1024) (by decide) (by rw [hsp]; exact H.xE) i hi).trans (by rw [hm])) hg)

theorem kgRowAt_tr {ek a s e z : Ptr} (ha : NA a) (hs : NA s) (he : NA e) (hz : NA z) :
    RelCT isa (fun x y' => KgRowH V L.k ek a s e z x ∧ KgRowH V L.k ek a s e z y' ∧ x.gpr ek.1 = y'.gpr ek.1 ∧
      x.gpr a.1 = y'.gpr a.1 ∧ x.gpr s.1 = y'.gpr s.1 ∧ x.gpr e.1 = y'.gpr e.1 ∧ x.gpr z.1 = y'.gpr z.1 ∧
      x.gpr .rsp = y'.gpr .rsp)
      (L.kgRowAt M ek a s e z) fun _ _ => True :=
  glueCall_tr hK.row.ok hK.row.ct (V := fun x x1 => ((x1.gpr .rdi = pa x ek ∧
      x1.gpr .rsi = pa x a ∧ x1.gpr .rdx = pa x s ∧ x1.gpr .rcx = pa x e ∧ x1.gpr .r8 = pa x z) ∧
      x1.mem = x.mem) ∧ Keep argRegs x x1)
    (block_nomem_tr (nomem_append (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _))
      (lea_nomem _ _)) (lea_nomem _ _)) (lea_nomem _ _)))
    (fun x y' ⟨hx, hy', _⟩ => ⟨kmGlue_ok ek a s e z hx.off ha hs he hz x,
      kmGlue_ok ek a s e z hy'.off ha hs he hz y'⟩)
    fun x y' x1 y1 ⟨hx, hy', e1, e2, e3, e4, e5, e6⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩ => by
      refine ⟨_, _, _, _, krPre hx hv1 hm1 k1, krPre hy' hv2 hm2 k2, ?_, by rw [k1.2.1, k1.2.2]; exact hx.c,
        by rw [k1.2.2]; exact hx.wc, by rw [k2.2.1, k2.2.2]; exact hy'.c, by rw [k2.2.2]; exact hy'.wc,
        by rw [k1.gpr (by decide), k2.gpr (by decide), e6]⟩
      simp only [kgRowK, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp),
        ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rdx ≠ .rsp),
        ce_gpr' _ (by decide : Reg.rcx ≠ .rsp), ce_gpr' _ (by decide : Reg.r8 ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2.1,
        hv1.2.2.2.1, hv1.2.2.2.2, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2, pa, e1, e2, e3, e4, e5,
        k1.gpr (r := .rsp) (by decide), k2.gpr (r := .rsp) (by decide), e6, and_self]

end

/-! ## In a layout -/

/-- The layout of a call of `vg_mlkem*_kpke_keygen_ntt`. -/
def knChk (bs wbs : List (Reg × Nat)) (k : Nat) (dk s e se z : Ptr) : Bool :=
  wrOk bs wbs dk (384 * k) && wrOk bs wbs s (1024 * k) && wrOk bs wbs e (1024 * k) && rdOk bs se (1024 * k) &&
    wrOk bs wbs z 4096 &&
    sepB bs dk (384 * k) s (1024 * k) && sepB bs dk (384 * k) e (1024 * k) && sepB bs dk (384 * k) se (1024 * k) &&
    sepB bs dk (384 * k) z 4096 && sepB bs s (1024 * k) e (1024 * k) && sepB bs s (1024 * k) se (1024 * k) &&
    sepB bs s (1024 * k) z 4096 && sepB bs e (1024 * k) se (1024 * k) && sepB bs e (1024 * k) z 4096 &&
    sepB bs se (1024 * k) z 4096

/-- The layout of a call of `vg_mlkem*_kpke_keygen_row`. -/
def krChk (bs wbs : List (Reg × Nat)) (k : Nat) (ek a s e z : Ptr) : Bool :=
  wrOk bs wbs ek 384 && rdOk bs a (512 * k) && rdOk bs s (1024 * k) && wrOk bs wbs e 1024 &&
    wrOk bs wbs z 4096 &&
    sepB bs ek 384 a (512 * k) && sepB bs ek 384 s (1024 * k) && sepB bs ek 384 e 1024 && sepB bs ek 384 z 4096 &&
    sepB bs a (512 * k) e 1024 && sepB bs a (512 * k) z 4096 && sepB bs s (1024 * k) e 1024 &&
    sepB bs s (1024 * k) z 4096 && sepB bs e 1024 z 4096

section
variable {rbs wbs : List (Reg × Nat)} {st : State} (La : Lay rbs wbs st)
include La

theorem KgNttH.of {k : Nat} {dk s e se z : Ptr} (hc : knChk (rbs ++ wbs) wbs k dk s e se z = true)
    (red : VecReducedW 16 st.mem (pa st se) (2 * k)) : KgNttH k dk s e se z st := by
  simp only [knChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hod, hrd⟩, hwd⟩, ⟨⟨hos, hrs⟩, hws⟩⟩, ⟨⟨hoe, hre⟩, hwe⟩⟩, ⟨hor, hrr⟩⟩, ⟨⟨hoz, hrz⟩, hwz⟩⟩,
    s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩ := hc
  exact ⟨⟨hod, hos, hoe, hor, hoz⟩, red, La.disj s1, La.disj s2, La.disj s3, La.disj s4, La.disj s5,
    La.disj s6, La.disj s7, La.disj s8, La.disj s9, La.disj s10, La.stkD hrd, La.stkD hrs, La.stkD hre,
    La.stkD hrr, La.stkD hrz, La.nwp hrd, La.nwp hrs, La.nwp hre, La.nwp hrr, La.nwp hrz,
    covers_append (covers_cons (La.cR hrr) covers_nil)
      (covers_cons (La.cR hrd) (covers_cons (La.cR hrs) (covers_cons (La.cR hre) (covers_cons (La.cR hrz) covers_nil)))),
    covers_cons (La.cW hwd) (covers_cons (La.cW hws) (covers_cons (La.cW hwe) (covers_cons (La.cW hwz) covers_nil)))⟩

theorem KgRowH.of {V : KgRep} {k : Nat} {ek a s e z : Ptr} (hc : krChk (rbs ++ wbs) wbs k ek a s e z = true)
    (redA : VecReducedW 16 st.mem (pa st a) k) (repS : ∃ f : Nat → Poly, ∀ j < k, V.S st.mem (pa st s + BitVec.ofNat 64 (1024 * j)) (f j))
    (repE : ∃ g, V.E st.mem (pa st e) g) : KgRowH V k ek a s e z st := by
  simp only [krChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hrk⟩, hwk⟩, ⟨hoa, hra⟩⟩, ⟨hos, hrs⟩⟩, ⟨⟨hoe, hre⟩, hwe⟩⟩, ⟨⟨hoz, hrz⟩, hwz⟩⟩,
    s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩ := hc
  exact ⟨⟨hok, hoa, hos, hoe, hoz⟩, redA, repS, repE, La.disj s1, La.disj s2, La.disj s3, La.disj s4,
    La.disj s5, La.disj s6, La.disj s7, La.disj s8, La.disj s9, La.stkD hrk, La.stkD hra, La.stkD hrs,
    La.stkD hre, La.stkD hrz, La.nwp hrk, La.nwp hra, La.nwp hrs, La.nwp hre, La.nwp hrz,
    covers_append (covers_cons (La.cR hra) (covers_cons (La.cR hrs) covers_nil))
      (covers_cons (La.cR hrk) (covers_cons (La.cR hre) (covers_cons (La.cR hrz) covers_nil))),
    covers_cons (La.cW hwk) (covers_cons (La.cW hwe) (covers_cons (La.cW hwz) covers_nil))⟩

end

theorem knChk_in {bs wbs : List (Reg × Nat)} {k : Nat} {dk s e se z : Ptr} (hc : knChk bs wbs k dk s e se z = true) :
    inB bs dk (384 * k) = true ∧ inB bs s (1024 * k) = true ∧ inB bs e (1024 * k) = true ∧
      inB bs se (1024 * k) = true ∧ inB bs z 4096 = true := by
  simp only [knChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  exact ⟨wrOk_in h1, wrOk_in h2, wrOk_in h3, rdOk_in h4, wrOk_in h5⟩

theorem krChk_in {bs wbs : List (Reg × Nat)} {k : Nat} {ek a s e z : Ptr} (hc : krChk bs wbs k ek a s e z = true) :
    inB bs ek 384 = true ∧ inB bs a (512 * k) = true ∧ inB bs s (1024 * k) = true ∧
      inB bs e 1024 = true ∧ inB bs z 4096 = true := by
  simp only [krChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  exact ⟨wrOk_in h1, rdOk_in h2, rdOk_in h3, wrOk_in h4, wrOk_in h5⟩

section
variable {V : KgRep} {L : Kem} {M : KMul} (hK : KgRowsOk V L M) {rbs wbs : List (Reg × Nat)}
include hK

theorem kgNttAt_okL {st : State} (La : Lay rbs wbs st) {dk s e se z : Ptr} (hs : NA s) (he : NA e) (hse : NA se)
    (hz : NA z) (hc : knChk (rbs ++ wbs) wbs L.k dk s e se z = true)
    (red : VecReducedW 16 st.mem (pa st se) (2 * L.k)) :
    WP isa (L.kgNttAt M dk s e se z) st fun s' =>
      PPost st s' [(dk, 384 * L.k), (s, 1024 * L.k), (e, 1024 * L.k), (z, 4096)] ∧
      (∀ j < L.k, V.S s'.mem (pa st s + BitVec.ofNat 64 (1024 * j)) (ntt (polyAtW 16 st.mem (pa st se + BitVec.ofNat 64 (512 * j))))) ∧
      (∀ j < L.k, V.E s'.mem (pa st e + BitVec.ofNat 64 (1024 * j)) (ntt (polyAtW 16 st.mem (pa st se + BitVec.ofNat 64 (512 * (L.k + j)))))) ∧
      bytesAt s'.mem (pa st dk) (384 * L.k) = encodeVec ((vecAtW 16 st.mem (pa st se) L.k).map ntt) :=
  kgNttAt_ok hK hs he hse hz (KgNttH.of La hc red)

theorem kgNttAt_trL {dk s e se z : Ptr} (hs : NA s) (he : NA e) (hse : NA se) (hz : NA z)
    (hc : knChk (rbs ++ wbs) wbs L.k dk s e se z = true) :
    RelCT isa (fun x y' => LRel rbs wbs x y' ∧ VecReducedW 16 x.mem (pa x se) (2 * L.k) ∧
      VecReducedW 16 y'.mem (pa y' se) (2 * L.k))
      (L.kgNttAt M dk s e se z) fun _ _ => True :=
  RelCT.mono (kgNttAt_tr hK hs he hse hz) (fun _ _ ⟨e, r1, r2⟩ =>
    ⟨KgNttH.of e.1 hc r1, KgNttH.of e.2.1 hc r2, e.eq (knChk_in hc).1, e.eq (knChk_in hc).2.1,
      e.eq (knChk_in hc).2.2.1, e.eq (knChk_in hc).2.2.2.1, e.eq (knChk_in hc).2.2.2.2, e.2.2.2⟩) fun _ _ _ => trivial

theorem kgRowAt_okL {st : State} (La : Lay rbs wbs st) {ek a s e z : Ptr} (ha : NA a) (hs : NA s) (he : NA e)
    (hz : NA z) (hc : krChk (rbs ++ wbs) wbs L.k ek a s e z = true)
    (redA : VecReducedW 16 st.mem (pa st a) L.k) (repS : ∃ f : Nat → Poly, ∀ j < L.k, V.S st.mem (pa st s + BitVec.ofNat 64 (1024 * j)) (f j))
    (repE : ∃ g, V.E st.mem (pa st e) g) :
    WP isa (L.kgRowAt M ek a s e z) st fun s' => PPost st s' [(ek, 384), (e, 1024), (z, 4096)] ∧
      ∀ (f : Nat → Poly) (g : Poly), (∀ j < L.k, V.S st.mem (pa st s + BitVec.ofNat 64 (1024 * j)) (f j)) → V.E st.mem (pa st e) g →
        bytesAt s'.mem (pa st ek) 384 = encode12 (add (dot (vecAtW 16 st.mem (pa st a) L.k) ((List.range L.k).map f)) g) :=
  kgRowAt_ok hK ha hs he hz (KgRowH.of La hc redA repS repE)

theorem kgRowAt_trL {ek a s e z : Ptr} (ha : NA a) (hs : NA s) (he : NA e) (hz : NA z)
    (hc : krChk (rbs ++ wbs) wbs L.k ek a s e z = true) :
    RelCT isa (fun x y' => LRel rbs wbs x y' ∧
      (VecReducedW 16 x.mem (pa x a) L.k ∧ (∃ f : Nat → Poly, ∀ j < L.k, V.S x.mem (pa x s + BitVec.ofNat 64 (1024 * j)) (f j)) ∧
        ∃ g, V.E x.mem (pa x e) g) ∧
      (VecReducedW 16 y'.mem (pa y' a) L.k ∧ (∃ f : Nat → Poly, ∀ j < L.k, V.S y'.mem (pa y' s + BitVec.ofNat 64 (1024 * j)) (f j)) ∧
        ∃ g, V.E y'.mem (pa y' e) g))
      (L.kgRowAt M ek a s e z) fun _ _ => True :=
  RelCT.mono (kgRowAt_tr hK ha hs he hz) (fun _ _ ⟨e, ⟨r1, r2, r3⟩, r4, r5, r6⟩ =>
    ⟨KgRowH.of e.1 hc r1 r2 r3, KgRowH.of e.2.1 hc r4 r5 r6, e.eq (krChk_in hc).1, e.eq (krChk_in hc).2.1,
      e.eq (krChk_in hc).2.2.1, e.eq (krChk_in hc).2.2.2.1, e.eq (krChk_in hc).2.2.2.2, e.2.2.2⟩) fun _ _ _ => trivial

end

end VG.Proof.MlKem.X86_64

end

end

/-!
# ML-KEM on x86-64: key generation hashing `ek` while it samples `Â`, before the rows

`kemKeyGenH16With` and `kemKeyGenH1024With` (`KeyGenH16.lean`) up to their
rows: what each piece, and each function, needs of the layout (`KgH16Wf`,
`KgH1024Wf`, evaluated for each parameter set), what holds while they sample
the noise (`KN`) and from the noise's transforms on (`KH`), and the pieces:
the outputs of `PRF₂` (`prfs_ok`) and `s ‖ e` (`ses_ok`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt)

/-! ## A copy through `ymm0` (`copyY`) -/

theorem r13_bases : Reg.r13 ∈ bases := by decide

/-- A value read where the same bytes are. -/
theorem readW_moved {m m' : Mem} {p q : Addr} {w : Nat}
    (h : ∀ i < w / 8, m' (q + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) : m'.readW q w = m.readW p w := by
  suffices H : ∀ n (p q : Addr), (∀ i < n, m' (q + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) → m'.read q n = m.read p n by
    simp only [Mem.readW, H _ p q h]
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro p q h
    have h0 := h 0 (Nat.succ_pos _)
    simp only [BitVec.add_zero] at h0
    simp only [Mem.read]
    rw [h0, ih (p + 1) (q + 1) fun i hi => ?_]
    have := h (i + 1) (Nat.succ_lt_succ hi)
    rwa [Offset.add_ofNat_succ, Offset.add_ofNat_succ] at this

/-- A polynomial of 16-bit coefficients where its bytes are copied. -/
theorem polyIsW16_moved {m m' : Mem} {p q : Addr} {f : Poly} (h : bytesAt m' q 512 = bytesAt m p 512)
    (hf : PolyIsW 16 m p f) : PolyIsW 16 m' q f := by
  have hb : ∀ k < 512, m' (q + BitVec.ofNat 64 k) = m (p + BitVec.ofNat 64 k) := fun k hk => by
    have := congrArg (·[k]?) h
    simpa only [bytesAt, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] using this
  have hc : ∀ i < n, coeffAtW 16 m' q i = coeffAtW 16 m p i := fun i hi => by
    rw [n_eq] at hi
    refine readW_moved fun k hk => ?_
    rw [show 16 / 8 * i = 2 * i from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ (by omega_using [hi, hk])
  exact ⟨fun i hi => by rw [hc i hi]; exact hf.1 i hi,
    (ext_getElem! fun i hi => by rw [polyAtW_get _ _ _ hi, polyAtW_get _ _ _ hi, hc i hi]).trans hf.2⟩

theorem ymm0_setV (s : State) (lo hi : BitVec 128) : (s.setV .l256 .xmm0 lo hi).ymm .xmm0 = hi ++ lo := by
  simp [State.ymm, State.setV]

theorem split256 (v : BitVec 256) : v.extractLsb' 128 128 ++ v.extractLsb' 0 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 128
  · simp [h]
  · simp [h, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]

theorem copyYStep_ok (s : State) (h0 : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 32) (h1 : InRegions s.wr (s.gpr .rdi) 32) :
    WP isa (.block copyYStep) s fun s' =>
      (s'.mem = s.mem.writeW (s.gpr .rdi) (s.mem.readW (s.gpr .rsi) 256) ∧ s'.gpr .rdi = s.gpr .rdi + 32 ∧
        s'.gpr .rsi = s.gpr .rsi + 32 ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0)) ∧
      Keep [.rdi, .rsi, .rcx] s s' := by
  refine WP.keep _ ?_ (by decide)
  unfold copyYStep
  xrun [h0, h1, State.load256, State.store256, ea_at, State.setV_wr, State.setV_gpr, State.setV_ea, State.setV_mem,
    ymm0_setV, split256]

/-- Byte `j` of 32 bytes at `p + e` copied from `q + e`, for `e ≤ j < e + 32`. -/
theorem copy32_in (m : Mem) (p q : Addr) {e j : Nat} (h₁ : e ≤ j) (h₂ : j < e + 32) :
    (m.writeW (p + BitVec.ofNat 64 e) (m.readW (q + BitVec.ofNat 64 e) 256)) (p + BitVec.ofNat 64 j) =
      m (q + BitVec.ofNat 64 j) := by
  have ej : ∀ r : Addr, r + BitVec.ofNat 64 j = r + BitVec.ofNat 64 e + BitVec.ofNat 64 (j - e) := fun r => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show e + (j - e) = j by omega_using [h₁]]
  rw [ej p, writeW_byte _ _ _ (show 8 * (j - e + 1) ≤ 256 by omega_using [h₂]) (by decide), byte_readW _ _ (by omega_using [h₂]), ← ej q]

theorem copyY_ok (dst src : Ptr) (n : Nat) (hn0 : 0 < n) (h32 : n % 32 = 0) (hn : n < 2 ^ 31) (hd : dst.2 < 2 ^ 31)
    (hs : src.2 < 2 ^ 31) (hsr : src.1 ≠ .rdi) (s : State)
    (hrd : InRegions (s.rd ++ s.wr) (pa s src) n) (hwr : InRegions s.wr (pa s dst) n)
    (hdj : Region.Disjoint ⟨pa s src, n⟩ ⟨pa s dst, n⟩) :
    WP isa (copyY dst src n) s fun s' =>
      bytesAt s'.mem (pa s dst) n = bytesAt s.mem (pa s src) n ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧
        Keep [.rcx, .rsi, .rdi] s s' := by
  unfold copyY lea
  refine WP.seq (WP.mono (WP.keep [.rdi, .rsi, .rcx] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rdi = pa s dst ∧
      s'.gpr .rsi = pa s src ∧ s'.gpr .rcx = BitVec.ofNat 64 (n / 32))
    (by xrun [sx_ofNat hd, sx_ofNat hs, hsr, List.cons_append, List.nil_append,
      sw_ofNat (show n / 32 < 2 ^ 32 by omega_using [hn])])
    (by rfl)) fun s1 ⟨⟨hm1, hdi1, hsi1, hcx1⟩, k1⟩ => ?_)
  refine WP.mono (wp_countdown (cnt := .rcx) (N := n / 32) (by omega_using [hn]) (by omega_using [hn0, h32]) (fun k s' =>
      s'.gpr .rdi = pa s dst + BitVec.ofNat 64 (32 * k) ∧ s'.gpr .rsi = pa s src + BitVec.ofNat 64 (32 * k) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧
      (∀ j < 32 * k, s'.mem (pa s dst + BitVec.ofNat 64 j) = s.mem (pa s src + BitVec.ofNat 64 j)) ∧
      Keep [.rcx, .rsi, .rdi] s s')
    (fun k hk s' ⟨hdi, hsi, hrd', hwr', hf, hc, kk⟩ _ => ?_) (fun _ h => h)
    ⟨by rw [hdi1]; simp, by rw [hsi1]; simp, k1.2.1, k1.2.2, by rw [hm1]; exact Frame.refl _ _,
      fun j hj => absurd hj (by omega_using []), k1.mono (by decide)⟩ hcx1)
    fun s' ⟨_, _, _, _, hf, hc, kk⟩ => ⟨?_, hf, kk⟩
  · have r32 : InRegions (s'.rd ++ s'.wr) (s'.gpr .rsi) 32 := by
      rw [hrd', hwr', hsi]
      obtain ⟨r, hr, hcr⟩ := hrd
      exact ⟨r, hr, CallLay.contains_trans hcr (by omega_using [hk]) (by omega_using [hn])⟩
    have w32 : InRegions s'.wr (s'.gpr .rdi) 32 := by
      rw [hwr', hdi]
      obtain ⟨r, hr, hcr⟩ := hwr
      exact ⟨r, hr, CallLay.contains_trans hcr (by omega_using [hk]) (by omega_using [hn])⟩
    refine WP.mono (copyYStep_ok s' r32 w32) fun s'' ⟨⟨hm, hdi', hsi', hcx, hz⟩, k'⟩ =>
        ⟨⟨by rw [hdi', hdi, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_add]; rfl,
          by rw [hsi', hsi, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_add]; rfl,
          k'.2.1.trans hrd', k'.2.2.trans hwr', ?_, fun j hj => ?_, (kk.trans k').mono (by decide)⟩, hcx, hz⟩
    · rw [hm, hdi]
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hn, hk]))
    · have hsrc : ∀ t < n, s'.mem (pa s src + BitVec.ofNat 64 t) = s.mem (pa s src + BitVec.ofNat 64 t) :=
        fun t ht => hf.bytes (R := ⟨pa s src, n⟩) (by simpa using hdj) (show n ≤ 2 ^ 64 by omega_using [hn]) ht
      rw [hm, hdi, hsi]
      by_cases e : 32 * k ≤ j
      · rw [copy32_in _ _ _ e (by omega_using [hj]), hsrc j (by omega_using [hk, hj])]
      · have hj' : j < 32 * k := by omega_using [e]
        have := readW_writeW_off s'.mem (pa s dst) (s'.mem.readW (pa s src + BitVec.ofNat 64 (32 * k)) 256)
          (d := j) (e := 32 * k) (n := 1) (by omega_using [hn, hk, hj]) (by omega_using [hn, hk]) (by omega_using [e])
        rw [Nat.mul_one, readW_8, readW_8] at this
        rw [this, hc j hj']
  · simp only [bytesAt]
    exact List.map_congr_left fun i hi => hc i (by have := List.mem_range.mp hi; omega_using [h32, this])

def copyYChk (bs wbs : List (Reg × Nat)) (dst src : Ptr) (n : Nat) : Bool :=
  wrOk bs wbs dst n && rdOk bs src n && sepB bs src n dst n && decide (0 < n) && decide (n % 32 = 0) &&
    decide (n < 2 ^ 31)

theorem copyY_okL {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s) {dst src : Ptr} {n : Nat} (hsr : src.1 ≠ .rdi)
    (hc : copyYChk (rbs ++ wbs) wbs dst src n = true) :
    WP isa (copyY dst src n) s fun s' => PPost s s' [(dst, n)] ∧
      bytesAt s'.mem (pa s dst) n = bytesAt s.mem (pa s src) n := by
  simp only [copyYChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hod, hid⟩, hwd⟩, hos, his⟩, hs⟩, hn0⟩, h32⟩, hn⟩ := hc
  have hrd : InRegions (s.rd ++ s.wr) (pa s src) n := L.cR his _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  have hwr : InRegions s.wr (pa s dst) n := L.cW hwd _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  exact WP.mono (copyY_ok dst src n hn0 h32 hn hod hos hsr s hrd hwr (L.disj hs))
    fun s' ⟨hb, hf, k⟩ => ⟨post_of_keep k (by decide) hf, hb⟩

namespace KeyGenH

open KeyGen KeyGen16 VG.Impl.MlKem.X86_64.Top16 VG.Impl.MlKem.X86_64.KeyGenH16

variable (K : Kem16)

/-! ## The regions -/

/-- `ŝ[j]` and `ê[j]` (`u32`s), row `j` of `ek`, and the sponge's state and blocks. -/
abbrev shP (j : Nat) : Ptr := sc (K.oSH + 1024 * j)
abbrev ehP (j : Nat) : Ptr := sc (K.oEH + 1024 * j)
abbrev ekP (j : Nat) : Ptr := (.r12, 384 * j)
abbrev hsP : Ptr := sc (Encaps16.oHS K)
abbrev hbP : Ptr := sc (Encaps16.oHB K)
/-- `Â`, after the key in `dk`. -/
abbrev kA : Ptr := (.r13, K.L.dkLen)

/-- `ρ` (twice) and `σ`. -/
abbrev baseR : List (Ptr × Nat) := [(sc oG, 32), (sigP, 32), (sc oSB, 32)]
abbrev shR : List (Ptr × Nat) := (List.range K.L.k).map fun j => (shP K j, 1024)
/-- `ê[j]` for `i ≤ j < k`. -/
abbrev ehR (i : Nat) : List (Ptr × Nat) := (List.range (K.L.k - i)).map fun j => (ehP K (i + j), 1024)
abbrev dkR : List (Ptr × Nat) := [((.r13, 0), 384 * K.L.k)]
abbrev ekR (i : Nat) : List (Ptr × Nat) := (List.range i).map fun j => (ekP j, 384)
abbrev aR (e : Nat) : List (Ptr × Nat) := (List.range e).map fun e' => (kP K e', 512)
abbrev prR : List (Ptr × Nat) := (List.range (2 * K.L.k)).map fun N => (prfO K N, 128)
abbrev rR (n : Nat) : List (Ptr × Nat) := (List.range n).map fun N => (rP K N, 512)
/-- The polynomials of `s ‖ e` but `N`. -/
abbrev rRx (N : Nat) : List (Ptr × Nat) := ((List.range (2 * K.L.k)).filter (· ≠ N)).map fun N' => (rP K N', 512)
/-- `σ`, copied for `frag0`, and its outputs of `PRF₂`. -/
abbrev psP : Ptr := sc (K.oW + Sample4.oPS)
abbrev poP (N : Nat) : Ptr := sc (K.oW + Sample4.oPO + 128 * N)
abbrev poR : List (Ptr × Nat) := (List.range 2).map fun N => (poP K N, 128)

/-- What the matrix's fragments and rows keep: `ê[j]` from `ie` on, the
first `ik` rows of `ek` and the first `e` entries of `Â`. -/
abbrev liveG (ie ik e : Nat) : List (Ptr × Nat) := baseR ++ shR K ++ ehR K ie ++ dkR K ++ ekR ik ++ aR K e
abbrev liveR (i e : Nat) : List (Ptr × Nat) := liveG K i i e

/-- A piece writing `ws` keeps `KC` and every region of `rs`. -/
def keepAll (ws rs : List (Ptr × Nat)) : Bool :=
  kcChk K.L ws && rs.all fun r => keepB (kgB K.L) ws r.1 r.2

/-- What `vg_mlkem*_kpke_keygen_ntt` and `vg_mlkem*_kpke_keygen_row` write. -/
abbrev ntW : List (Ptr × Nat) :=
  [((.r13, 0), 384 * K.L.k), (sc K.oSH, 1024 * K.L.k), (sc K.oEH, 1024 * K.L.k), (sc K.oZ, 4096)]
abbrev rowW (i : Nat) : List (Ptr × Nat) := [(ekP i, 384), (ehP K i, 1024), (sc K.oZ, 4096)]
/-- What a sampler to `a` writes: room for four entries of `Â`, and its working space. -/
abbrev smW (a : Ptr) : List (Ptr × Nat) := [(a, 2048), (sc K.oW, 8192)]

/-! ## What each piece needs of the layout -/

/-- The outputs of `PRF₂` from `PRF₂(σ, lo)` on, `n` of them to `o`, and
their polynomials, with `e` entries of `Â` sampled. -/
structure NsWf (e lo n o : Nat) : Prop where
  ho : o = K.oPR + 128 * lo
  hn : lo + n = 2 * K.L.k
  pr : (prfsChk (kgB K.L) (kgW K.L) n o (K.oW / 32) &&
    keepAll K (prfsW n o (K.oW / 32)) (baseR ++ aR K e)) = true
  se : ∀ N < 2 * K.L.k, (twoChk (kgB K.L) (kgW K.L) (prfO K N) 128 (rP K N) 512 &&
    keepAll K [(rP K N, 512)] (baseR ++ prR K ++ rR K N ++ aR K e)) = true

/-- `nttAt`, with `e` entries of `Â` sampled. -/
def NttWf (e : Nat) : Prop :=
  (knChk (kgB K.L) (kgW K.L) K.L.k (.r13, 0) (sc K.oSH) (sc K.oEH) (sc K.oR) (sc K.oZ) &&
    keepAll K (ntW K) (baseR ++ aR K e ++ [(hsP K, 200)])) = true

/-- `fragTo f` to `a` before row `i` of `t̂`, with `e₁` entries of `Â` sampled. -/
structure FragWf (i e₁ : Nat) (f : HFrag) (a : Ptr) : Prop where
  hi : i ≤ K.L.k
  hm : f.m ≤ 3
  hd : 136 * (f.d + f.m) ≤ 384 * i
  he : f.e ≤ e₁ ∧ e₁ ≤ f.e + 3 ∧ f.e + 3 ≤ K.L.k * K.L.k
  cp : (copyChk (kgB K.L) (kgW K.L) (hbP K) (.r12, 136 * f.d) (136 * f.m) &&
    keepAll K [(hbP K, 136 * f.m)] (liveR K i e₁ ++ [(hsP K, 200)])) = true
  sd : ∀ J < 4, (seedsChk (kgB K.L) (kgW K.L) J &&
    keepAll K (seedW J) (liveR K i e₁ ++ [(hsP K, 200), (hbP K, 136 * f.m)])) = true
  sm : (s4_16Chk (kgB K.L) (kgW K.L) a K.oW && keepAll K (smW K a) (liveR K i f.e)) = true

/-- `fragCopy f` before row `i` of `t̂`, with `e₁` entries of `Â` sampled. -/
structure FragCWf (i e₁ : Nat) (f : HFrag) : Prop extends FragWf K i e₁ f (sc K.oA) where
  cy : (copyYChk (kgB K.L) (kgW K.L) (kP K f.e) (sc K.oA) 1536 &&
    keepAll K [(kP K f.e, 1536)] (liveR K i f.e ++ [(hsP K, 200)])) = true

/-- Row `i` of `t̂`, with `e` entries of `Â` sampled. -/
structure RowWf (i e : Nat) : Prop where
  hi : i < K.L.k
  he : K.L.k * i + K.L.k ≤ e
  rw : (krChk (kgB K.L) (kgW K.L) K.L.k (ekP i) (kP K (K.L.k * i)) (sc K.oSH) (ehP K i) (sc K.oZ) &&
    keepAll K (rowW K i) (liveG K (i + 1) i e ++ [(hsP K, 200)])) = true
  flg : (keepAll K [] (liveR K i e) && keepB (kgB K.L) [] (hsP K) 200) = true

/-- The tail, with `hd` blocks of `ek` absorbed: the sponge's state kept by
the copies of `ρ` and `ek`, copied to the sponge functions' state, and the
rest of `ek` absorbed. -/
structure TailWf (hd : Nat) : Prop where
  le : 136 * hd ≤ K.L.ekLen
  tS : (keepB (kgB K.L) (finW₁ K.L) (hsP K) 200 && keepB (kgB K.L) (finW₂ K.L) (hsP K) 200) = true
  tC : (copyChk (kgB K.L) (kgW K.L) (sc 0) (hsP K) 200 && keepAll K [(sc 0, 200)]
    [((.r12, 0), K.L.ekLen), ((.r13, 0), 384 * K.L.k), ((.r13, 384 * K.L.k), K.L.ekLen)]) = true
  tH : hashChk (kgB K.L) (kgW K.L) [((.r12, 136 * hd), K.L.ekLen - 136 * hd)] 136 (.r13, 384 * K.L.k + K.L.ekLen) 32 = true

/-- Proves one of the structures above for a parameter set. -/
macro "kgh_wf" : tactic => `(tactic| first | (unfold NttWf; decide +kernel) | constructor <;> decide +kernel)

/-- What ML-KEM-768's key generation hashing `ek` in the matrix's fragments
needs of the layout, evaluated for each layout. -/
structure KgH16Wf : Prop extends KgWfB K.L where
  k3 : K.L.k = 3
  -- the noise but `PRF₂(σ, 0)` and `PRF₂(σ, 1)`
  ns : NsWf K 0 2 4 (K.oPR + 256)
  -- row 0 of `Â` with `PRF₂(σ, 0)` and `PRF₂(σ, 1)`
  c0 : (copyChk (kgB K.L) (kgW K.L) (psP K) sigP 32 && keepAll K [(psP K, 32)] (baseR ++ rR K (2 * K.L.k))) = true
  sd0 : ∀ J < 4, (seedsChk (kgB K.L) (kgW K.L) J &&
    keepAll K (seedW J) (baseR ++ rR K (2 * K.L.k) ++ [(psP K, 32)])) = true
  sm0 : (s4_16Chk (kgB K.L) (kgW K.L) (kP K 0) K.oW && keepAll K (smW K (kP K 0)) (baseR ++ rR K (2 * K.L.k))) = true
  hz : (inB (kgW K.L) (hsP K) 200 &&
    keepAll K [(hsP K, 200)] (baseR ++ rR K (2 * K.L.k) ++ aR K 3 ++ poR K)) = true
  cP : ∀ N < 2, (twoChk (kgB K.L) (kgW K.L) (poP K N) 128 (rP K N) 512 &&
    keepAll K [(rP K N, 512)] (baseR ++ rRx K N ++ aR K 3 ++ poR K ++ [(hsP K, 200)])) = true
  -- the transforms, the rows, the fragments and the tail
  nt : NttWf K 3
  r0 : RowWf K 0 3
  f1 : FragWf K 1 3 ⟨3, 2, 0⟩ (kP K 3)
  r1 : RowWf K 1 6
  f2 : FragCWf K 2 6 ⟨6, 3, 2⟩
  r2 : RowWf K 2 9
  tl : TailWf K 5

/-- The eight seeds of the first two rows. -/
abbrev sdR : List (Ptr × Nat) := (List.range 8).map fun k => (sc (34 * k), 34)

/-- A piece of ML-KEM-768's first two rows and noise with eight Keccak states
(`six`) that writes `ws` keeps `ρ`, `σ`, the seeds, the first `e` entries of `Â` and
the first `n` polynomials of `s ‖ e`. -/
def keepQ (ws : List (Ptr × Nat)) (e n : Nat) : Bool := keepAll K ws (baseR ++ rR K n ++ aR K e ++ sdR)

/-- The working spaces of the two groups of three seeds, and the output of `PRF₂(σ, N)`. -/
abbrev wA : Ptr := sc K.oW
abbrev wB : Ptr := sc (K.oW + 8192)
abbrev pqP (N : Nat) : Ptr := sc (K.oW + 8192 * (N / 3) + (Sample4.oBuf + 504 * 3 + 168 * (N % 3)))

/-- What ML-KEM-768's key generation with eight Keccak states needs of the
layout, evaluated for each layout. -/
structure KgH8Wf : Prop extends KgWfB K.L where
  k3 : K.L.k = 3
  -- the first two rows of `Â` and the noise
  sd : ∀ k < 8, seedsChk (kgB K.L) (kgW K.L) k = true
  sk : keepAll K [(sc 0, 272)] (baseR ++ rR K 0 ++ aR K 0) = true
  a : s4_16Chk (kgB K.L) (kgW K.L) (kP K 0) K.oW = true
  b : s4_16Chk (kgB K.L) (kgW K.L) (kP K 3) (K.oW + 8192) 102 = true
  ak : keepQ K (halfW (kP K 0) K.oW) 0 6 = true
  bk : keepQ K (halfW (kP K 3) (K.oW + 8192)) 3 6 = true
  aB : keepB (kgB K.L) (halfW (kP K 0) K.oW) (wB K) 4384 = true
  bA : keepB (kgB K.L) (halfW (kP K 3) (K.oW + 8192)) (wA K) 4384 = true
  q : sqPChk (kgB K.L) (kgW K.L) K.oW (oG + 32) 32 = true
  qk : keepQ K (sqW K.oW) 0 0 = true
  c : ∀ N < 6, (twoChk (kgB K.L) (kgW K.L) (pqP K N) 128 (rP K N) 512 && keepQ K [(rP K N, 512)] 0 N &&
    (keepB (kgB K.L) [(rP K N, 512)] (wA K) 4384 && keepB (kgB K.L) [(rP K N, 512)] (wB K) 4384)) = true
  hz : (inB (kgW K.L) (hsP K) 200 &&
    keepAll K [(hsP K, 200)] (baseR ++ rR K (2 * K.L.k) ++ aR K 6)) = true
  -- the transforms, the rows, the fragment and the tail
  nt : NttWf K 6
  r0 : RowWf K 0 6
  r1 : RowWf K 1 6
  f2 : FragCWf K 2 6 ⟨6, 3, 0⟩
  r2 : RowWf K 2 9
  tl : TailWf K 3

/-- What ML-KEM-1024's key generation hashing `ek` in the matrix's fragments
needs of the layout. -/
structure KgH1024Wf : Prop extends KgWfB K.L where
  k4 : K.L.k = 4
  -- the first eight entries of `Â`, four at a time or all at once
  q4 : ∀ q < 2, (quad16Chk (kgB K.L) (kgW K.L) (kP K (4 * q)) K.oW &&
    keepAll K (quad16W (kP K (4 * q)) K.oW) (baseR ++ aR K (4 * q))) = true
  o8 : (oct16Chk (kgB K.L) (kgW K.L) (kP K 0) K.oW && keepAll K (octW (kP K 0) K.oW) baseR) = true
  ns : NsWf K 8 0 8 K.oPR
  hz : (inB (kgW K.L) (hsP K) 200 &&
    keepAll K [(hsP K, 200)] (baseR ++ rR K (2 * K.L.k) ++ aR K 8)) = true
  nt : NttWf K 8
  r0 : RowWf K 0 8
  r1 : RowWf K 1 8
  f2 : FragWf K 2 8 ⟨8, 3, 0⟩ (kP K 8)
  f3 : FragWf K 2 11 ⟨11, 2, 3⟩ (kP K 11)
  r2 : RowWf K 2 14
  f4 : FragCWf K 3 14 ⟨13, 3, 5⟩
  r3 : RowWf K 3 16
  tl : TailWf K 8

variable {K}

theorem keepAll_spec {ws rs : List (Ptr × Nat)} (h : keepAll K ws rs = true) :
    kcChk K.L ws = true ∧ ∀ r ∈ rs, keepB (kgB K.L) ws r.1 r.2 = true := by
  simp only [keepAll, Bool.and_eq_true, List.all_eq_true] at h
  exact h

theorem pa_off (s : State) (o d : Nat) : pa s (sc o) + BitVec.ofNat 64 d = pa s (sc (o + d)) := by
  simp only [pa]; rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## While the noise is sampled -/

/-- After `G(d ‖ k)` and the first `e` entries of `Â`, the outputs of `PRF₂`
from `PRF₂(σ, lo)` on, and the polynomials of `s ‖ e` from `lo` to `n`. -/
structure KN (K : Kem16) (e lo n : Nat) (σ s : State) : Prop where
  kc : KC K.L σ s
  rho : bytesAt s.mem (pa s (sc oG)) 32 = rhoK K.L σ
  sig : bytesAt s.mem (pa s sigP) 32 = KPke.kgSigma K.L.p (kgD σ)
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = rhoK K.L σ
  mat : MatB16 K.L.k (kA K) (rhoK K.L σ) e s
  prf : ∀ N < 2 * K.L.k, lo ≤ N →
    bytesAt s.mem (pa s (prfO K N)) 128 = prf 2 (KPke.kgSigma K.L.p (kgD σ)) (BitVec.ofNat 8 N)
  se : ∀ N < n, lo ≤ N → PolyIsW 16 s.mem (pa s (rP K N)) (cbd (KPke.kgSigma K.L.p (kgD σ)) N)

/-- Before the transforms: the first `e` entries of `Â`, `s ‖ e`, and the
sponge's state zeroed. -/
structure KP (K : Kem16) (e : Nat) (σ s : State) : Prop where
  kc : KC K.L σ s
  rho : bytesAt s.mem (pa s (sc oG)) 32 = rhoK K.L σ
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = rhoK K.L σ
  se : ∀ N < 2 * K.L.k, PolyIsW 16 s.mem (pa s (rP K N)) (cbd (KPke.kgSigma K.L.p (kgD σ)) N)
  mat : MatB16 K.L.k (kA K) (rhoK K.L σ) e s
  hs : stateAt s.mem (pa s (hsP K)) = HSponge.hstate (ekK K.L σ) 0

/-! ## From the transforms on -/

/-- Row `j` of `t̂`, encoded. -/
abbrev tRow (L : Kem) (σ : State) (j : Nat) : List Byte := encode12 (KPke.kgT L.p (aHat (rhoK L σ)) (kgD σ) j)

/-- Before row `i` of `t̂`, with the first `e` entries of `Â` sampled, and
`h` blocks of `ek` absorbed. -/
structure KH (K : Kem16) (V : KgRep) (σ : State) (i e h : Nat) (s : State) : Prop where
  kc : KC K.L σ s
  rho : bytesAt s.mem (pa s (sc oG)) 32 = rhoK K.L σ
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = rhoK K.L σ
  sh : ∀ j < K.L.k, V.S s.mem (pa s (shP K j)) (KPke.kgS K.L.p (kgD σ) j)
  eh : ∀ j < K.L.k, i ≤ j → V.E s.mem (pa s (ehP K j)) (KPke.kgE K.L.p (kgD σ) j)
  dk : bytesAt s.mem (pa s (.r13, 0)) (384 * K.L.k) = KPke.dkPKE K.L.p (kgD σ)
  mat : MatB16 K.L.k (kA K) (rhoK K.L σ) e s
  ok : allOk K.L.k (rhoK K.L σ) e → (∀ j < i, bytesAt s.mem (pa s (ekP j)) 384 = tRow K.L σ j) ∧
    stateAt s.mem (pa s (hsP K)) = HSponge.hstate (ekK K.L σ) h

theorem KgRep.keepS (V : KgRep) {rbs wbs : List (Reg × Nat)} {us : List (Ptr × Nat)} {s s' : State} {p : Ptr} {f : Poly} (L : Lay rbs wbs s)
    (hP : PPostB s s' us) (hc : keepB (rbs ++ wbs) us p 1024 = true) (h : V.S s.mem (pa s p) f) : V.S s'.mem (pa s' p) f := by
  rw [hP.pa (keepB_cs hc)]
  exact V.congS (bytes_frame hP.frame (L.fdisj hc) (by decide)) h

theorem KgRep.keepE (V : KgRep) {rbs wbs : List (Reg × Nat)} {us : List (Ptr × Nat)} {s s' : State} {p : Ptr} {f : Poly} (L : Lay rbs wbs s)
    (hP : PPostB s s' us) (hc : keepB (rbs ++ wbs) us p 1024 = true) (h : V.E s.mem (pa s p) f) : V.E s'.mem (pa s' p) f := by
  rw [hP.pa (keepB_cs hc)]
  exact V.congE (bytes_frame hP.frame (L.fdisj hc) (by decide)) h

/-- What holds of the regions besides `Â`, `ek` and the sponge, from `ê[i]` on. -/
structure KS (K : Kem16) (V : KgRep) (σ : State) (i : Nat) (s : State) : Prop where
  kc : KC K.L σ s
  rho : bytesAt s.mem (pa s (sc oG)) 32 = rhoK K.L σ
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = rhoK K.L σ
  sh : ∀ j < K.L.k, V.S s.mem (pa s (shP K j)) (KPke.kgS K.L.p (kgD σ) j)
  eh : ∀ j < K.L.k, i ≤ j → V.E s.mem (pa s (ehP K j)) (KPke.kgE K.L.p (kgD σ) j)
  dk : bytesAt s.mem (pa s (.r13, 0)) (384 * K.L.k) = KPke.dkPKE K.L.p (kgD σ)

theorem KH.ks {V : KgRep} {i e h : Nat} {σ s : State} (H : KH K V σ i e h s) : KS K V σ i s := ⟨H.kc, H.rho, H.sb, H.sh, H.eh, H.dk⟩

theorem KH.of {V : KgRep} {i e h : Nat} {σ s : State} (H : KS K V σ i s) (hm : MatB16 K.L.k (kA K) (rhoK K.L σ) e s)
    (ho : allOk K.L.k (rhoK K.L σ) e → (∀ j < i, bytesAt s.mem (pa s (ekP j)) 384 = tRow K.L σ j) ∧
      stateAt s.mem (pa s (hsP K)) = HSponge.hstate (ekK K.L σ) h) : KH K V σ i e h s :=
  ⟨H.kc, H.rho, H.sb, H.sh, H.eh, H.dk, hm, ho⟩

/-- `ρ`, `ŝ`, `ê` from `ie` on, and `dk_PKE`. -/
abbrev statR (K : Kem16) (ie : Nat) : List (Ptr × Nat) := baseR ++ shR K ++ ehR K ie ++ dkR K

section
variable {V : KgRep} (W : KgWfB K.L) {σ : State} (hp : (keyGenK K.L).pre σ)
include W hp

/-- A piece that writes `ws` and keeps the regions of the first `e` entries
of `Â` and `r15` keeps them. -/
theorem MatB16.keepAll {e : Nat} {s s' : State} (hc : KC K.L σ s) (h : MatB16 K.L.k (kA K) (rhoK K.L σ) e s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (h15 : s'.gpr .r15 = s.gpr .r15)
    (hk : ∀ r ∈ aR K e, keepB (kgB K.L) ws r.1 r.2 = true) : MatB16 K.L.k (kA K) (rhoK K.L σ) e s' :=
  ⟨r13_bases, by rw [h15]; exact h.r15, fun e' he' f hf => (hc.lay W hp).keepPoly16 hP
    (hk _ (List.mem_map.2 ⟨e', List.mem_range.2 he', rfl⟩)) (h.mat e' he' f hf)⟩

/-- A piece that writes `ws`, keeps the regions of `rs` and `r15`, keeps
the facts about them. -/
theorem KH.keepG {i i' e h : Nat} (hi : i ≤ i') {s s' : State} (H : KH K V σ i e h s) {ws : List (Ptr × Nat)}
    (hP : PPostB s s' ws) (h15 : s'.gpr .r15 = s.gpr .r15) (hkc : kcChk K.L ws = true)
    (hk : ∀ r ∈ liveG K i' i e, keepB (kgB K.L) ws r.1 r.2 = true)
    (hrow : allOk K.L.k (rhoK K.L σ) e → ∀ j, i ≤ j → j < i' → bytesAt s'.mem (pa s' (ekP j)) 384 = tRow K.L σ j)
    (hhs : keepB (kgB K.L) ws (hsP K) 200 = true) : KH K V σ i' e h s' := by
  have L₀ := H.kc.lay W hp
  have m : ∀ r, r ∈ liveG K i' i e → keepB (kgB K.L) ws r.1 r.2 = true := hk
  have mB : ∀ r ∈ baseR, r ∈ liveG K i' i e := fun r h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ h))))
  refine ⟨H.kc.step W hp hP hkc, ?_, ?_, fun j hj => ?_, fun j hj hij => ?_, ?_,
    MatB16.keepAll W hp H.kc H.mat hP h15 fun r hr => m r (List.mem_append_right _ hr),
    fun ho => ⟨fun j hj => ?_, ?_⟩⟩
  · rw [L₀.keepBytes hP (m (sc oG, 32) (mB _ (by simp)))]; exact H.rho
  · rw [L₀.keepBytes hP (m (sc oSB, 32) (mB _ (by simp)))]; exact H.sb
  · exact KgRep.keepS V L₀ hP (m _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))))))
      (H.sh j hj)
  · have hm : (ehP K j, 1024) ∈ liveG K i' i e := List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j - i', List.mem_range.2 (by omega_using [hj, hij]),
        by rw [Nat.add_sub_cancel' hij]⟩))))
    exact KgRep.keepE V L₀ hP (m _ hm) (H.eh j hj (by omega_using [hi, hij]))
  · rw [L₀.keepBytes hP (m _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _)))))]; exact H.dk
  · by_cases hji : j < i
    · rw [L₀.keepBytes hP (m _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨j, List.mem_range.2 hji, rfl⟩))))]; exact (H.ok ho).1 j hji
    · exact hrow ho j (by omega_using [hji]) hj
  · rw [EkF.stateAt_keep L₀ hP hhs]; exact (H.ok ho).2

theorem KS.keep {i i' : Nat} (hi : i ≤ i') {s s' : State} (h : KS K V σ i s) {ws : List (Ptr × Nat)}
    (hP : PPostB s s' ws) (hkc : kcChk K.L ws = true)
    (hk : ∀ r ∈ statR K i', keepB (kgB K.L) ws r.1 r.2 = true) : KS K V σ i' s' := by
  have L₀ := h.kc.lay W hp
  refine ⟨h.kc.step W hp hP hkc, ?_, ?_, fun j hj => ?_, fun j hj hij => ?_, ?_⟩
  · rw [L₀.keepBytes hP (hk (sc oG, 32) (by simp))]; exact h.rho
  · rw [L₀.keepBytes hP (hk (sc oSB, 32) (by simp))]; exact h.sb
  · exact KgRep.keepS V L₀ hP (hk _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))) (h.sh j hj)
  · exact KgRep.keepE V L₀ hP (hk (ehP K j, 1024) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨j - i', List.mem_range.2 (by omega_using [hj, hij]), by rw [Nat.add_sub_cancel' hij]⟩)))) (h.eh j hj (by omega_using [hi, hij]))
  · rw [L₀.keepBytes hP (hk _ (List.mem_append_right _ (List.mem_singleton_self _)))]; exact h.dk

theorem KH.keep {i e h : Nat} {s s' : State} (H : KH K V σ i e h s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (h15 : s'.gpr .r15 = s.gpr .r15) (hkc : kcChk K.L ws = true)
    (hk : ∀ r ∈ liveR K i e, keepB (kgB K.L) ws r.1 r.2 = true)
    (hhs : keepB (kgB K.L) ws (hsP K) 200 = true) : KH K V σ i e h s' :=
  H.keepG W hp (Nat.le_refl _) hP h15 hkc hk (fun _ _ h₁ h₂ => absurd h₂ (by omega_using [h₁])) hhs

/-- The outputs of `PRF₂` from `PRF₂(σ, lo)` on. -/
theorem prfs_ok (v : Sample4Impl) {e lo n o : Nat} (N : NsWf K e lo n o) {s : State} (h : KA K.L σ s)
    (hm : MatB16 K.L.k (kA K) (rhoK K.L σ) e s) :
    WP isa (v.callee.prfs lo n o (K.oW / 32)) s (KN K e lo lo σ) := by
  have hc := N.pr
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hkc, hr⟩ := keepAll_spec hc.2
  have L₀ := h.kc.lay W hp
  refine WP.mono (v.prfs_ok L₀ (kgB_bases K.L) (by have := N.hn; have := W.k; omega) hc.1) fun s' ⟨hP, hb⟩ => ?_
  have hσ : bytesAt s'.mem (pa s' sigP) 32 = bytesAt s.mem (pa s sigP) 32 := L₀.keepBytes hP.b (hr (sigP, 32) (.tail _ (.head _)))
  refine ⟨h.kc.step W hp hP.b hkc, by rw [L₀.keepBytes hP.b (hr (sc oG, 32) (by simp))]; exact h.rho,
    hσ.trans h.sig, by rw [L₀.keepBytes hP.b (hr (sc oSB, 32) (by simp))]; exact h.sb,
    MatB16.keepAll W hp h.kc hm hP.b (hP.cs .r15 (by decide)) fun r hr' => hr r (List.mem_append_right _ hr'),
    fun N' hN h2 => ?_, fun _ h h2 => absurd h (by omega_using [h2])⟩
  have := hb (N' - lo) (by have := N.hn; omega_using [hN, this, h2])
  rw [N.ho, show K.oPR + 128 * lo + 128 * (N' - lo) = K.oPR + 128 * N' by omega_using [h2], show lo + (N' - lo) = N' by omega_using [h2]] at this
  rw [Top16.prfO, hP.pa rbx_cs, this, h.sig]

/-- `s ‖ e`, polynomial `N`. -/
theorem se_ok {A : Arith} (hA : ArithOk A) {e lo n o : Nat} (NW : NsWf K e lo n o) {N : Nat} (hN : N < 2 * K.L.k)
    (h2 : lo ≤ N) {s : State} (h : KN K e lo N σ s) :
    WP isa (cbdN K A N) s (KN K e lo (N + 1) σ) := by
  have hc := NW.se N hN
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hkc, hr⟩ := keepAll_spec hc.2
  have L₀ := h.kc.lay W hp
  refine WP.mono (cbd2_16At_okL hA L₀ rbx_na hc.1) fun s₁ ⟨hP₁, hp₁⟩ => ?_
  rw [h.prf N hN h2, ← hP₁.pa rbx_cs] at hp₁
  have k : ∀ r ∈ baseR ++ prR K ++ rR K N ++ aR K e, keepB (kgB K.L) [(rP K N, 512)] r.1 r.2 = true := hr
  refine ⟨h.kc.step W hp hP₁.b hkc, ?_, ?_, ?_,
    MatB16.keepAll W hp h.kc h.mat hP₁.b (hP₁.cs .r15 (by decide)) fun r hr' => k r (List.mem_append_right _ hr'),
    fun N' hN' h2' => ?_, fun N' hN' h2' => ?_⟩
  · rw [L₀.keepBytes hP₁.b (k (sc oG, 32) (by simp))]; exact h.rho
  · rw [L₀.keepBytes hP₁.b (k (sigP, 32) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))))))]; exact h.sig
  · rw [L₀.keepBytes hP₁.b (k (sc oSB, 32) (by simp))]; exact h.sb
  · rw [L₀.keepBytes hP₁.b (k (prfO K N', 128) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨N', List.mem_range.2 hN', rfl⟩)))))]; exact h.prf N' hN' h2'
  · rcases (by omega_using [hN'] : N' < N ∨ N' = N) with hN' | rfl
    · exact L₀.keepPoly16 hP₁.b (k (rP K N', 512) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨N', List.mem_range.2 hN', rfl⟩)))) (h.se N' hN' h2')
    · exact hp₁

/-- `s ‖ e` from polynomial `lo` on. -/
theorem ses_ok {A : Arith} (hA : ArithOk A) {e lo n o : Nat} (NW : NsWf K e lo n o) {s : State} (h : KN K e lo lo σ s) :
    WP isa (seqR (cbdN K A) lo n) s (KN K e lo (2 * K.L.k) σ) := by
  rw [← NW.hn]
  exact seqR_ok (I := fun k => KN K e lo k σ) n lo
    (fun k hk hk' s hs => se_ok W hp hA NW (by have := NW.hn; omega_using [hk', this]) hk hs) s h

end

end KeyGenH

end VG.Proof.MlKem.X86_64

end

end

/-! ### `MlKem.X86_64.KgH16Rows`, which this module and modules that import it used -/

section

/-!
# ML-KEM on x86-64: key generation hashing `ek` while it samples `Â`, the rows

The fragment that samples three entries of `Â` while the sponge of `H`
absorbs `m` blocks (`sampleHAtM16_ok`, as `sampleHAt16_ok`), and the pieces
of `kemKeyGenH16With` and `kemKeyGenH1024With`, for any parameter set: a
fragment (`frag_ok`), which absorbs the blocks of `pad(ek)` that the rows
before it wrote (`hb_eq`, `habs_take`), a row of `t̂` (`rowIf_ok`), the
transforms (`nttP_ok`) and the tail (`tail_ok`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt)

/-- The sampler `hashBlocks` chooses, which absorbs `m` blocks. -/
theorem hashBlocks_batch (v : Sample4Impl) {b : Nat → Prog isa} (B : ∀ m ≤ 3, BatchHMOk16 m (b m))
    {m : Nat} (hm : m ≤ 3) : BatchHMOk16 m (v.callee.hashBlocks b m).2 := by
  unfold Callee4.hashBlocks
  by_cases h3 : m = 3
  · subst m
    simp only [↓ite_eq_left]
    cases hh : v.callee.batchH16 with
    | none => exact B 3 hm
    | some h => exact v.batchH16 h hh
  · simp only [ite_eq_right h3]
    exact B m hm

/-- What the fragment computing outputs of `PRF₂`, from `PRF₂(σ, N₀)`, and `G` with `g`, leaves. -/
structure SHPostP16 (g : Bool) (N₀ : Nat) (oa : Ptr) (oz : Nat) (s s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  cs : ∀ r ∈ calleeSaved, r ≠ .r15 → s'.gpr r = s.gpr r
  frame : Frame ([⟨pa s oa, 2048⟩, ⟨pa s (sc oz), 8192⟩] ++ [below (s.gpr .rsp) 32]) s.mem s'.mem
  r15 : s'.gpr .r15 = BitVec.setWidth 64 ((s.gpr .r15).setWidth 32 &&& (if all3_16 s.mem (pa s (sc 0)) then 1 else 0))
  res : ∀ k < 3, ∀ f, sampleNTT minIterations (seed4 s.mem (pa s (sc 0)) k) = some f →
    PolyIsW 16 s'.mem (poly4W true (pa s oa) k) f
  pout : POut g N₀ (pa s (sc oz)) s.mem s'.mem

theorem SHPostP16.b {g : Bool} {N₀ : Nat} {oa : Ptr} {oz : Nat} {s s' : State} (h : SHPostP16 g N₀ oa oz s s') :
    PPostB s s' [(oa, 2048), (sc oz, 8192)] :=
  ⟨h.rd, h.wr, fun r hr => h.cs r (by
      simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide) (by
      simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide),
    h.cs .rsp (by decide) (by decide), h.frame⟩

/-- The glue before a call of the function computing outputs of `PRF₂`. -/
theorem spGlue_ok {N₀ : Nat} (hN : N₀ + 3 ≤ 256) (oa : Ptr) (oz : Nat) (hra : oa.1 ∈ bases) (ha : oa.2 < 2 ^ 31)
    (hz : oz < 2 ^ 31) (s : State) :
    WP isa (.block ((lea .rdi (sc 0) ++ lea .rsi oa ++ lea .rdx (sc oz)) ++
      ([.mov32 .r9 (.imm (BitVec.ofNat 32 (0x1f00 + N₀)))] : List Instr))) s fun s' =>
      ((s'.gpr .rdi = pa s (sc 0) ∧ s'.gpr .rsi = pa s oa ∧ s'.gpr .rdx = pa s (sc oz)) ∧ s'.mem = s.mem) ∧
        Keep argRegs s s' ∧ s'.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N₀) := by
  rw [WP.block_append_iff]
  refine WP.mono (s4Glue_ok oa oz hra ha hz s) fun s₁ ⟨⟨hv, hm⟩, k⟩ =>
    VG.Proof.Sha3.X86_64.wp_mov32i fun s₂ u => VG.Proof.Sha3.X86_64.wp_nil ?_
  refine ⟨⟨⟨by rw [u.other _ (by decide)]; exact hv.1, by rw [u.other _ (by decide)]; exact hv.2.1,
      by rw [u.other _ (by decide)]; exact hv.2.2⟩, u.mem.trans hm⟩,
    ⟨fun r hr => by rw [u.other r (fun h => hr (h ▸ by decide)), k.gpr hr], u.rd.trans k.2.1, u.wr.trans k.2.2⟩, ?_⟩
  rw [u.gpr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_using [hN]

/-- The function computing `PRF₂(σ, N₀)`, `PRF₂(σ, N₀ + 1)` and `PRF₂(σ, N₀ + 2)`, or with `g` `G` first, called
on the seeds at `scratch`, to the polynomials from `oa`. -/
theorem samplePAt_ok {n : String} {g : Bool} {N₀ : Nat} {b : Prog isa} (hb : BatchPOk16 b g) (hN : N₀ + 3 ≤ 256)
    {oa : Ptr} {oz : Nat} {s : State} (h : SHH16 oa oz s) :
    WP isa (Encaps.samplePAt n b N₀ oa (sc oz)) s (SHPostP16 g N₀ oa oz s) := by
  have hd : 8 * b.depth ≤ 24 := by
    rw [← x86_64Depth_noSp hb.nosp]; exact hb.xd
  refine WP.seq (WP.mono (spGlue_ok hN oa oz h.rA h.offA h.offZ s) fun s1 ⟨⟨hv, hm⟩, k, h9⟩ => ?_)
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  refine WP.seq (WP.call (hb.ok N₀ hN) hb.nosp (by omega_using [hd]) ⟨s4_16Pre h.toS4H16 hv k, by
      rw [State.withRegions_gpr, ce_gpr' s1 (by decide : Reg.r9 ≠ .rsp)]; exact h9⟩
    (by rw [k.2.1, k.2.2]; exact h.c) (by rw [k.2.2]; exact h.w)
    fun s2 hrd hwr hcs hf _ ⟨s₂, hm₂, hg₂, hpost⟩ => ?_)
  refine WP.mono (and15_ok s2) fun s3 ⟨⟨h15, hm3'⟩, k3⟩ => ?_
  have hsd : ∀ j < 3, seed4 s1.callEntry.mem (pa s (sc 0)) j = seed4 s.mem (pa s (sc 0)) j := by
    intro j hj
    unfold seed4
    rw [ce_bytesAt s1 (n := 34) (by decide) (by
      rw [hsp]; exact h.kS.sub_right (Offset.sub_base _ (by omega_using [hj]))), hm]
  have hps : ∀ n ≤ 64, bytesAt s1.callEntry.mem (pa s (sc oz) + BitVec.ofNat 64 Sample4.oPS) n =
      bytesAt s.mem (pa s (sc oz) + BitVec.ofNat 64 Sample4.oPS) n := fun n hn => by
    rw [ce_bytesAt s1 (n := n) (by omega_using [hn]) (by
      rw [hsp]; exact h.kZ.sub_right (Offset.sub_base _ (by simp only [Sample4.oPS]; omega_using [hn]))), hm]
  simp only [samplePK, SH.Post3, State.withRegions_gpr, State.withRegions_mem,
    ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp), hv.1, hv.2.1, hv.2.2, hm₂] at hpost
  obtain ⟨⟨hax, hres⟩, hpo⟩ := hpost
  rw [hg₂ .rax (by decide), range_all_congr fun j hj =>
    congrArg (fun B => (sampleNTT minIterations B).isSome) (hsd j hj)] at hax
  refine ⟨k3.2.1.trans (hrd.trans k.2.1), k3.2.2.trans (hwr.trans k.2.2), fun r hr h15' => ?_, ?_, ?_,
    fun j hj f hjf => ?_, ?_⟩
  · rw [k3.gpr (by simpa using h15'), hcs r hr, k.gpr (argRegs_cs r hr)]
  · rw [hm3', ← hm, ← hsp]
    exact Frame.below_mono hf (by omega_using [hd]) (by omega_using [])
  · rw [h15, hcs .r15 (by decide), k.gpr (by decide), hax]
  · rw [hm3']; exact hres j hj f (by rw [hsd j hj]; exact hjf)
  · rw [hm3']; exact POut.entry hpo hps

namespace KeyGenH

open KeyGen KeyGen16 VG.Impl.MlKem.X86_64.Top16 VG.Impl.MlKem.X86_64.KeyGenH16

/-- Absorbing whole blocks of `E` from the state before block `t`. -/
theorem habs_take (E : List Byte) (t : Nat) :
    ∀ n, 136 * (t + n) ≤ E.length →
      SH.habs (HSponge.hstate E t) (fun j => (E.drop (136 * (t + j))).take 136) n = HSponge.hstate E (t + n)
  | 0, _ => rfl
  | n + 1, h => by
    show Spec.Sha3.keccakF (Proof.Sha3.xorAt (SH.habs _ _ n) 0 _) = _
    rw [habs_take E t n (by omega_using [h]), ← Nat.add_assoc]
    exact HSponge.hstate_full (by omega_using [h])

/-- The first `i` rows of `ek`. -/
theorem ekK_take (L : Kem) (σ : State) {i : Nat} (hi : i ≤ L.k) :
    (ekK L σ).take (384 * i) = KPke.catK (tRow L σ) i := by
  obtain hl : ∀ j, (tRow L σ j).length = 384 := fun _ => encode12_length _
  obtain ⟨m, hm⟩ : ∃ m, L.p.k = i + m := ⟨L.k - i, (Nat.add_sub_cancel' hi).symm⟩
  obtain e3 : KPke.catK (tRow L σ) L.p.k = KPke.catK (tRow L σ) i ++
      ((List.range m).map (i + ·)).flatMap (tRow L σ) := by
    rw [hm, KPke.catK_eq, KPke.catK_eq, List.range_add, List.flatMap_append]
  obtain hli : (KPke.catK (tRow L σ) i).length = 384 * i := KPke.catK_length hl i
  show (KPke.ekPKE L.p (aHat (rhoK L σ)) (kgD σ)).take (384 * i) = _
  rw [KPke.ekPKE, show (fun j => encode12 (KPke.kgT L.p (aHat (rhoK L σ)) (kgD σ) j)) = tRow L σ from rfl, e3,
    List.append_assoc, List.take_left' hli]

theorem pa_add (s : State) (r : Reg) (o d : Nat) : pa s (r, o) + BitVec.ofNat 64 d = pa s (r, o + d) := by
  simp only [pa]; rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem ekK_length {L : Kem} (σ : State) : (ekK L σ).length = L.ekLen := KPke.ekPKE_length _ _

/-- The rows of `ek` fit in it. -/
theorem ekLen_le {L : Kem} {i : Nat} (hi : i ≤ L.k) : 384 * i ≤ L.ekLen :=
  Nat.le_trans (Nat.mul_le_mul_left _ hi) (Nat.le_add_right _ _)

section
variable {K : Kem16} {V : KgRep} {M : KMul} (W : KgWfB K.L) {σ : State} (hp : (keyGenK K.L).pre σ)
  {i e₁ : Nat} {f : HFrag} {a : Ptr} (F : FragWf K i e₁ f a)
include W hp F

/-- The blocks of `ek` that a fragment absorbs, to `HB`. -/
theorem cp_ok {s : State} (h : KH K V σ i e₁ f.d s) :
    WP isa (copy (sc (Encaps16.oHB K)) (.r12, 136 * f.d) (136 * f.m)) s
      fun s' => KH K V σ i e₁ f.d s' ∧ (allOk K.L.k (rhoK K.L σ) e₁ →
        bytesAt s'.mem (pa s' (hbP K)) (136 * f.m) = ((ekK K.L σ).drop (136 * f.d)).take (136 * f.m)) := by
  have hd := F.hd
  obtain hc := F.cp
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hcc, hk⟩ := hc
  obtain ⟨hkc, hr⟩ := keepAll_spec hk
  obtain L₀ := h.kc.lay W hp
  refine WP.mono (copy_okL L₀ (show Reg.r12 ≠ .rdi by decide) hcc) fun s' ⟨hP, hb'⟩ =>
    ⟨h.keep W hp hP.b (hP.cs .r15 (by decide)) hkc (fun r hr' => hr r (List.mem_append_left _ hr'))
      (hr (hsP K, 200) (List.mem_append_right _ (List.mem_singleton_self _))), fun ho => ?_⟩
  rw [hP.pa rbx_cs, hb']
  obtain hcat : bytesAt s.mem (pa s (.r12, 0)) (384 * i) = KPke.catK (tRow K.L σ) i :=
    bytesAt_catK s.mem s .r12 0 384 _ i fun j hj => by rw [Nat.zero_add]; exact (h.ok ho).1 j hj
  rw [← ekK_take K.L σ F.hi] at hcat
  have := bytesAt_slice s.mem (pa s (.r12, 0)) (k := 136 * f.d) (c := 136 * f.m) (len := 384 * i)
    (by omega_using [hd])
  rw [hcat, List.drop_take, List.take_take, Nat.min_eq_left (by omega_using [hd]), pa_add, Nat.zero_add] at this
  exact this.symm

omit W hp F in
/-- While the seeds of a fragment are written. -/
structure SI (K : Kem16) (V : KgRep) (σ : State) (i e₁ : Nat) (f : HFrag) (J : Nat) (s : State) : Prop where
  kh : KH K V σ i e₁ f.d s
  sd : SeedsIs (rhoK K.L σ) K.L.k f.e J s
  hb : allOk K.L.k (rhoK K.L σ) e₁ →
    bytesAt s.mem (pa s (hbP K)) (136 * f.m) = ((ekK K.L σ).drop (136 * f.d)).take (136 * f.m)

omit hp in
/-- The entries of a fragment's seeds, whose row may be the one after the last. -/
theorem frag_ij {J : Nat} (hJ : J < 4) : f.e + J < 256 ∧ (f.e + J) / K.L.k < 5 ∧ (f.e + J) % K.L.k < 4 := by
  have hk := W.k
  have h16 : K.L.k * K.L.k ≤ 16 := Nat.mul_le_mul hk.2 hk.2
  obtain ⟨_, _, he⟩ := F.he
  have hm := Nat.mod_lt (f.e + J) hk.1
  have hd : (f.e + J) / K.L.k ≤ K.L.k :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ hJ) _) he)
  exact ⟨by omega_using [hJ, h16, he], by omega_using [hd, hk], by omega_using [hm, hk]⟩

theorem seedI_ok {J : Nat} (hJ : J < 4) {s : State} (h : SI K V σ i e₁ f J s) :
    WP isa (seedE K f.e J) s (SI K V σ i e₁ f (J + 1)) := by
  obtain hsd := F.sd J hJ
  simp only [Bool.and_eq_true] at hsd
  obtain ⟨hs, hk⟩ := hsd
  obtain ⟨hkc, hr⟩ := keepAll_spec hk
  obtain L₀ := h.kh.kc.lay W hp
  refine WP.mono (seed_step L₀ (kgB_bases K.L) (frag_ij W F hJ).1 hs h.sd) fun s' ⟨hP, hS⟩ =>
    ⟨h.kh.keep W hp hP.b (hP.cs .r15 (by decide)) hkc (fun r hr' => hr r (List.mem_append_left _ hr'))
      (hr (hsP K, 200) (List.mem_append_right _ (List.mem_cons_self ..))), hS, fun ho => ?_⟩
  rw [L₀.keepBytes hP.b (hr (hbP K, 136 * f.m) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))]
  exact h.hb ho

omit W hp F in
/-- After a fragment's sampling to `a`: the entries of `Â` before it in their
place, its own at `a`, and its blocks of `ek` absorbed. -/
structure SM (K : Kem16) (V : KgRep) (σ : State) (i : Nat) (f : HFrag) (a : Ptr) (s : State) : Prop where
  ks : KS K V σ i s
  r15 : s.gpr .r15 = if allOk K.L.k (rhoK K.L σ) (f.e + 3) then 1 else 0
  mat : ∀ e' < f.e, ∀ g, sampleNTT minIterations (matSeed (rhoK K.L σ) (e' / K.L.k) (e' % K.L.k)) = some g →
    PolyIsW 16 s.mem (pa s (kP K e')) g
  new : ∀ t < 3, ∀ g, sampleNTT minIterations (matSeed (rhoK K.L σ) ((f.e + t) / K.L.k) ((f.e + t) % K.L.k)) = some g →
    PolyIsW 16 s.mem (pa s (a.1, a.2 + 512 * t)) g
  ok : allOk K.L.k (rhoK K.L σ) (f.e + 3) → (∀ j < i, bytesAt s.mem (pa s (ekP j)) 384 = tRow K.L σ j) ∧
    stateAt s.mem (pa s (hsP K)) = HSponge.hstate (ekK K.L σ) (f.d + f.m)

omit W hp F in
/-- Sampled to their place, the entries are the next ones of `Â`. -/
theorem SM.kh {s : State} (h : SM K V σ i f (kP K f.e) s) : KH K V σ i (f.e + 3) (f.d + f.m) s :=
  KH.of h.ks ⟨r13_bases, h.r15, fun e' he' g hg => by
    rcases (by omega_using [] : e' < f.e ∨ f.e ≤ e') with hl | hl
    · exact h.mat e' hl g hg
    · have := h.new (e' - f.e) (by omega_using [he', hl]) g (by rw [Nat.add_sub_cancel' hl]; exact hg)
      rwa [show K.L.dkLen + 512 * f.e + 512 * (e' - f.e) = K.L.dkLen + 512 * e' by omega_using [hl]] at this⟩ h.ok

/-- The sampling of a fragment: entries `f.e` to `f.e + 2` of `Â`, and the
blocks of `ek` absorbed. -/
theorem sm_ok (v : Sample4Impl) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    {s : State} (h : SI K V σ i e₁ f 4 s) :
    WP isa (Encaps.sampleHAt (v.callee.hashBlocks b f.m).1 (v.callee.hashBlocks b f.m).2 a (sc K.oW)) s
      (SM K V σ i f a) := by
  have hd := F.hd
  have hm3 := F.hm
  obtain ⟨he, he', _⟩ := F.he
  obtain hsm := F.sm
  simp only [Bool.and_eq_true] at hsm
  obtain ⟨hkc, hr⟩ := keepAll_spec hsm.2
  obtain L₅ := h.kh.kc.lay W hp
  obtain hE : 136 * (f.d + f.m) ≤ (ekK K.L σ).length := by
    rw [ekK_length]; exact Nat.le_trans hd (ekLen_le F.hi)
  refine WP.mono (sampleHAtM16_ok (hashBlocks_batch v (v.batchHM16 b hb) hm3) hm3 (SHH16.of L₅ hsm.1)) fun s₆ h₆ => ?_
  refine ⟨h.kh.ks.keep W hp (Nat.le_refl _) h₆.b hkc fun r hr' =>
    hr r (List.mem_append_left _ (List.mem_append_left _ hr')), ?_, fun e' he'' g hg => ?_, fun t ht g hg => ?_, fun ho => ?_⟩
  · rw [h₆.r15, all3_16, range_all_congr fun k hk => congrArg (fun B => (sampleNTT minIterations B).isSome)
      (seed4_eq h.sd (k := k) (by omega_using [hk])), and_acc h.kh.mat.r15]
    exact ite_congr (propext ⟨fun ⟨a, b⟩ => EkF.allOk_add3.2 ⟨fun e' h' => a e' (by omega_using [he, h']), b⟩,
      fun a => ⟨fun e' h' => a e' (by omega_using [he', h']), (EkF.allOk_add3.1 a).2⟩⟩) (fun _ => rfl) (fun _ => rfl)
  · exact L₅.keepPoly16 h₆.b (hr (kP K e', 512) (List.mem_append_right _ (List.mem_map.2 ⟨e', List.mem_range.2 he'', rfl⟩)))
      (h.kh.mat.mat e' (by omega_using [he, he'']) g hg)
  · have := h₆.res t ht g (by rw [seed4_eq h.sd (by omega_using [ht])]; exact hg)
    rw [h₆.b.pa (p := (a.1, a.2 + 512 * t)) (show a.1 ∈ bases from rA_of hsm.1)]
    rwa [poly4W, pBytes_true, pa_add] at this
  · have ho' : allOk K.L.k (rhoK K.L σ) e₁ := fun e' h' => ho e' (by omega_using [h', he'])
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [L₅.keepBytes h₆.b (hr (ekP j, 384) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))]
      exact (h.kh.ok ho').1 j hj
    · have eHS : ∀ t : State, pa t (hsP K) = pa t (sc K.oW) + BitVec.ofNat 64 Sample4.oHS := fun t => by
        rw [pa_off]; rfl
      obtain e0 := (h.kh.ok ho').2
      rw [eHS] at e0
      rw [h₆.b.pa rbx_bases, eHS, h₆.hs, e0, EkF.habs_congr _ f.m
        (g := fun j => ((ekK K.L σ).drop (136 * (f.d + j))).take 136) fun j hj => ?_,
        habs_take _ _ _ hE]
      obtain hb := h.hb ho'
      have := bytesAt_slice s.mem (pa s (hbP K)) (k := 136 * j) (c := 136) (len := 136 * f.m) (by omega_using [hj])
      rw [hb, List.drop_take, List.take_take, Nat.min_eq_left (by omega_using [hj]), List.drop_drop, pa_off,
        show Encaps16.oHB K + 136 * j = K.oW + (Sample4.oHB + 136 * j) by simp only [Encaps16.oHB]; omega_using [],
        ← pa_off, show 136 * f.d + 136 * j = 136 * (f.d + j) by omega_using []] at this
      exact this.symm

/-- A fragment: entries `f.e` to `f.e + 2` of `Â`, sampled to `a`, and the
blocks of `ek`, which the rows before it wrote, absorbed. -/
theorem fragTo_ok (v : Sample4Impl) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    {s : State} (h : KH K V σ i e₁ f.d s) : WP isa (fragTo K v.callee b f a) s (SM K V σ i f a) := by
  unfold fragTo
  refine WP.seq (WP.mono (cp_ok W hp F h) fun s₁ ⟨h₁, hb₁⟩ => ?_)
  obtain i₁ : SI K V σ i e₁ f 0 s₁ := ⟨h₁, ⟨h₁.sb, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hb₁⟩
  refine WP.seq (WP.mono (seedI_ok W hp F (J := 0) (by decide) i₁) fun s₂ i₂ => ?_)
  refine WP.seq (WP.mono (seedI_ok W hp F (J := 1) (by decide) i₂) fun s₃ i₃ => ?_)
  refine WP.seq (WP.mono (seedI_ok W hp F (J := 2) (by decide) i₃) fun s₄ i₄ => ?_)
  refine WP.seq (WP.mono (seedI_ok W hp F (J := 3) (by decide) i₄) fun s₅ i₅ => ?_)
  exact sm_ok W hp F v hb i₅

end

section
variable {K : Kem16} {V : KgRep} (W : KgWfB K.L) {σ : State} (hp : (keyGenK K.L).pre σ) {i e₁ : Nat} {f : HFrag}
include W hp

/-- A fragment sampled to its place. -/
theorem frag_ok (F : FragWf K i e₁ f (kP K f.e)) (v : Sample4Impl) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    {s : State} (h : KH K V σ i e₁ f.d s) : WP isa (frag K v.callee b f) s (KH K V σ i (f.e + 3) (f.d + f.m)) :=
  WP.mono (fragTo_ok W hp F v hb h) fun _ h => h.kh

/-- The three entries of a fragment copied to their place. -/
theorem fragY_ok (F : FragCWf K i e₁ f) {s : State} (h : SM K V σ i f (sc K.oA) s) :
    WP isa (copyY (kP K f.e) (sc K.oA) 1536) s (KH K V σ i (f.e + 3) (f.d + f.m)) := by
  obtain hc := F.cy
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hkc, hr⟩ := keepAll_spec hc.2
  obtain L₀ := h.ks.kc.lay W hp
  refine WP.mono (copyY_okL L₀ (show Reg.rbx ≠ .rdi by decide) hc.1) fun s' ⟨hP, hb⟩ => SM.kh ⟨h.ks.keep W hp (Nat.le_refl _) hP.b hkc fun r hr' =>
    hr r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr'))), ?_, fun e' he' g hg => ?_, fun t ht g hg => ?_, fun ho => ⟨fun j hj => ?_, ?_⟩⟩
  · rw [hP.cs .r15 (by decide)]; exact h.r15
  · exact L₀.keepPoly16 hP.b (hr (kP K e', 512) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨e', List.mem_range.2 he', rfl⟩)))) (h.mat e' he' g hg)
  · obtain hb' : bytesAt s'.mem (pa s (kP K f.e) + BitVec.ofNat 64 (512 * t)) 512 =
        bytesAt s.mem (pa s (sc K.oA) + BitVec.ofNat 64 (512 * t)) 512 := by
      rw [← bytesAt_slice s'.mem _ (show 512 * t + 512 ≤ 1536 by omega_using [ht]), hb,
        bytesAt_slice s.mem _ (show 512 * t + 512 ≤ 1536 by omega_using [ht])]
    obtain n := h.new t ht g hg
    rw [hP.pa (p := ((kP K f.e).1, (kP K f.e).2 + 512 * t)) r13_cs, ← pa_add]
    rw [← pa_add] at n
    exact polyIsW16_moved hb' n
  · rw [L₀.keepBytes hP.b (hr (ekP j, 384) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))))]
    exact (h.ok ho).1 j hj
  · rw [EkF.stateAt_keep L₀ hP.b (hr (hsP K, 200) (List.mem_append_right _ (List.mem_singleton_self _)))]
    exact (h.ok ho).2

/-- A fragment sampled to `scratch`, and copied to its place. -/
theorem fragCopy_ok (F : FragCWf K i e₁ f) (v : Sample4Impl) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    {s : State} (h : KH K V σ i e₁ f.d s) : WP isa (fragCopy K v.callee b f) s (KH K V σ i (f.e + 3) (f.d + f.m)) :=
  WP.seq (WP.mono (fragTo_ok W hp F.toFragWf v hb h) fun _ h => fragY_ok W hp F h)

end

/-- An entry of `Â` among the first `e`, once they all succeeded. -/
theorem aHat_part {k : Nat} {ρ : List Byte} {e : Nat} (h : allOk k ρ e) {e' : Nat} (he : e' < e) :
    sampleNTT minIterations (matSeed ρ (e' / k) (e' % k)) = some (aHat ρ (e' / k) (e' % k)) := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (h e' he)
  rw [aHat, hf]; rfl

theorem r15_ok {k : Nat} {ρ : List Byte} {e : Nat} {r : BitVec 64} (h : r = if allOk k ρ e then 1 else 0)
    (hne : r.setWidth 32 ≠ 0) : allOk k ρ e := by
  by_contra ho
  rw [ifn ho] at h
  exact hne (by rw [h]; rfl)

theorem r15_no {k : Nat} {ρ : List Byte} {e : Nat} {r : BitVec 64} (h : r = if allOk k ρ e then 1 else 0)
    (he : r.setWidth 32 = 0) : ¬ allOk k ρ e := by
  intro ho
  rw [ifp ho] at h
  rw [h] at he
  exact absurd he (by decide)

/-- With an entry failed, the rows are not needed. -/
theorem KH.skip {K : Kem16} {V : KgRep} {σ s : State} {i e h : Nat} (H : KH K V σ i e h s) (ho : ¬ allOk K.L.k (rhoK K.L σ) e) :
    KH K V σ (i + 1) e h s :=
  ⟨H.kc, H.rho, H.sb, H.sh, fun j hj hij => H.eh j hj (by omega_using [hij]), H.dk, H.mat, fun h' => absurd h' ho⟩

/-- Entry `(i, j)` of `Â`, sampled with the first `e`. -/
theorem KH.entry {K : Kem16} {V : KgRep} {σ s : State} {i' i e h : Nat} (H : KH K V σ i' e h s)
    (ho : allOk K.L.k (rhoK K.L σ) e) (he : K.L.k * i + K.L.k ≤ e) {j : Nat} (hj : j < K.L.k) :
    PolyIsW 16 s.mem (pa s (kP K (K.L.k * i)) + BitVec.ofNat 64 (32 * 16 * j)) (aHat (rhoK K.L σ) i j) := by
  obtain ⟨e1, e2⟩ := divmod_ij (i := i) hj
  have := H.mat.mat (K.L.k * i + j) (by omega_using [he, hj]) _ (aHat_part ho (by omega_using [he, hj]))
  rwa [e1, e2, show K.L.dkLen + 512 * (K.L.k * i + j) = K.L.dkLen + 512 * (K.L.k * i) + 512 * j by omega_using [], ← pa_add,
    ← show 32 * 16 * j = 512 * j by omega_using []] at this

section
variable {K : Kem16} {V : KgRep} {M : KMul} (W : KgWfB K.L) {σ : State} (hp : (keyGenK K.L).pre σ)
  {i e h : Nat} (F : RowWf K i e)
include W hp F

/-- Row `i` of `t̂`, encoded to `ek`. -/
theorem row_ok (hK : KgRowsOk V K.L M) {s : State} (H : KH K V σ i e h s)
    (ho : allOk K.L.k (rhoK K.L σ) e) : WP isa (rowAt K M i) s (KH K V σ (i + 1) e h) := by
  have hi := F.hi
  obtain hc := F.rw
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hkc, hr⟩ := keepAll_spec hc.2
  obtain L₀ := H.kc.lay W hp
  obtain hA : ∀ j < K.L.k, PolyIsW 16 s.mem (pa s (kP K (K.L.k * i)) + BitVec.ofNat 64 (32 * 16 * j)) (aHat (rhoK K.L σ) i j) :=
    fun j hj => H.entry ho F.he hj
  obtain redA : VecReducedW 16 s.mem (pa s (kP K (K.L.k * i))) K.L.k := fun j hj => (hA j hj).1
  obtain eS : ∀ j < K.L.k, V.S s.mem (pa s (sc K.oSH) + BitVec.ofNat 64 (1024 * j)) (KPke.kgS K.L.p (kgD σ) j) := fun j hj => by
    rw [pa_off]; exact H.sh j hj
  unfold rowAt
  refine WP.mono (kgRowAt_okL hK L₀ r13_na rbx_na rbx_na rbx_na hc.1 redA ⟨_, eS⟩ ⟨_, H.eh i hi (Nat.le_refl _)⟩)
    fun s' ⟨hP, hb⟩ => ?_
  refine H.keepG W hp (Nat.le_succ _) hP.b (hP.cs .r15 (by decide)) hkc (fun r hr' => hr r (List.mem_append_left _ hr'))
    (fun _ j hj hj' => ?_) (hr (hsP K, 200) (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain rfl : j = i := by omega_using [hj, hj']
  rw [hP.pa r12_cs, hb _ _ eS (H.eh j hi (Nat.le_refl _))]
  obtain eA : vecAtW 16 s.mem (pa s (kP K (K.L.k * j))) K.L.k = (List.range K.L.k).map (aHat (rhoK K.L σ) j) := by
    simp only [vecAtW]
    exact List.map_congr_left fun t ht => (hA t (List.mem_range.mp ht)).2
  rw [eA, KPke.dot_eq_dotK, tRow, KPke.kgT]

/-- Row `i`, if every `SampleNTT` so far succeeded. -/
theorem rowIf_ok (hK : KgRowsOk V K.L M) {s : State} (H : KH K V σ i e h s) :
    WP isa (ifOk (rowAt K M i)) s (KH K V σ (i + 1) e h) := by
  obtain hf := F.flg
  simp only [Bool.and_eq_true] at hf
  obtain ⟨hkc, hr⟩ := keepAll_spec hf.1
  refine ifOk_ok (fun s₁ hP hne => ?_) fun s₁ hP he => ?_
  · exact row_ok W hp F hK (H.keep W hp hP.b (hP.cs .r15 (by decide)) hkc hr hf.2)
      (r15_ok H.mat.r15 hne)
  · exact (H.keep W hp hP.b (hP.cs .r15 (by decide)) hkc hr hf.2).skip (r15_no H.mat.r15 he)

end

theorem stateAt_of_bytes {m m' : Mem} {p q : Addr} (h : bytesAt m p 200 = bytesAt m' q 200) :
    stateAt m p = stateAt m' q :=
  Proof.Sha3.ext_bytes fun i hi => by
    rw [Proof.Sha3.byteOf_stateAt _ _ hi, Proof.Sha3.byteOf_stateAt _ _ hi]
    have := congrArg (fun l => l[i]?) h
    simpa [bytesAt, List.getElem?_map, List.getElem?_range hi] using this

/-- What the tail writes: `ρ` to `ek`, `ek` to `dk`, the sponge's state,
`H(ek)` and `z`. -/
abbrev tailWs (L : Kem) : List (Ptr × Nat) :=
  [((.r12, 384 * L.k), 32)] ++ ([((.r13, 384 * L.k), L.ekLen)] ++ ([(sc 0, 200)] ++ (finW₃ L ++ finW₄ L)))

section
variable {K : Kem16} {V : KgRep} {M : KMul} (W : KgWfB K.L) {σ : State} (hp : (keyGenK K.L).pre σ)
  {hd : Nat} (T : TailWf K hd)
include W hp T

/-- `ρ` to `ek`, `ek` to `dk`, `H(ek)` from the sponge's state, and `z`,
writing `tailWs`. -/
theorem tail_okP {kc : Impl.Sha3.X86_64.Stream.Callee} (P : Proof.Sha3.X86_64.Permutation) (hP : P.callee = kc)
    {e : Nat} {s : State} (h : KH K V σ K.L.k e hd s) (ho : allOk K.L.k (rhoK K.L σ) e) :
    WP isa (tail K kc hd) s fun s' => KFin K.L σ s' ∧ PPost s s' (tailWs K.L) := by
  subst hP
  have hle := T.le
  obtain L₀ := h.kc.lay W hp
  obtain hE : (ekK K.L σ).length = K.L.ekLen := ekK_length σ
  obtain rows : bytesAt s.mem (pa s (.r12, 0)) (384 * K.L.k) =
      KPke.catK (fun i => encode12 (KPke.kgT K.L.p (aHat (rhoK K.L σ)) (kgD σ) i)) K.L.k :=
    bytesAt_catK s.mem s .r12 0 384 _ K.L.k fun j hj => by
      rw [Nat.zero_add]; exact (h.ok ho).1 j hj
  obtain hs0 : stateAt s.mem (pa s (hsP K)) = HSponge.hstate (ekK K.L σ) hd := (h.ok ho).2
  obtain h15 : s.gpr .r15 = 1 := by rw [h.mat.r15, ifp ho]
  have tS := T.tS
  simp only [Bool.and_eq_true] at tS
  have tC := T.tC
  simp only [Bool.and_eq_true] at tC
  obtain ⟨tCK, tCr⟩ := keepAll_spec tC.2
  obtain ⟨hrate, hk, hps, hsq, hna, hocs⟩ := hashChk_spec T.tH
  unfold tail
  -- `ρ` to `ek`.
  refine WP.seq (WP.mono (copy_okL L₀ (dst := (.r12, 384 * K.L.k)) (src := sc oG) (n := 32) (by decide) W.f₁)
    fun s₁ ⟨hP₁, hb₁⟩ => ?_)
  obtain k₁ := h.kc.step W hp hP₁.b W.f₁K
  obtain L₁ := k₁.lay W hp
  obtain hek₁ : bytesAt s₁.mem (pa s₁ (.r12, 0)) K.L.ekLen = ekK K.L σ := by
    rw [Kem.ekLen, Params.ekLen, bytesAt_split, show 0 + 384 * K.L.p.k = 384 * K.L.k from Nat.zero_add _,
      hP₁.pa (p := (.r12, 384 * K.L.k)) r12_cs, hb₁, h.rho, ekK, KPke.ekPKE, L₀.keepBytes hP₁.b W.f₁E]
    exact congrArg (· ++ _) rows
  obtain hs₁ : stateAt s₁.mem (pa s₁ (hsP K)) = HSponge.hstate (ekK K.L σ) hd := by
    rw [EkF.stateAt_keep L₀ hP₁.b tS.1]; exact hs0
  -- `ek` to `dk`.
  refine WP.seq (WP.mono (copy_okL L₁ (dst := (.r13, 384 * K.L.k)) (src := (.r12, 0)) (n := K.L.ekLen) (by decide) W.f₂)
    fun s₂ ⟨hP₂, hb₂⟩ => ?_)
  obtain k₂ := k₁.step W hp hP₂.b W.f₂K
  obtain L₂ := k₂.lay W hp
  rw [hek₁] at hb₂
  obtain hek₂ : bytesAt s₂.mem (pa s₂ (.r12, 0)) K.L.ekLen = ekK K.L σ := by
    rw [L₁.keepBytes hP₂.b W.f₂E]; exact hek₁
  obtain hs₂ : stateAt s₂.mem (pa s₂ (hsP K)) = HSponge.hstate (ekK K.L σ) hd := by
    rw [EkF.stateAt_keep L₁ hP₂.b tS.2]; exact hs₁
  -- the sponge's state to the sponge functions' state
  refine WP.seq (WP.mono (copy_okL L₂ (dst := sc 0) (src := hsP K) (n := 200) (show Reg.rbx ≠ .rdi by decide) tC.1) fun s₃ ⟨hP₃, hb₃⟩ => ?_)
  obtain k₃ := k₂.step W hp hP₃.b tCK
  obtain L₃ := k₃.lay W hp
  obtain hR₃ : Spec.Sha3.Repr s₃.mem (pa s₃ (sc 0)) 136 ((ekK K.L σ).take (136 * hd)) := by
    show stateAt _ _ = _
    rw [hP₃.pa rbx_cs, stateAt_of_bytes hb₃, hs₂, HSponge.hstate, ite_eq_left (by rw [hE]; exact hle)]
    rfl
  obtain ek₃ : bytesAt s₃.mem (pa s₃ (.r12, 0)) K.L.ekLen = ekK K.L σ := by
    rw [L₂.keepBytes hP₃.b (tCr ((.r12, 0), K.L.ekLen) (by simp))]; exact hek₂
  -- the rest of `ek`, the padding and the squeeze
  refine WP.seq (WP.mono (absAllWith_ok P (kgB_bases K.L) hrate [((.r12, 136 * hd), K.L.ekLen - 136 * hd)] L₃ 0 _ hps (by decide)
    (by rw [List.length_take, hE, Nat.min_eq_left hle, Nat.mul_mod_right]) hR₃) fun s₄ ⟨hP₄, hR₄⟩ => ?_)
  obtain epc : (ekK K.L σ).take (136 * hd) ++ pieces s₃ [((.r12, 136 * hd), K.L.ekLen - 136 * hd)] = ekK K.L σ := by
    have := bytesAt_slice s₃.mem (pa s₃ (.r12, 0)) (k := 136 * hd) (c := K.L.ekLen - 136 * hd) (len := K.L.ekLen)
      (by omega_using [hle])
    rw [ek₃, pa_add, Nat.zero_add] at this
    simp only [pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← this,
      List.take_of_length_le (show (List.drop (136 * hd) (ekK K.L σ)).length ≤ K.L.ekLen - 136 * hd by
        rw [List.length_drop, hE]),
      List.take_append_drop]
  rw [epc] at hR₄
  obtain hpos : (K.L.ekLen - 136 * hd) % 136 < 136 := Nat.mod_lt _ (by decide)
  obtain L₄ := L₃.post hP₄.b (kgB_bases K.L)
  refine WP.seq (WP.mono (kpadWith_ok P (show 6 < 256 by decide) (KPadH.of L₄ hk hrate hpos))
    fun s₅ ⟨hP₅, hS₅⟩ => ?_)
  have hP₅' : PPost s₄ s₅ [(sc 0, 200), (sc 200, 640)] := hP₅
  obtain L₅ := L₄.post hP₅.b (kgB_bases K.L)
  obtain e4 : pa s₄ (sc 0) = pa s₃ (sc 0) := hP₄.pa (by decide)
  obtain hS := hS₅ (ekK K.L σ) (by rw [e4]; exact hR₄) (by rw [hE]; omega_using [hle])
  refine WP.seq (WP.mono (ksqzWith_ok P hna (KSqzH.of L₅ hsq hrate)) fun s₆ ⟨hP₆, ho₆⟩ => ?_)
  have hP₆' : PPost s₅ s₆ [(sc 0, 200), ((.r13, 384 * K.L.k + K.L.ekLen), 32), (sc 200, 640)] := hP₆
  obtain hP₃₆ : PPost s₃ s₆ (finW₃ K.L) :=
    PPost.trans (PPost.trans hP₄ hP₅' (by decide)
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h <;> simp [h])
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h <;> simp [h]))
      hP₆' (cs3 (by decide) hocs (by decide)) (fun w hw => hw) sub_acb
  obtain k₆ := k₃.step W hp hP₃₆.b W.f₃K
  obtain L₆ := k₆.lay W hp
  obtain e5 : pa s₅ (sc 0) = pa s₄ (sc 0) := hP₅.pa (by decide)
  obtain hH : bytesAt s₆.mem (pa s₃ (.r13, 384 * K.L.k + K.L.ekLen)) 32 = H (ekK K.L σ) := by
    rw [← hP₄.pa hocs, ← hP₅.pa hocs, ho₆, e5, hS, sha3Suffix6, H_eq]
  -- `z`
  refine WP.mono (copy_okL L₆ (dst := (.r13, 384 * K.L.k + K.L.ekLen + 32)) (src := (.r14, 32)) (n := 32) (by decide)
    W.f₄) fun s₇ ⟨hP₇, hb₇⟩ => ?_
  obtain k₇ := k₆.step W hp hP₇.b W.f₄K
  rw [k₆.z] at hb₇
  refine ⟨⟨k₇, ?_, ?_, ?_⟩, PPost.app hP₁ (PPost.app hP₂ (PPost.app hP₃ (PPost.app hP₃₆ hP₇ (by simp [calleeSaved]))
    (by simp [calleeSaved])) (by simp [calleeSaved])) (by simp [calleeSaved])⟩
  · rw [hP₇.cs .r15 (by decide), hP₃₆.cs .r15 (by decide), hP₃.cs .r15 (by decide), hP₂.cs .r15 (by decide),
      hP₁.cs .r15 (by decide), h15]
  · rw [L₆.keepBytes hP₇.b W.f₄E, L₃.keepBytes hP₃₆.b W.f₃E]; exact ek₃
  · have dS := W.dkS
    have dE := W.dkE
    obtain hP' := PPost.app hP₃₆ hP₇ (by simp [calleeSaved])
    rw [show K.L.dkLen = 384 * K.L.k + K.L.ekLen + 32 + 32 by
        simp only [Kem.k, Kem.dkLen, Kem.ekLen, Params.dkLen, Params.ekLen]; omega_using [],
      bytesAt_split, bytesAt_split, bytesAt_split, Nat.zero_add, Nat.zero_add, Nat.zero_add]
    rw [hP₇.pa (p := (.r13, 384 * K.L.k + K.L.ekLen + 32)) r13_cs, hb₇,
      L₆.keepBytes hP₇.b W.dkH, hP₃₆.pa (p := (.r13, 384 * K.L.k + K.L.ekLen)) r13_cs, hH,
      L₃.keepBytes hP'.b dE, L₂.keepBytes hP₃.b (tCr ((.r13, 384 * K.L.k), K.L.ekLen) (by simp)),
      hP₂.pa (p := (.r13, 384 * K.L.k)) r13_cs, hb₂, dkK]
    rw [L₃.keepBytes hP'.b (keepB_sub dS fun w hw => by
        rcases List.mem_append.1 hw with h | h
        exacts [List.mem_append_left _ (List.mem_append_right _ h), List.mem_append_right _ h]),
      L₂.keepBytes hP₃.b (tCr ((.r13, 0), 384 * K.L.k) (by simp)),
      L₁.keepBytes hP₂.b (keepB_sub dS fun w hw =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw))),
      L₀.keepBytes hP₁.b (keepB_sub dS fun w hw =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw)))]
    rw [h.dk]

theorem tail_ok {kc : Impl.Sha3.X86_64.Stream.Callee} (P : Proof.Sha3.X86_64.Permutation) (hP : P.callee = kc)
    {e : Nat} {s : State} (h : KH K V σ K.L.k e hd s) (ho : allOk K.L.k (rhoK K.L σ) e) :
    WP isa (tail K kc hd) s (KFin K.L σ) :=
  WP.mono (tail_okP W hp T P hP h ho) fun _ h => h.1

end

section
variable {K : Kem16} {V : KgRep} {M : KMul} (W : KgWfB K.L) {σ : State} (hp : (keyGenK K.L).pre σ)
include W hp

/-- `vg_mlkem*_kpke_keygen_ntt`: `ŝ`, `ê` and `dk_PKE`; before row 0 of `t̂`. -/
theorem nttP_ok {e : Nat} (N : NttWf K e) (hK : KgRowsOk V K.L M) {s : State} (h : KP K e σ s) :
    WP isa (nttAt K M) s (KH K V σ 0 e 0) := by
  have hc := N
  simp only [NttWf, Bool.and_eq_true] at hc
  obtain ⟨hkc, hr⟩ := keepAll_spec hc.2
  obtain L₀ := h.kc.lay W hp
  have se := h.se
  obtain red : VecReducedW 16 s.mem (pa s (sc K.oR)) (2 * K.L.k) := fun N hN => by
    rw [sc_w16]; exact (se N hN).1
  refine WP.mono (kgNttAt_okL hK L₀ rbx_na rbx_na rbx_na rbx_na hc.1 red) fun s' ⟨hP, hS, hE, hD⟩ => ?_
  obtain eS : (vecAtW 16 s.mem (pa s (sc K.oR)) K.L.k).map ntt = (List.range K.L.k).map (KPke.kgS K.L.p (kgD σ)) := by
    simp only [vecAtW, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    simp only [Function.comp, KPke.kgS]
    rw [sc_w16, (se j (by have := List.mem_range.mp hj; omega_using [this])).2]
  rw [eS] at hD
  refine ⟨h.kc.step W hp hP.b hkc, ?_, ?_, fun j hj => ?_, fun j hj _ => ?_, ?_,
    MatB16.keepAll W hp h.kc h.mat hP.b (hP.cs .r15 (by decide)) fun r hr' =>
      hr r (List.mem_append_left _ (List.mem_append_right _ hr')),
    fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩⟩
  · rw [L₀.keepBytes hP.b (hr (sc oG, 32) (by simp))]; exact h.rho
  · rw [L₀.keepBytes hP.b (hr (sc oSB, 32) (by simp))]; exact h.sb
  · have := hS j hj
    rw [sc_w16, (se j (by omega_using [hj])).2, pa_off] at this
    rw [hP.pa rbx_cs]; exact this
  · have := hE j hj
    rw [sc_w16, (se (K.L.k + j) (by omega_using [hj])).2, pa_off] at this
    rw [hP.pa rbx_cs, KPke.kgE]; exact this
  · rw [hP.pa r13_cs, hD, KPke.dkPKE, KPke.catK_eq]
    simp only [encodeVec, List.flatMap_map]
  · rw [EkF.stateAt_keep L₀ hP.b (hr (hsP K, 200) (List.mem_append_right _ (List.mem_singleton_self _)))]
    exact h.hs

end

/-! ## ML-KEM-768: row 0, with `PRF₂(σ, 0)` and `PRF₂(σ, 1)` -/

/-- From the noise on, before the transforms: `ρ`, `σ` and the polynomials
of `s ‖ e` from 2 on. -/
structure KM (K : Kem16) (σ s : State) : Prop where
  kc : KC K.L σ s
  rho : bytesAt s.mem (pa s (sc oG)) 32 = rhoK K.L σ
  sig : bytesAt s.mem (pa s sigP) 32 = KPke.kgSigma K.L.p (kgD σ)
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = rhoK K.L σ
  se : ∀ N < 2 * K.L.k, 2 ≤ N → PolyIsW 16 s.mem (pa s (rP K N)) (cbd (KPke.kgSigma K.L.p (kgD σ)) N)

theorem KN.km {K : Kem16} {σ s : State} (h : KN K 0 2 (2 * K.L.k) σ s) : KM K σ s := ⟨h.kc, h.rho, h.sig, h.sb, h.se⟩

/-- After row 0 of `Â`: its entries, and the outputs of `PRF₂(σ, 0)` and
`PRF₂(σ, 1)`; the polynomials of `s ‖ e` below `n0` too; and the sponge's
state zeroed, if `hz`. -/
structure KG (K : Kem16) (σ : State) (n0 : Nat) (hz : Bool) (s : State) : Prop extends KM K σ s where
  se0 : ∀ N < n0, PolyIsW 16 s.mem (pa s (rP K N)) (cbd (KPke.kgSigma K.L.p (kgD σ)) N)
  mat : MatB16 K.L.k (kA K) (rhoK K.L σ) 3 s
  pout : ∀ N < 2, bytesAt s.mem (pa s (poP K N)) 128 = prf 2 (KPke.kgSigma K.L.p (kgD σ)) (BitVec.ofNat 8 N)
  hs : hz = true → stateAt s.mem (pa s (hsP K)) = HSponge.hstate (ekK K.L σ) 0

theorem KG.kp {K : Kem16} {σ s : State} (h : KG K σ 2 true s) : KP K 3 σ s :=
  ⟨h.kc, h.rho, h.sb, fun N hN => by
    rcases (by omega_using [] : N < 2 ∨ 2 ≤ N) with h2 | h2
    exacts [h.se0 N h2, h.se N hN h2], h.mat, h.hs rfl⟩

section
variable {K : Kem16} {V : KgRep} {M : KMul} (W : KgH16Wf K) {σ : State} (hp : (keyGenK K.L).pre σ)
include W hp

theorem KM.keep {s s' : State} (h : KM K σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (hkc : kcChk K.L ws = true) (hk : ∀ r ∈ baseR ++ rR K (2 * K.L.k), keepB (kgB K.L) ws r.1 r.2 = true) : KM K σ s' := by
  obtain L₀ := h.kc.lay W.toKgWfB hp
  refine ⟨h.kc.step W.toKgWfB hp hP hkc, ?_, ?_, ?_, fun N hN h2 => ?_⟩
  · rw [L₀.keepBytes hP (hk (sc oG, 32) (by simp))]; exact h.rho
  · rw [L₀.keepBytes hP (hk (sigP, 32) (by simp))]; exact h.sig
  · rw [L₀.keepBytes hP (hk (sc oSB, 32) (by simp))]; exact h.sb
  · exact L₀.keepPoly16 hP (hk (rP K N, 512) (List.mem_append_right _ (List.mem_map.2 ⟨N, List.mem_range.2 hN, rfl⟩)))
      (h.se N hN h2)

/-- While the seeds of row 0 are written, after `σ`'s copy. -/
structure S0 (K : Kem16) (σ : State) (J : Nat) (s : State) : Prop where
  km : KM K σ s
  r15 : s.gpr .r15 = 1
  sd : SeedsIs (rhoK K.L σ) K.L.k 0 J s
  ps : bytesAt s.mem (pa s (psP K)) 32 = KPke.kgSigma K.L.p (kgD σ)

theorem seed0_ok {J : Nat} (hJ : J < 4) {s : State} (h : S0 K σ J s) :
    WP isa (seedAt J ((0 + J) / K.L.k) ((0 + J) % K.L.k)) s (S0 K σ (J + 1)) := by
  have hsd := W.sd0 J hJ
  simp only [Bool.and_eq_true] at hsd
  obtain ⟨hs, hk⟩ := hsd
  obtain ⟨hkc, hr⟩ := keepAll_spec hk
  obtain L₀ := h.km.kc.lay W.toKgWfB hp
  refine WP.mono (seed_step L₀ (kgB_bases K.L) (by omega_using [hJ]) hs h.sd) fun s' ⟨hP, hS⟩ =>
    ⟨h.km.keep W hp hP.b hkc (fun r hr' => hr r (List.mem_append_left _ hr')), by rw [hP.cs .r15 (by decide)]; exact h.r15,
      hS, ?_⟩
  rw [L₀.keepBytes hP.b (hr (psP K, 32) (List.mem_append_right _ (List.mem_singleton_self _)))]
  exact h.ps

/-- Row 0 of `Â`, and `PRF₂(σ, 0)` and `PRF₂(σ, 1)`. -/
theorem frag0_ok (v : Sample4Impl) {p : Prog isa} (hb : v.callee.batchP16 = some p) {s : State}
    (h : KN K 0 2 (2 * K.L.k) σ s) :
    WP isa (frag0 K v.callee.prfName p) s (KG K σ 0 false) := by
  have k3 := W.k3
  have hc0 := W.c0
  simp only [Bool.and_eq_true] at hc0
  obtain ⟨hkc0, hr0⟩ := keepAll_spec hc0.2
  obtain L₀ := h.kc.lay W.toKgWfB hp
  obtain sd : ∀ J < 4, ∀ t, S0 K σ J t → WP isa (seedAt J ((0 + J) / 3) ((0 + J) % 3)) t (S0 K σ (J + 1)) :=
    fun J hJ t ht => by have := seed0_ok W hp hJ ht; rwa [k3] at this
  unfold frag0
  refine WP.seq (WP.mono (copy_okL L₀ (dst := psP K) (src := sigP) (n := 32) (by decide) hc0.1) fun s₁ ⟨hP₁, hb₁⟩ => ?_)
  obtain i₁ : S0 K σ 0 s₁ := ⟨h.km.keep W hp hP₁.b hkc0 hr0,
    by rw [hP₁.cs .r15 (by decide), h.mat.r15, ifp (show allOk K.L.k (rhoK K.L σ) 0 from fun _ h => absurd h (Nat.not_lt_zero _))],
    ⟨by rw [L₀.keepBytes hP₁.b (hr0 (sc oSB, 32) (by simp))]; exact h.sb, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    by rw [hP₁.pa rbx_cs, hb₁, h.sig]⟩
  obtain s0 := sd 0 (by decide) s₁ i₁
  refine WP.seq (WP.mono s0 fun s₂ i₂ => ?_)
  obtain s1 := sd 1 (by decide) s₂ i₂
  refine WP.seq (WP.mono s1 fun s₃ i₃ => ?_)
  obtain s2 := sd 2 (by decide) s₃ i₃
  refine WP.seq (WP.mono s2 fun s₄ i₄ => ?_)
  obtain s3 := sd 3 (by decide) s₄ i₄
  refine WP.seq (WP.mono s3 fun s₅ i₅ => ?_)
  have hsm := W.sm0
  simp only [Bool.and_eq_true] at hsm
  obtain ⟨hkc, hr⟩ := keepAll_spec hsm.2
  obtain L₅ := i₅.km.kc.lay W.toKgWfB hp
  refine WP.mono (samplePAt_ok (v.batchP16 p hb) (by decide) (SHH16.of L₅ hsm.1)) fun s₆ h₆ => ?_
  obtain km₆ := i₅.km.keep W hp h₆.b hkc hr
  refine ⟨km₆, fun _ h => absurd h (Nat.not_lt_zero _), ?_, fun N hN => ?_, fun h => absurd h (by decide)⟩
  · have m₀ := MatB16.zero K.L.k (oa := kA K) r13_bases (rhoK K.L σ) i₅.r15
    have := EkF16.MatB16.three (K := K) (e := 0) m₀ L₅ h₆.b (fun e' he' => absurd he' (Nat.not_lt_zero _)) ?_ fun t ht f hf => ?_
    · simpa using this
    · rw [h₆.r15, all3_16, range_all_congr fun k hk => congrArg (fun B => (sampleNTT minIterations B).isSome)
        (seed4_eq i₅.sd (k := k) (by omega_using [hk]))]
    · have := h₆.res t ht f (by rw [seed4_eq i₅.sd (by omega_using [ht])]; simpa using hf)
      rwa [poly4W, pBytes_true, pa_add] at this
  · have e := h₆.pout N (by omega_using [hN])
    rw [pa_off, pa_off, i₅.ps, Nat.zero_add] at e
    rw [h₆.b.pa rbx_bases, poP, Nat.add_assoc]; exact e

/-- The sponge's state zeroed. -/
theorem hzG_ok {s : State} (h : KG K σ 0 false s) : WP isa (.block (Encaps16.hzero K)) s (KG K σ 0 true) := by
  have hc := W.hz
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hkc, hr⟩ := keepAll_spec hc.2
  obtain L₀ := h.kc.lay W.toKgWfB hp
  refine WP.mono (EkF16.hzero16_ok L₀ hc.1) fun s' ⟨hP, hz⟩ => ?_
  refine ⟨h.toKM.keep W hp hP.b hkc fun r hr' => hr r (List.mem_append_left _ (List.mem_append_left _ hr')),
    fun _ h => absurd h (Nat.not_lt_zero _),
    MatB16.keepAll W.toKgWfB hp h.kc h.mat hP.b (hP.cs .r15 (by decide)) fun r hr' =>
      hr r (List.mem_append_left _ (List.mem_append_right _ hr')), fun N hN => ?_, fun _ => ?_⟩
  · rw [L₀.keepBytes hP.b (hr (poP K N, 128) (List.mem_append_right _ (List.mem_map.2 ⟨N, List.mem_range.2 hN, rfl⟩)))]
    exact h.pout N hN
  · rw [hP.pa rbx_cs, hz]; exact (HSponge.hstate_zero _).symm

/-- `s ‖ e`, polynomial `N < 2`, from row 0's outputs of `PRF₂`. -/
theorem cbdP_ok {A : Arith} (hA : ArithOk A) {N : Nat} (hN : N < 2) {s : State} (h : KG K σ N true s) :
    WP isa (cbdP K A N) s (KG K σ (N + 1) true) := by
  have k3 := W.k3
  obtain hc := W.cP N hN
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hkc, hr⟩ := keepAll_spec hc.2
  obtain L₀ := h.kc.lay W.toKgWfB hp
  refine WP.mono (cbd2_16At_okL hA L₀ rbx_na hc.1) fun s₁ ⟨hP₁, hp₁⟩ => ?_
  rw [h.pout N hN, ← hP₁.pa rbx_cs] at hp₁
  obtain mx : ∀ N' < 2 * K.L.k, N' ≠ N → (rP K N', 512) ∈ rRx K N := fun N' h₁ h₂ =>
    List.mem_map.2 ⟨N', List.mem_filter.2 ⟨List.mem_range.2 h₁, by simpa using h₂⟩, rfl⟩
  refine ⟨⟨h.kc.step W.toKgWfB hp hP₁.b hkc, ?_, ?_, ?_, fun N' hN' h2 => ?_⟩, fun N' hN' => ?_,
    MatB16.keepAll W.toKgWfB hp h.kc h.mat hP₁.b (hP₁.cs .r15 (by decide)) fun r hr' =>
      hr r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr'))), fun N' hN' => ?_, fun _ => ?_⟩
  · rw [L₀.keepBytes hP₁.b (hr (sc oG, 32) (by simp))]; exact h.rho
  · rw [L₀.keepBytes hP₁.b (hr (sigP, 32) (by simp))]; exact h.sig
  · rw [L₀.keepBytes hP₁.b (hr (sc oSB, 32) (by simp))]; exact h.sb
  · exact L₀.keepPoly16 hP₁.b (hr (rP K N', 512) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (mx N' hN' (by omega_using [hN, h2]))))))) (h.se N' hN' h2)
  · rcases (by omega_using [hN'] : N' < N ∨ N' = N) with hN'' | rfl
    · exact L₀.keepPoly16 hP₁.b (hr (rP K N', 512) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (mx N' (by omega_using [hN, hN', k3]) (by omega_using [hN'']))))))) (h.se0 N' hN'')
    · exact hp₁
  · rw [L₀.keepBytes hP₁.b (hr (poP K N', 128) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨N', List.mem_range.2 hN', rfl⟩))))]
    exact h.pout N' hN'
  · rw [EkF.stateAt_keep L₀ hP₁.b (hr (hsP K, 200) (List.mem_append_right _ (List.mem_singleton_self _)))]
    exact h.hs rfl

/-- The rows, and `fin` after the last one (`hl`). -/
theorem rowsThen_ok (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    {p : Prog isa} (hpb : v.callee.batchP16 = some p) {fin : Prog isa} {Q : State → Prop}
    (hl : ∀ s, KH K V σ 2 9 5 s → WP isa fin s Q) {s : State}
    (h : KN K 0 2 (2 * K.L.k) σ s) :
    WP isa (rowsThen K v.callee b p fin) s Q := by
  have Wb := W.toKgWfB
  unfold rowsThen
  refine WP.seq (WP.mono (frag0_ok W hp v hpb h) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (hzG_ok W hp h₁) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (cbdP_ok W hp v.arith (N := 0) (by decide) h₂) fun s₃ h₃ => ?_)
  refine WP.seq (WP.mono (cbdP_ok W hp v.arith (N := 1) (by decide) h₃) fun s₄ h₄ => ?_)
  refine WP.seq (WP.mono (nttP_ok Wb hp W.nt hK h₄.kp) fun s₅ h₅ => ?_)
  refine WP.seq (WP.mono (rowIf_ok Wb hp W.r0 hK h₅) fun s₆ h₆ => ?_)
  refine WP.seq (WP.mono (frag_ok Wb hp W.f1 v hb h₆) fun s₇ h₇ => ?_)
  refine WP.seq (WP.mono (rowIf_ok Wb hp W.r1 hK h₇) fun s₈ h₈ => ?_)
  exact WP.seq (WP.mono (fragCopy_ok Wb hp W.f2 v hb h₈) fun s₉ h₉ => hl s₉ h₉)

end

/-! ## With eight Keccak states: rows 0 and 1, and the noise -/

/-- After the first `e` entries of `Â` and the first `n` polynomials of `s ‖ e`. -/
structure KE (K : Kem16) (e n : Nat) (σ s : State) : Prop where
  kc : KC K.L σ s
  rho : bytesAt s.mem (pa s (sc oG)) 32 = rhoK K.L σ
  sig : bytesAt s.mem (pa s sigP) 32 = KPke.kgSigma K.L.p (kgD σ)
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = rhoK K.L σ
  mat : MatB16 K.L.k (kA K) (rhoK K.L σ) e s
  se : ∀ N < n, PolyIsW 16 s.mem (pa s (rP K N)) (cbd (KPke.kgSigma K.L.p (kgD σ)) N)

/-- With the eight seeds written. -/
structure KQ (K : Kem16) (e n : Nat) (σ s : State) : Prop extends KE K e n σ s where
  sd : SeedsIs (rhoK K.L σ) 3 0 8 s

/-- The seeds of the two groups. -/
abbrev sB (K : Kem16) (σ : State) (e k : Nat) : List Byte := sd4 (rhoK K.L σ) 3 e k

/-- With the two groups' states, after `n` squeezes. -/
structure KR (K : Kem16) (n c : Nat) (σ s : State) : Prop extends KQ K 0 c σ s where
  a : S8.Sq3 s.mem (pa s (wA K)) (sB K σ 0) n
  b : S8.Sq3 s.mem (pa s (wB K)) (sB K σ 3) n

/-- With the outputs of `PRF₂` too. -/
structure KT (K : Kem16) (c : Nat) (σ s : State) : Prop extends KR K 3 c σ s where
  pA : S8.PrfL 0 s.mem (pa s (wA K)) (KPke.kgSigma K.L.p (kgD σ)) 0 3
  pB : S8.PrfL 0 s.mem (pa s (wB K)) (KPke.kgSigma K.L.p (kgD σ)) 3 3

/-- After `G(d ‖ k)`. -/
theorem _root_.VG.Proof.MlKem.X86_64.KeyGen.KA.ke {K : Kem16} {σ s : State} (h : KA K.L σ s) (h15 : s.gpr .r15 = 1) : KE K 0 0 σ s :=
  ⟨h.kc, h.rho, h.sig, h.sb, MatB16.zero _ r13_bases _ h15, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem rhoK_length {K : Kem16} {e n : Nat} {σ s : State} (h : KE K e n σ s) : (rhoK K.L σ).length = 32 := by
  rw [← h.sb]; simp only [bytesAt, List.length_map, List.length_range]

section
variable {K : Kem16} (W : KgWfB K.L) {σ : State} (hp : (keyGenK K.L).pre σ)
include W hp

/-- A piece that writes `ws` and keeps `r15` keeps `KE`. -/
theorem KE.keep {e e' n n' : Nat} {s s' : State} (h : KE K e n σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : keepAll K ws (baseR ++ rR K n' ++ aR K e') = true) (he : e ≤ e') (hn : n ≤ n') :
    KE K e n σ s' := by
  obtain ⟨hkc, hr⟩ := keepAll_spec hc
  have L₀ := h.kc.lay W hp
  refine ⟨h.kc.step W hp hP hkc, ?_, ?_, ?_, MatB16.keepAll W hp h.kc h.mat hP h15 fun r hr' => hr r (List.mem_append_right _ ?_), fun N hN => ?_⟩
  · rw [L₀.keepBytes hP (hr (sc oG, 32) (by simp))]; exact h.rho
  · rw [L₀.keepBytes hP (hr (sigP, 32) (by simp))]; exact h.sig
  · rw [L₀.keepBytes hP (hr (sc oSB, 32) (by simp))]; exact h.sb
  · obtain ⟨e₁, h₁, rfl⟩ := List.mem_map.1 hr'
    exact List.mem_map.2 ⟨e₁, List.mem_range.2 (Nat.lt_of_lt_of_le (List.mem_range.1 h₁) he), rfl⟩
  · exact L₀.keepPoly16 hP (hr (rP K N, 512) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨N, List.mem_range.2 (Nat.lt_of_lt_of_le hN hn), rfl⟩)))) (h.se N hN)

/-- Three more entries. -/
theorem KE.three {e n : Nat} {s s' : State} (h : KE K e n σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (hc : keepAll K ws (baseR ++ rR K n ++ aR K e) = true) (m : MatB16 K.L.k (kA K) (rhoK K.L σ) (e + 3) s') : KE K (e + 3) n σ s' := by
  obtain ⟨hkc, hr⟩ := keepAll_spec hc
  have L₀ := h.kc.lay W hp
  refine ⟨h.kc.step W hp hP hkc, ?_, ?_, ?_, m, fun N hN => ?_⟩
  · rw [L₀.keepBytes hP (hr (sc oG, 32) (by simp))]; exact h.rho
  · rw [L₀.keepBytes hP (hr (sigP, 32) (by simp))]; exact h.sig
  · rw [L₀.keepBytes hP (hr (sc oSB, 32) (by simp))]; exact h.sb
  · exact L₀.keepPoly16 hP (hr (rP K N, 512) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨N, List.mem_range.2 hN, rfl⟩)))) (h.se N hN)

/-- The sponge's state zeroed. -/
theorem KE.hz {e : Nat} (hc : (inB (kgW K.L) (hsP K) 200 && keepAll K [(hsP K, 200)] (baseR ++ rR K (2 * K.L.k) ++ aR K e)) = true)
    {s : State} (h : KE K e (2 * K.L.k) σ s) : WP isa (.block (Encaps16.hzero K)) s (KP K e σ) := by
  rw [Bool.and_eq_true] at hc
  refine WP.mono (EkF16.hzero16_ok (h.kc.lay W hp) hc.1) fun s' ⟨hP, hz⟩ => ?_
  have k := h.keep W hp hP.b (hP.cs .r15 (by decide)) hc.2 (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨k.kc, k.rho, k.sb, k.se, k.mat, by rw [hP.pa rbx_cs, hz]; exact (HSponge.hstate_zero _).symm⟩

omit W hp in
theorem keepQ_spec {ws : List (Ptr × Nat)} {e n : Nat} (hc : keepQ K ws e n = true) :
    keepAll K ws (baseR ++ rR K n ++ aR K e) = true ∧ ∀ k < 8, keepB (kgB K.L) ws (sc (34 * k)) 34 = true := by
  simp only [keepQ, keepAll, Bool.and_eq_true, List.all_append] at hc ⊢
  exact ⟨⟨hc.1, hc.2.1⟩, fun k hk => List.all_eq_true.1 hc.2.2 (sc (34 * k), 34) (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)⟩

/-- A piece that writes `ws` keeps the seeds. -/
theorem KE.sds {e n e' n' : Nat} {s s' : State} (h : KE K e n σ s) (sd : SeedsIs (rhoK K.L σ) 3 0 8 s) {ws : List (Ptr × Nat)}
    (hP : PPostB s s' ws) (hc : keepQ K ws e' n' = true) : SeedsIs (rhoK K.L σ) 3 0 8 s' := by
  obtain ⟨h₁, h₂⟩ := keepQ_spec hc
  have L₀ := h.kc.lay W hp
  exact ⟨by rw [L₀.keepBytes hP ((keepAll_spec h₁).2 (sc oSB, 32) (by simp))]; exact h.sb,
    fun k hk => by rw [L₀.keepBytes hP (h₂ k hk)]; exact sd.seeds k hk⟩

theorem KQ.keep {e e' n n' : Nat} {s s' : State} (h : KQ K e n σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : keepQ K ws e' n' = true) (he : e ≤ e') (hn : n ≤ n') : KQ K e n σ s' :=
  ⟨h.toKE.keep W hp hP h15 (keepQ_spec hc).1 he hn, h.toKE.sds W hp h.sd hP hc⟩

omit W hp in
theorem KQ.seed {e n : Nat} {s : State} (h : KQ K e n σ s) {b : Nat} (hb : b + 4 ≤ 8) :
    ∀ k < 4, seed4 s.mem (pa s (sc (34 * b))) k = sB K σ b k := fun k hk => by
  unfold seed4
  rw [pa, off_add, show 34 * b + 34 * k = 34 * (b + k) by omega_using []]
  have := h.sd.seeds (b + k) (by omega_using [hb, hk])
  rwa [Nat.zero_add] at this

end

section
variable {K : Kem16} {V : KgRep} {M : KMul} (W : KgH8Wf K) {σ : State} (hp : (keyGenK K.L).pre σ)
include W hp

theorem seedsQ_ok {s : State} (h : KE K 0 0 σ s) : WP isa (seqR (fun k => seedAt k (k / 3) (k % 3)) 0 8) s (KQ K 0 0 σ) := by
  have := seeds_ok (n := 3) (e := 0) (kgB_bases K.L) W.sd (by decide) (h.kc.lay W.toKgWfB hp) h.sb
  simp only [Nat.zero_add] at this
  exact WP.mono this fun s' ⟨hP, hS⟩ =>
    ⟨h.keep W.toKgWfB hp hP.b (hP.cs .r15 (by decide)) W.sk (Nat.le_refl _) (Nat.le_refl _), hS.sd⟩

theorem startQA_ok {s : State} (h : KQ K 0 0 σ s) : WP isa (start16 0 (kP K 0) K.oW) s fun s' =>
    KQ K 0 0 σ s' ∧ S8.Sq3 s'.mem (pa s' (wA K)) (sB K σ 0) 0 :=
  WP.mono (start16_ok (by decide) (S4H16.of (h.kc.lay W.toKgWfB hp) W.a) (h.seed (b := 0) (by decide))) fun _ ⟨hP, q⟩ =>
    ⟨h.keep W.toKgWfB hp hP.b (hP.cs .r15 (by decide)) W.ak (Nat.le_refl _) (Nat.zero_le _), q.three⟩

theorem startQB_ok {s : State} (h : KQ K 0 0 σ s) (q : S8.Sq3 s.mem (pa s (wA K)) (sB K σ 0) 0) :
    WP isa (start16 102 (kP K 3) (K.oW + 8192)) s (KR K 0 0 σ) :=
  WP.mono (start16_ok (by decide) (S4H16.of (h.kc.lay W.toKgWfB hp) W.b) (h.seed (b := 3) (by decide))) fun _ ⟨hP, q'⟩ =>
    ⟨h.keep W.toKgWfB hp hP.b (hP.cs .r15 (by decide)) W.bk (Nat.zero_le _) (Nat.zero_le _),
      (h.kc.lay W.toKgWfB hp).keepSq hP.b W.bA (by decide) (by decide) q, q'.three⟩

/-- The squeezes compute the outputs of `PRF₂(σ, ·)`. -/
theorem squeezeQ_ok {s : State} (h : KR K 0 0 σ s) : WP isa (squeezeP16 K.oW (oG + 32)) s (KT K 0 σ) :=
  have hl := sd4_length (rhoK_length h.toKE) 3
  WP.mono (squeezeP16_ok (.of (h.kc.lay W.toKgWfB hp) W.q) (hl 0) (hl 3) h.a h.b) fun _ ⟨hP, q, p⟩ => by
    rw [h.sig] at p
    exact ⟨⟨h.toKQ.keep W.toKgWfB hp hP.b (hP.cs .r15 (by decide)) W.qk (Nat.le_refl _) (Nat.le_refl _), q.1, q.2⟩, p.1, p.2⟩

/-- `s ‖ e`, polynomial `N`. -/
theorem cbdQ_ok {A : Arith} (hA : ArithOk A) {N : Nat} (hN : N < 6) {s : State} (h : KT K N σ s) :
    WP isa (cbd8 K A N) s (KT K (N + 1) σ) := by
  have hc := W.c N hN
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hcb, hk⟩, kA, kB⟩ := hc
  have L₀ := h.kc.lay W.toKgWfB hp
  have e : bytesAt s.mem (pa s (pqP K N)) 128 = prf 2 (KPke.kgSigma K.L.p (kgD σ)) (BitVec.ofNat 8 N) := by
    rcases (by omega_using [hN] : N < 3 ∨ 3 ≤ N ∧ N - 3 < 3) with h3 | ⟨h3, h3'⟩
    · have := h.pA N h3 (Nat.zero_le _)
      rw [pa, off_add, Nat.zero_add] at this
      rwa [pqP, Nat.div_eq_of_lt h3, Nat.mod_eq_of_lt h3, Nat.mul_zero, Nat.add_zero]
    · have := h.pB (N - 3) h3' (Nat.zero_le _)
      rw [pa, off_add, Nat.add_sub_cancel' h3] at this
      rwa [pqP, show N / 3 = 1 by omega_using [h3, hN], show N % 3 = N - 3 by omega_using [h3, hN], Nat.mul_one]
  refine WP.mono (cbd2_16At_okL hA L₀ rbx_na hcb) fun s₁ ⟨hP, hb⟩ => ?_
  rw [e, ← hP.pa rbx_cs] at hb
  have k := h.toKQ.keep W.toKgWfB hp hP.b (hP.cs .r15 (by decide)) hk (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨⟨⟨⟨k.kc, k.rho, k.sig, k.sb, k.mat, fun N' hN' => ?_⟩, k.sd⟩, L₀.keepSq hP.b kA (by decide) (by decide) h.a,
    L₀.keepSq hP.b kB (by decide) (by decide) h.b⟩, L₀.keepPrf hP.b kA h.pA, L₀.keepPrf hP.b kB h.pB⟩
  rcases (by omega_using [hN'] : N' < N ∨ N' = N) with hN' | rfl
  exacts [k.se N' hN', hb]

theorem finQA_ok {cm : Bool} {s : State} (h : KT K 6 σ s) : WP isa (fin3At 0 (kP K 0) K.oW cm) s fun s' =>
    KQ K 3 6 σ s' ∧ S8.Sq3 s'.mem (pa s' (wB K)) (sB K σ 3) 3 := by
  have L₀ := h.kc.lay W.toKgWfB hp
  have hc := (keepQ_spec W.ak).1
  exact WP.mono (fin3At_ok (by decide) (S4H16.of L₀ W.a) (h.toKQ.seed (b := 0) (by decide)) h.a) fun s' hP =>
    ⟨⟨h.toKE.three W.toKgWfB hp hP.b hc (EkF16.MatB16.three (K := K) (e := 0) h.mat L₀ hP.b (fun _ h => absurd h (Nat.not_lt_zero _))
        (by rw [W.k3]; exact hP.r15) (by rw [W.k3]; exact hP.res)),
      h.toKE.sds W.toKgWfB hp h.sd hP.b W.ak⟩, L₀.keepSq hP.b W.aB (by decide) (by decide) h.b⟩

theorem finQB_ok {cm : Bool} {s : State} (h : KQ K 3 6 σ s) (q : S8.Sq3 s.mem (pa s (wB K)) (sB K σ 3) 3) :
    WP isa (fin3At 102 (kP K 3) (K.oW + 8192) cm) s (KE K 6 6 σ) := by
  have L₀ := h.kc.lay W.toKgWfB hp
  have hc := (keepQ_spec W.bk).1
  exact WP.mono (fin3At_ok (by decide) (S4H16.of L₀ W.b) (h.seed (b := 3) (by decide)) q) fun s' hP =>
    h.toKE.three W.toKgWfB hp hP.b hc (EkF16.MatB16.three (K := K) (e := 3) h.mat L₀ hP.b
      (fun e' he' => (keepAll_spec hc).2 (kP K e', 512) (List.mem_append_right _ (List.mem_map.2 ⟨e', List.mem_range.2 he', rfl⟩)))
      (by rw [W.k3]; exact hP.r15) (by rw [W.k3]; exact hP.res))

/-- Rows 0 and 1 of `Â`, and `s ‖ e`. -/
theorem six_ok {A : Arith} (hA : ArithOk A) {cm : Bool} {s : State} (h : KE K 0 0 σ s) : WP isa (six K A cm) s (KE K 6 6 σ) := by
  unfold six
  exact WP.seq (WP.mono (seedsQ_ok W hp h) fun s₁ h₁ => WP.seq (WP.mono (startQA_ok W hp h₁) fun s₂ h₂ =>
    WP.seq (WP.mono (startQB_ok W hp h₂.1 h₂.2) fun s₃ h₃ => WP.seq (WP.mono (squeezeQ_ok W hp h₃) fun s₄ h₄ =>
      WP.seq (WP.mono (seqR_ok (I := fun N => KT K N σ) 6 0 (fun N _ hN s hs => cbdQ_ok W hp hA (by omega_using [hN]) hs) s₄ h₄)
        fun s₅ h₅ => WP.seq (WP.mono (finQA_ok W hp h₅) fun s₆ h₆ => finQB_ok W hp h₆.1 h₆.2))))))

/-- The rows, and `fin` after the last one (`hl`). -/
theorem sixThen_ok (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    {fin : Prog isa} {Q : State → Prop} (hl : ∀ s, KH K V σ 2 9 3 s → WP isa fin s Q) {s : State} (h : KE K 0 0 σ s) :
    WP isa (sixThen K v.callee b fin) s Q := by
  have Wb := W.toKgWfB
  unfold sixThen
  refine WP.seq (WP.mono (six_ok W hp v.arith h) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (KE.hz Wb hp W.hz (by rw [W.k3]; exact h₁)) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (nttP_ok Wb hp W.nt hK h₂) fun s₃ h₃ => ?_)
  refine WP.seq (WP.mono (rowIf_ok Wb hp W.r0 hK h₃) fun s₄ h₄ => ?_)
  refine WP.seq (WP.mono (rowIf_ok Wb hp W.r1 hK h₄) fun s₅ h₅ => ?_)
  exact WP.seq (WP.mono (fragCopy_ok Wb hp W.f2 v hb h₅) fun s₆ h₆ => hl s₆ h₆)

end

/-! ## ML-KEM-1024 -/

/-- After the first `e` entries of `Â`, before the noise. -/
structure KBk (K : Kem16) (e : Nat) (σ s : State) : Prop where
  a : KA K.L σ s
  m : MatB16 K.L.k (kA K) (KPke.kgRho K.L.p (kgD σ)) e s

section
variable {K : Kem16} {V : KgRep} {M : KMul} (W : KgH1024Wf K) {σ : State} (hp : (keyGenK K.L).pre σ)
include W hp

/-- `ρ`, `σ` and the first `e` entries of `Â`, after a piece that writes `ws`. -/
theorem KBk.a_keep {e : Nat} {s s' : State} (h : KBk K e σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (hkc : kcChk K.L ws = true) (hr : ∀ r ∈ baseR, keepB (kgB K.L) ws r.1 r.2 = true) : KA K.L σ s' :=
  h.a.keep W.toKgWfB hp hP hkc (hr (sc oG, 32) (by simp)) (hr (sigP, 32) (by simp)) (hr (sc oSB, 32) (by simp))

theorem quadK_ok {n : String} {c : Prog isa} (v : S16Ok c) {q : Nat} (hq : q < 2) {s : State} (h : KBk K (4 * q) σ s) :
    WP isa (quad16 (n, c) K.L.k (4 * q) (kP K (4 * q)) (sc K.oW)) s (KBk K (4 * q + 4) σ) := by
  have hc := W.q4 q hq
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hkc, hr⟩ := keepAll_spec hc.2
  have L₀ := h.a.kc.lay W.toKgWfB hp
  refine WP.mono (quad16_ok v L₀ (kgB_bases K.L) (by omega_using [hq]) hc.1) fun s' ⟨hP, h15, hres⟩ => ?_
  exact ⟨h.a_keep W hp hP hkc fun r hr' => hr r (List.mem_append_left _ hr'),
    h.m.four h.a.sb L₀ hP (fun e' he' => hr (kP K e', 512) (List.mem_append_right _
      (List.mem_map.2 ⟨e', List.mem_range.2 he', rfl⟩))) h15 hres⟩

theorem octK_ok {cm : Bool} {s : State} (h : KBk K 0 σ s) : WP isa (oct16 4 0 (kP K 0) K.oW cm) s (KBk K 8 σ) := by
  have k4 := W.k4
  have hc := W.o8
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hkc, hr⟩ := keepAll_spec hc.2
  have L₀ := h.a.kc.lay W.toKgWfB hp
  refine WP.mono (oct16_ok L₀ (kgB_bases K.L) (by decide) (.of hc.1) h.a.sb) fun s' ⟨_, hP, h15, hB, hA⟩ => ?_
  have m := h.m
  rw [k4] at m
  exact ⟨h.a_keep W hp hP hkc hr, by
    rw [k4]; exact m.eight L₀ hP (fun _ h => absurd h (Nat.not_lt_zero _)) h15 hB hA⟩

/-- The first eight entries of `Â`. -/
theorem first8_ok {cm : Bool} (s8 : Bool) {n : String} {c : Prog isa} (v : S16Ok c) {s : State} (h : KBk K 0 σ s) :
    WP isa (first8 K s8 (n, c) cm) s (KBk K 8 σ) := by
  unfold first8
  split
  · exact octK_ok W hp h
  · exact WP.seq (WP.mono (quadK_ok W hp v (q := 0) (by decide) h) fun s₁ h₁ => quadK_ok W hp v (q := 1) (by decide) h₁)

/-- The sponge's state zeroed. -/
theorem hzP_ok {s : State} (h : KN K 8 0 (2 * K.L.k) σ s) : WP isa (.block (Encaps16.hzero K)) s (KP K 8 σ) :=
  KE.hz W.toKgWfB hp W.hz ⟨h.kc, h.rho, h.sig, h.sb, h.mat, fun N hN => h.se N hN (Nat.zero_le _)⟩

/-- The rows after the first eight entries of `Â`, and `fin` after the last one (`hl`). -/
theorem rows4Then_ok (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b)
    {fin : Prog isa} {Q : State → Prop}
    (hl : ∀ s, KH K V σ 3 16 8 s → WP isa fin s Q) {s : State}
    (h : KN K 8 0 (2 * K.L.k) σ s) :
    WP isa (rows4Then K v.callee b fin) s Q := by
  have Wb := W.toKgWfB
  unfold rows4Then
  refine WP.seq (WP.mono (hzP_ok W hp h) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (nttP_ok Wb hp W.nt hK h₁) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (rowIf_ok Wb hp W.r0 hK h₂) fun s₃ h₃ => ?_)
  refine WP.seq (WP.mono (rowIf_ok Wb hp W.r1 hK h₃) fun s₄ h₄ => ?_)
  refine WP.seq (WP.mono (frag_ok Wb hp W.f2 v hb h₄) fun s₅ h₅ => ?_)
  refine WP.seq (WP.mono (frag_ok Wb hp W.f3 v hb h₅) fun s₆ h₆ => ?_)
  refine WP.seq (WP.mono (rowIf_ok Wb hp W.r2 hK h₆) fun s₇ h₇ => ?_)
  exact WP.seq (WP.mono (fragCopy_ok Wb hp W.f4 v hb h₇) fun s₈ h₈ => hl s₈ h₈)

end

end KeyGenH

end VG.Proof.MlKem.X86_64

end

end

/-!
# ML-KEM on x86-64: key generation hashing `ek` while it samples `Â`, constant time

Two runs whose pointers and `ρ` agree leak the same (`kemKeyGenH16_ct`,
`rows4Then_tr`): every piece but the matrix's fragments and the branches on
their results leaks only the pointers (taint checks from them, `KgH16T` and
`KgH1024T`, and the callees' contracts); the fragments sample from the seeds of `ρ`
(`sampleHAtM16_tr`), and the branches test `r15`, which only `ρ` decides.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- Two runs of a call of the function computing outputs of `PRF₂`, from the same seeds and pointers. -/
theorem samplePAt_tr {n : String} {g : Bool} {N₀ : Nat} {b : Prog isa} (hb : BatchPOk16 b g) (hN : N₀ + 3 ≤ 256) {oa : Ptr} {oz : Nat} :
    RelCT isa (fun x y => SHH16 oa oz x ∧ SHH16 oa oz y ∧ x.gpr .rbx = y.gpr .rbx ∧ x.gpr oa.1 = y.gpr oa.1 ∧ x.gpr .rsp = y.gpr .rsp ∧
      bytesAt x.mem (pa x (sc 0)) 136 = bytesAt y.mem (pa y (sc 0)) 136)
      (Encaps.samplePAt n b N₀ oa (sc oz)) fun _ _ => True := by
  refine RelCT.seq (RelCT.postDep (Q := fun x1 y1 => ∃ x y, (SHH16 oa oz x ∧ SHH16 oa oz y ∧ x.gpr .rbx = y.gpr .rbx ∧ x.gpr oa.1 = y.gpr oa.1 ∧
      x.gpr .rsp = y.gpr .rsp ∧ bytesAt x.mem (pa x (sc 0)) 136 = bytesAt y.mem (pa y (sc 0)) 136) ∧
      (((x1.gpr .rdi = pa x (sc 0) ∧ x1.gpr .rsi = pa x oa ∧ x1.gpr .rdx = pa x (sc oz)) ∧ x1.mem = x.mem) ∧
        Keep argRegs x x1 ∧ x1.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N₀)) ∧
      (((y1.gpr .rdi = pa y (sc 0) ∧ y1.gpr .rsi = pa y oa ∧ y1.gpr .rdx = pa y (sc oz)) ∧ y1.mem = y.mem) ∧
        Keep argRegs y y1 ∧ y1.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N₀)))
    (block_nomem_tr (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _))
      fun i hi s => by simp only [List.mem_singleton] at hi; subst hi; rfl))
    (fun x y ⟨hx, hy, _⟩ => ⟨spGlue_ok hN oa oz hx.rA hx.offA hx.offZ x, spGlue_ok hN oa oz hy.rA hy.offA hy.offZ y⟩)
    fun x y _ _ hp h1 h2 => ⟨x, y, hp, h1, h2⟩) (RelCT.seq (RelCT.callEx (hb.ok N₀ hN) (hb.ct N₀ hN) ?_)
      (block_nomem_tr fun i hi s => by simp only [List.mem_singleton] at hi; subst hi; rfl))
  rintro x1 y1 ⟨x, y, ⟨hx, hy, e1, ea, e3, e4⟩, ⟨⟨hv1, hm1⟩, k1, r1⟩, ⟨⟨hv2, hm2⟩, k2, r2⟩⟩
  have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
  have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
  refine ⟨_, _, _, _, ⟨s4_16Pre hx.toS4H16 hv1 k1, by
      rw [State.withRegions_gpr, ce_gpr' x1 (by decide : Reg.r9 ≠ .rsp)]; exact r1⟩,
    ⟨s4_16Pre hy.toS4H16 hv2 k2, by
      rw [State.withRegions_gpr, ce_gpr' y1 (by decide : Reg.r9 ≠ .rsp)]; exact r2⟩, ?_,
    by rw [k1.2.1, k1.2.2]; exact hx.c, by rw [k1.2.2]; exact hx.w, by rw [k2.2.1, k2.2.2]; exact hy.c,
    by rw [k2.2.2]; exact hy.w, by rw [hs1, hs2, e3]⟩
  simp only [samplePK, sample4K, State.withRegions_gpr, State.withRegions_mem, State.callEntry_rsp,
    ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2, hv2.1, hv2.2.1, hv2.2.2]
  rw [ce_bytesAt x1 (n := 136) (by decide) (by rw [hs1]; exact hx.kS),
    ce_bytesAt y1 (n := 136) (by decide) (by rw [hs2]; exact hy.kS), hm1, hm2, e4]
  simp only [pa, e1, ea, hs1, hs2, e3, and_self]

namespace KeyGenH

open KeyGen KeyGen16 VG.Impl.MlKem.X86_64.Top16 VG.Impl.MlKem.X86_64.KeyGenH16

variable (K : Kem16)

/-- The taint checks of the pieces that leak only the pointers: the
sponge's state zeroed, and copied to the sponge functions' state. -/
structure KgHT : Prop where
  zT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .r14, .r12, .r13]) (.block (Encaps16.hzero K)) h).isSome = true
  sT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .r14, .r12, .r13])
    (copy (sc 0) (sc (Encaps16.oHS K)) 200) h).isSome = true

/-- The taint check of the copy of the blocks of `ek` that a fragment absorbs. -/
def FragT (f : HFrag) : Prop := ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .r14, .r12, .r13])
  (copy (sc (Encaps16.oHB K)) (.r12, 136 * f.d) (136 * f.m)) h).isSome = true

/-- The taint check of the copy of a fragment's entries to their place. -/
def FragYT (f : HFrag) : Prop := ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .r14, .r12, .r13])
  (copyY (kP K f.e) (sc K.oA) 1536) h).isSome = true

/-- ML-KEM-768's: the fragments' copies, and that of `σ`. -/
structure KgH16T : Prop extends KgHT K where
  c1 : FragT K ⟨3, 2, 0⟩
  c2 : FragT K ⟨6, 3, 2⟩
  y2 : FragYT K ⟨6, 3, 2⟩
  pT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .r14, .r12, .r13])
    (copy (sc (K.oW + Sample4.oPS)) (sc (oG + 32)) 32) h).isSome = true

/-- ML-KEM-768's with eight Keccak states: the fragment's copies. -/
structure KgH8T : Prop extends KgHT K where
  c2 : FragT K ⟨6, 3, 0⟩
  y2 : FragYT K ⟨6, 3, 0⟩

/-- ML-KEM-1024's: the fragments' copies. -/
structure KgH1024T : Prop extends KgHT K where
  c2 : FragT K ⟨8, 3, 0⟩
  c3 : FragT K ⟨11, 2, 3⟩
  c4 : FragT K ⟨13, 3, 5⟩
  y4 : FragYT K ⟨13, 3, 5⟩

variable {K}

section
variable {V : KgRep} {M : KMul} (W : KgWfB K.L)
include W

/-- A piece whose taint check from the pointers passes. -/
theorem trK {c : Prog isa} {h : VG.Taint.Hint X86_64.Taint.T}
    (ht : (taint.check (X86_64.Taint.ofRegs [.rbx, .r14, .r12, .r13]) c h).isSome = true) :
    RelCT isa (LRel kgR (kgW K.L)) c fun _ _ => True :=
  taintRel [.rbx, .r14, .r12, .r13] (fun _ _ h =>
    fa4 (h.eq (p := sc 0) (l := 1) W.inBs.1) (h.eq (p := (.r14, 0)) (l := 1) rfl)
      (h.eq (p := (.r12, 0)) (l := 1) W.inBs.2.1) (h.eq (p := (.r13, 0)) (l := 1) W.inBs.2.2)) ht

/-! ## Before the rows -/

/-- The outputs of `PRF₂` from `PRF₂(σ, lo)` on. -/
theorem prfs_tr (v : Sample4Impl) {e lo n o : Nat} (N : NsWf K e lo n o) :
    RelCT isa (R K.L fun σ s => KA K.L σ s ∧ MatB16 K.L.k (kA K) (rhoK K.L σ) e s)
      (v.callee.prfs lo n o (K.oW / 32)) (R K.L (KN K e lo lo)) := by
  have hc := N.pr
  have hn := N.hn
  simp only [Bool.and_eq_true] at hc
  exact relInv (fun σ s hp hs => prfs_ok W hp v N hs.1 hs.2)
    (rel2_of (v.prfs_tr (kgB_bases K.L) (by have := W.k; omega_using [this, hn]) hc.1) fun _ _ _ _ p₁ p₂ pub h₁ h₂ =>
      kc_lrel W p₁ p₂ pub h₁.1.kc h₂.1.kc)

/-- `s ‖ e` from polynomial `lo` on. -/
theorem ses_tr (v : Sample4Impl) {e lo n o : Nat} (N : NsWf K e lo n o) :
    RelCT isa (R K.L (KN K e lo lo)) (seqR (cbdN K v.callee.arith) lo n) (R K.L (KN K e lo (2 * K.L.k))) := by
  have hn := N.hn
  rw [← hn]
  exact seqR_tr (R := fun k => R K.L (KN K e lo k)) n lo fun k hk hk' =>
    relInv (fun σ s hp hs => se_ok W hp v.arith N (by omega_using [hk', hn]) hk hs)
      (rel2_of (cbd2_16At_trL v.arith rbx_na (by
          have h := N.se k (by omega_using [hk', hn]); simp only [Bool.and_eq_true] at h; exact h.1))
        fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_lrel W p₁ p₂ pub h₁.kc h₂.kc)

theorem nttP_tr {e : Nat} (N : NttWf K e) (hK : KgRowsOk V K.L M) :
    RelCT isa (R K.L (KP K e)) (nttAt K M) (R K.L (KH K V · 0 e 0)) := by
  have hc := N
  simp only [NttWf, Bool.and_eq_true] at hc
  have red : ∀ {σ s}, KP K e σ s → VecReducedW 16 s.mem (pa s (sc K.oR)) (2 * K.L.k) := fun h N hN => by
    rw [sc_w16]; exact (h.se N hN).1
  exact relInv (fun σ s hp hs => nttP_ok W hp N hK hs)
    (rel2_of (kgNttAt_trL hK rbx_na rbx_na rbx_na rbx_na hc.1) fun _ _ _ _ p₁ p₂ pub h₁ h₂ =>
      ⟨kc_lrel W p₁ p₂ pub h₁.kc h₂.kc, red h₁, red h₂⟩)

end

/-- After the noise, for the seed `ρ` of `Â`. -/
abbrev KNρ (K : Kem16) (ρ : List Byte) (x : State) : Prop :=
  ∃ σ, (keyGenK K.L).pre σ ∧ KN K 0 2 (2 * K.L.k) σ x ∧ rhoK K.L σ = ρ

section
variable {V : KgRep} {M : KMul} (W : KgH16Wf K) (T : KgH16T K)
include W

theorem cbdP_tr (v : Sample4Impl) {N : Nat} (hN : N < 2) :
    RelCT isa (R K.L (KG K · N true)) (cbdP K v.callee.arith N) fun _ _ => True :=
  rel2_of (cbd2_16At_trL v.arith rbx_na (by
      have h := W.cP N hN; simp only [Bool.and_eq_true] at h; exact h.1))
    fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_lrel W.toKgWfB p₁ p₂ pub h₁.kc h₂.kc

include T

theorem hzG_tr : RelCT isa (R K.L (KG K · 0 false)) (.block (Encaps16.hzero K)) fun _ _ => True := by
  obtain ⟨_, t⟩ := T.zT
  exact rel2_of (trK W.toKgWfB t) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_lrel W.toKgWfB p₁ p₂ pub h₁.kc h₂.kc

theorem frag0_tr (v : Sample4Impl) {p : Prog isa} (hpb : v.callee.batchP16 = some p) :
    RelCT isa (R K.L (KN K 0 2 (2 * K.L.k))) (frag0 K v.callee.prfName p) fun _ _ => True := by
  have Wb := W.toKgWfB
  have k3 := W.k3
  have hsd := W.sd0
  simp only [Bool.and_eq_true] at hsd
  have hsm := W.sm0
  simp only [Bool.and_eq_true] at hsm
  have c4 := hsm.1
  have hB := v.batchP16 p hpb
  have hc0 := W.c0
  simp only [Bool.and_eq_true] at hc0
  obtain ⟨_, hr0⟩ := keepAll_spec hc0.2
  refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => LRel kgR (kgW K.L) x y ∧ KNρ K ρ x ∧ KNρ K ρ y)
    (Q := fun _ _ => True) fun ρ => ?_) ?_ fun _ _ _ => trivial
  · unfold frag0
    have hok : ∀ x, KNρ K ρ x →
        WP isa (copy (sc (K.oW + Sample4.oPS)) (sc (oG + 32)) 32) x
          fun x' => PPostB x x' [(psP K, 32)] ∧ SeedsIs ρ K.L.k 0 0 x' := by
      rintro x ⟨σ, hp, h, e⟩
      have L₀ := h.kc.lay Wb hp
      exact WP.mono (copy_okL L₀ (dst := psP K) (src := sigP) (n := 32) (by decide) hc0.1) fun x' ⟨hP, _⟩ =>
        ⟨hP.b, ⟨by rw [L₀.keepBytes hP.b (hr0 (sc oSB, 32) (by simp)), h.sb, e],
          fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
    obtain ⟨_, tP⟩ := T.pT
    refine RelCT.seq (RelCT.postDep (RelCT.mono (trK Wb tP) (fun _ _ h => h.1) fun _ _ h => h)
      (F := fun x x' => PPostB x x' [(psP K, 32)] ∧ SeedsIs ρ K.L.k 0 0 x')
      (Q := RQ kgR (kgW K.L) ρ K.L.k 0 0) (fun x y h => ⟨hok x h.2.1, hok y h.2.2⟩)
      fun _ _ _ _ h hx hy => ⟨h.1.post (kgB_bases K.L) hx.1 hy.1, hx.2, hy.2⟩) ?_
    have st : ∀ J < 4, RelCT isa (RQ kgR (kgW K.L) ρ K.L.k 0 J)
        (seedAt J ((0 + J) / 3) ((0 + J) % 3)) (RQ kgR (kgW K.L) ρ K.L.k 0 (J + 1)) := fun J hJ => by
      have := seed_tr (kgB_bases K.L) (ρ := ρ) (n := K.L.k) (e₀ := 0) (K := J) (by omega_using [hJ]) (Nat.lt_of_lt_of_le hJ (by decide))
        (by rw [k3]; omega_using [hJ]) (by rw [k3]; omega_using []) (hsd J hJ).1
      rwa [show (0 + J) / K.L.k = (0 + J) / 3 by rw [k3], show (0 + J) % K.L.k = (0 + J) % 3 by rw [k3]] at this
    refine RelCT.seq (st 0 (by decide)) (RelCT.seq (st 1 (by decide)) (RelCT.seq (st 2 (by decide))
      (RelCT.seq (st 3 (by decide)) ?_)))
    refine RelCT.mono (samplePAt_tr hB (by decide)) (fun x y h => ⟨SHH16.of h.1.1 c4, SHH16.of h.1.2.1 c4, h.1.eq Wb.inBs.1,
      h.1.eq (inA c4), h.1.2.2.2, ?_⟩) fun _ _ h => h
    rw [bytesAt136, bytesAt136, seed4_eq h.2.1 (k := 0) (by decide), seed4_eq h.2.1 (k := 1) (by decide),
      seed4_eq h.2.1 (k := 2) (by decide), seed4_eq h.2.1 (k := 3) (by decide), seed4_eq h.2.2 (k := 0) (by decide),
      seed4_eq h.2.2 (k := 1) (by decide), seed4_eq h.2.2 (k := 2) (by decide), seed4_eq h.2.2 (k := 3) (by decide)]
  · rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
    exact ⟨rhoK K.L σ₁, kc_lrel Wb p₁ p₂ pub h₁.kc h₂.kc, ⟨σ₁, p₁, h₁, rfl⟩, ⟨σ₂, p₂, h₂, (rho_pub pub).symm⟩⟩

end

/-! ## The rows -/

/-- Before a fragment, for the seed `ρ` of `Â`. -/
abbrev KHρ (K : Kem16) (V : KgRep) (ρ : List Byte) (i e h : Nat) (x : State) : Prop :=
  ∃ σ, (keyGenK K.L).pre σ ∧ KH K V σ i e h x ∧ rhoK K.L σ = ρ

theorem fragTo_tr {V : KgRep} (Wb : KgWfB K.L) {i e₁ : Nat} {f : HFrag} {a : Ptr} (F : FragWf K i e₁ f a) (T : FragT K f)
    (v : Sample4Impl) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) :
    RelCT isa (R K.L (KH K V · i e₁ f.d)) (fragTo K v.callee b f a) (R K.L (SM K V · i f a)) := by
  refine relInv (fun σ s hp hs => fragTo_ok Wb hp F v hb hs) ?_
  have hsm := F.sm
  simp only [Bool.and_eq_true] at hsm
  have c4 := hsm.1
  have hcp := F.cp
  simp only [Bool.and_eq_true] at hcp
  refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => LRel kgR (kgW K.L) x y ∧ KHρ K V ρ i e₁ f.d x ∧ KHρ K V ρ i e₁ f.d y)
    (Q := fun _ _ => True) fun ρ => ?_) ?_ fun _ _ _ => trivial
  · unfold fragTo
    have hok : ∀ x, KHρ K V ρ i e₁ f.d x →
        WP isa (copy (sc (Encaps16.oHB K)) (.r12, 136 * f.d) (136 * f.m))
          x fun x' => PPostB x x' [(hbP K, 136 * f.m)] ∧ SeedsIs ρ K.L.k f.e 0 x' := by
      rintro x ⟨σ, hp, h, e⟩
      obtain ⟨_, hr⟩ := keepAll_spec hcp.2
      have L₀ := h.kc.lay Wb hp
      exact WP.mono (copy_okL L₀ (show Reg.r12 ≠ .rdi by decide) hcp.1) fun x' ⟨hP, _⟩ =>
        ⟨hP.b, ⟨by rw [L₀.keepBytes hP.b (hr (sc oSB, 32) (List.mem_append_left _ (by simp))), h.sb, e],
          fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
    obtain ⟨_, t⟩ := T
    refine RelCT.seq (RelCT.postDep (RelCT.mono (trK Wb t) (fun _ _ h => h.1) fun _ _ h => h)
      (F := fun x x' => PPostB x x' [(hbP K, 136 * f.m)] ∧ SeedsIs ρ K.L.k f.e 0 x')
      (Q := RQ kgR (kgW K.L) ρ K.L.k f.e 0) (fun x y h => ⟨hok x h.2.1, hok y h.2.2⟩)
      fun _ _ _ _ h hx hy => ⟨h.1.post (kgB_bases K.L) hx.1 hy.1, hx.2, hy.2⟩) ?_
    have st : ∀ J < 4, RelCT isa (RQ kgR (kgW K.L) ρ K.L.k f.e J) (seedE K f.e J) (RQ kgR (kgW K.L) ρ K.L.k f.e (J + 1)) :=
      fun J hJ => by
        have hsd := F.sd J hJ
        simp only [Bool.and_eq_true] at hsd
        obtain ⟨h1, h2, h3⟩ := frag_ij Wb F hJ
        exact seed_tr_le (kgB_bases K.L) h1 (Nat.lt_of_lt_of_le hJ (by decide)) h2 h3 hsd.1
    refine RelCT.seq (st 0 (by decide)) (RelCT.seq (st 1 (by decide)) (RelCT.seq (st 2 (by decide)) (RelCT.seq (st 3 (by decide)) ?_)))
    refine RelCT.mono (sampleHAtM16_tr (hashBlocks_batch v (v.batchHM16 b hb) F.hm)) (fun x y h => ⟨SHH16.of h.1.1 c4, SHH16.of h.1.2.1 c4, h.1.eq Wb.inBs.1,
      h.1.eq (inA c4), h.1.2.2.2, ?_⟩) fun _ _ h => h
    rw [bytesAt136, bytesAt136, seed4_eq h.2.1 (k := 0) (by decide), seed4_eq h.2.1 (k := 1) (by decide),
      seed4_eq h.2.1 (k := 2) (by decide), seed4_eq h.2.1 (k := 3) (by decide), seed4_eq h.2.2 (k := 0) (by decide),
      seed4_eq h.2.2 (k := 1) (by decide), seed4_eq h.2.2 (k := 2) (by decide), seed4_eq h.2.2 (k := 3) (by decide)]
  · rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
    exact ⟨rhoK K.L σ₁, kc_lrel Wb p₁ p₂ pub h₁.kc h₂.kc, ⟨σ₁, p₁, h₁, rfl⟩, ⟨σ₂, p₂, h₂, (rho_pub pub).symm⟩⟩

theorem frag_tr {V : KgRep} (Wb : KgWfB K.L) {i e₁ : Nat} {f : HFrag} (F : FragWf K i e₁ f (kP K f.e)) (T : FragT K f)
    (v : Sample4Impl) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) :
    RelCT isa (R K.L (KH K V · i e₁ f.d)) (frag K v.callee b f) (R K.L (KH K V · i (f.e + 3) (f.d + f.m))) :=
  RelCT.mono (fragTo_tr Wb F T v hb) (fun _ _ h => h)
    fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, h₁.kh, h₂.kh⟩

theorem fragCopy_tr {V : KgRep} (Wb : KgWfB K.L) {i e₁ : Nat} {f : HFrag} (F : FragCWf K i e₁ f) (T : FragT K f)
    (TY : FragYT K f) (v : Sample4Impl) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) :
    RelCT isa (R K.L (KH K V · i e₁ f.d)) (fragCopy K v.callee b f) (R K.L (KH K V · i (f.e + 3) (f.d + f.m))) := by
  obtain ⟨_, t⟩ := TY
  exact RelCT.seq (fragTo_tr Wb F.toFragWf T v hb) (relInv (fun _ _ hp hs => fragY_ok Wb hp F hs)
    (rel2_of (trK Wb t) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_lrel Wb p₁ p₂ pub h₁.ks.kc h₂.ks.kc))

section
variable (W : KgWfB K.L) {hd : Nat} (Tl : TailWf K hd) (T : KgHT K)
include W Tl T

/-- The last bytes of `ek` absorbed, `H(ek)` and the rest of the keys, from the pointers. -/
theorem tail_trLR {kc : Impl.Sha3.X86_64.Stream.Callee} (P : Proof.Sha3.X86_64.Permutation) (hP : P.callee = kc) :
    RelCT isa (LRel kgR (kgW K.L)) (tail K kc hd) (LRel kgR (kgW K.L)) := by
  subst hP
  have tC := Tl.tC
  simp only [Bool.and_eq_true] at tC
  obtain ⟨hrate, hk, hps, hsq, hna, _⟩ := hashChk_spec Tl.tH
  have hin : inB (kgB K.L) (.r13, 384 * K.L.k + K.L.ekLen) 32 = true := by
    simp only [ksqzChk, wrOk, rdOk, Bool.and_eq_true] at hsq; exact hsq.1.1.1.2.1.2
  obtain ⟨_, t₁⟩ := W.finT₁
  obtain ⟨_, t₂⟩ := W.finT₂
  obtain ⟨_, t₄⟩ := W.finT₄
  obtain hpos : (K.L.ekLen - 136 * hd) % 136 < 136 := Nat.mod_lt _ (by decide)
  unfold tail
  refine RelCT.seq (LRel.step (kgB_bases K.L) (trK W t₁) fun x Lx =>
      WP.mono (copy_okL Lx (dst := (.r12, 384 * K.L.k)) (src := sc oG) (n := 32) (by decide) W.f₁)
        fun _ h => ⟨_, h.1⟩) ?_
  refine RelCT.seq (LRel.step (kgB_bases K.L) (trK W t₂) fun x Lx =>
      WP.mono (copy_okL Lx (dst := (.r13, 384 * K.L.k)) (src := (.r12, 0)) (n := K.L.ekLen) (by decide) W.f₂)
        fun _ h => ⟨_, h.1⟩) ?_
  obtain ⟨_, tS⟩ := T.sT
  refine RelCT.seq (LRel.step (kgB_bases K.L) (trK W tS) fun x Lx =>
      WP.mono (copy_okL Lx (dst := sc 0) (src := hsP K) (n := 200) (show Reg.rbx ≠ .rdi by decide) tC.1)
        fun _ h => ⟨_, h.1⟩) ?_
  refine RelCT.seq (absAllWith_tr P (kgB_bases K.L) hrate hk [((.r12, 136 * hd), K.L.ekLen - 136 * hd)] 0 hps (by decide)) ?_
  refine RelCT.seq (LRel.step (kgB_bases K.L) (RelCT.mono (kpadWith_tr P (show 6 < 256 by decide))
      (fun x y h => ⟨KPadH.of h.1 hk hrate hpos, KPadH.of h.2.1 hk hrate hpos,
        h.eq (kChk_in hk), h.2.2.2⟩) fun _ _ _ => trivial)
    fun x Lx => WP.mono (kpadWith_ok P (show 6 < 256 by decide) (KPadH.of Lx hk hrate hpos))
      fun _ h => ⟨_, h.1⟩) ?_
  refine RelCT.seq (LRel.step (kgB_bases K.L) (RelCT.mono (ksqzWith_tr P hna) (fun x y h =>
      ⟨KSqzH.of h.1 hsq hrate, KSqzH.of h.2.1 hsq hrate, h.eq (kChk_in hk), h.eq hin, h.2.2.2⟩) fun _ _ _ => trivial)
    fun x Lx => WP.mono (ksqzWith_ok P hna (KSqzH.of Lx hsq hrate)) fun _ h => ⟨_, h.1⟩) ?_
  exact LRel.step (kgB_bases K.L) (trK W t₄) fun x Lx =>
    WP.mono (copy_okL Lx (dst := (.r13, 384 * K.L.k + K.L.ekLen + 32)) (src := (.r14, 32)) (n := 32) (by decide) W.f₄)
      fun _ h => ⟨_, h.1⟩

theorem tail_trL {kc : Impl.Sha3.X86_64.Stream.Callee} (P : Proof.Sha3.X86_64.Permutation) (hP : P.callee = kc) :
    RelCT isa (LRel kgR (kgW K.L)) (tail K kc hd) fun _ _ => True :=
  RelCT.mono (tail_trLR W Tl T P hP) (fun _ _ h => h) fun _ _ _ => trivial

end

section
variable {V : KgRep} {M : KMul} (W : KgWfB K.L) {i e : Nat} (F : RowWf K i e) {h : Nat}
include W F

/-- What a call of row `i` needs of its inputs. -/
abbrev RowRed (K : Kem16) (V : KgRep) (i : Nat) (s : State) : Prop :=
  VecReducedW 16 s.mem (pa s (kP K (K.L.k * i))) K.L.k ∧
    (∃ f : Nat → Poly, ∀ j < K.L.k, V.S s.mem (pa s (sc K.oSH) + BitVec.ofNat 64 (1024 * j)) (f j)) ∧
    ∃ g, V.E s.mem (pa s (ehP K i)) g

omit W in
/-- What a call of row `i` needs, once every `SampleNTT` so far succeeded. -/
theorem KH.redRow {σ s : State} (H : KH K V σ i e h s) (ho : allOk K.L.k (rhoK K.L σ) e) :
    RowRed K V i s :=
  ⟨fun j hj => (H.entry ho F.he hj).1,
    ⟨KPke.kgS K.L.p (kgD σ), fun j hj => by rw [pa_off]; exact H.sh j hj⟩, _, H.eh i F.hi (Nat.le_refl _)⟩

omit W F in
/-- The relation of two runs on entry to row `i`, after the test of `r15`. -/
abbrev RowRel (K : Kem16) (V : KgRep) (i e h : Nat) (x y : State) : Prop :=
  ∃ x₀ y₀, R K.L (KH K V · i e h) x₀ y₀ ∧ PPost x₀ x [] ∧ PPost y₀ y [] ∧
    (x₀.gpr .r15).setWidth 32 ≠ 0

theorem rowRel_of {x y : State} (H : RowRel K V i e h x y) :
    LRel kgR (kgW K.L) x y ∧ RowRed K V i x ∧ RowRed K V i y := by
  obtain ⟨x₀, y₀, ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, hx, hy, hne⟩ := H
  have hf := F.flg
  simp only [Bool.and_eq_true] at hf
  obtain ⟨hkc, hr⟩ := keepAll_spec hf.1
  have k₁ := h₁.keep W p₁ hx.b (hx.cs .r15 (by decide)) hkc hr hf.2
  have k₂ := h₂.keep W p₂ hy.b (hy.cs .r15 (by decide)) hkc hr hf.2
  have o₁ := r15_ok h₁.mat.r15 hne
  have o₂ : allOk K.L.k (rhoK K.L σ₂) e := by rw [← rho_pub pub]; exact o₁
  exact ⟨kc_lrel W p₁ p₂ pub k₁.kc k₂.kc, k₁.redRow F o₁, k₂.redRow F o₂⟩

theorem rowL_tr (hK : KgRowsOk V K.L M) : RelCT isa (RowRel K V i e h) (rowAt K M i) (LRel kgR (kgW K.L)) := by
  have hc := F.rw
  simp only [Bool.and_eq_true] at hc
  have hkr := hc.1
  unfold rowAt
  refine RelCT.postDep (RelCT.mono (kgRowAt_trL hK r13_na rbx_na rbx_na rbx_na hkr)
      (fun x y h => rowRel_of W F h) fun _ _ _ => trivial) (F := fun x x' => ∃ W, Post x x' W)
    (fun x y h => ?_) fun _ _ _ _ h ⟨_, hx⟩ ⟨_, hy⟩ => (rowRel_of W F h).1.post (kgB_bases K.L) hx.b hy.b
  obtain ⟨L, ⟨a₁, s₁, e₁⟩, ⟨a₂, s₂, e₂⟩⟩ := rowRel_of W F h
  exact ⟨WP.mono (kgRowAt_okL hK L.1 r13_na rbx_na rbx_na rbx_na hkr a₁ s₁ e₁) fun _ h => ⟨_, h.1⟩,
    WP.mono (kgRowAt_okL hK L.2.1 r13_na rbx_na rbx_na rbx_na hkr a₂ s₂ e₂) fun _ h => ⟨_, h.1⟩⟩

omit W F in
theorem r15_eq {x y : State} (H : R K.L (KH K V · i e h) x y) :
    (x.gpr .r15).setWidth 32 = (y.gpr .r15).setWidth 32 := by
  obtain ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ := H
  rw [h₁.mat.r15, h₂.mat.r15, rho_pub pub]

theorem rowIf_tr (hK : KgRowsOk V K.L M) :
    RelCT isa (R K.L (KH K V · i e h)) (ifOk (rowAt K M i)) (R K.L (KH K V · (i + 1) e h)) :=
  relInv (fun _ _ hp hs => rowIf_ok W hp F hK hs)
    (ifOk_tr (fun _ _ h => r15_eq h) (RelCT.mono (rowL_tr W F hK) (fun _ _ h => h) fun _ _ _ => trivial)
      fun _ _ _ => trivial)

end

/-! ## ML-KEM-768 -/

section
variable {V : KgRep} (W : KgH16Wf K) (T : KgH16T K)
include W T

/-- The rows, and `fin` after the last one (`hl`, `ht`). -/
theorem rowsThen_tr (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) {b : Nat → Prog isa}
    (hb : v.callee.batchHM16 = some b) {p : Prog isa} (hpb : v.callee.batchP16 = some p) {fin : Prog isa}
    {Q : State → State → Prop}
    (hl : ∀ σ s, (keyGenK K.L).pre σ → KH K V σ 2 9 5 s → WP isa fin s (Q σ))
    (ht : RelCT isa (R K.L (KH K V · 2 9 5)) fin fun _ _ => True) :
    RelCT isa (R K.L (KN K 0 2 (2 * K.L.k))) (KeyGenH16.rowsThen K v.callee b p fin) (R K.L Q) := by
  have Wb := W.toKgWfB
  unfold KeyGenH16.rowsThen
  refine RelCT.seq (relInv (I' := fun σ s => KG K σ 0 false s)
    (fun σ s hp hs => frag0_ok W hp v hpb hs) (frag0_tr W T v hpb)) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KG K σ 0 true s) (fun σ s hp hs => hzG_ok W hp hs) (hzG_tr W T)) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KG K σ (0 + 1) true s)
    (fun σ s hp hs => cbdP_ok W hp v.arith (N := 0) (by decide) hs) (cbdP_tr W v (N := 0) (by decide))) ?_
  refine RelCT.seq (relInv (I' := KP K 3)
    (fun _ _ hp hs => WP.mono (cbdP_ok W hp v.arith (N := 1) (by decide) hs) fun _ h => h.kp) (cbdP_tr W v (N := 1) (by decide))) ?_
  refine RelCT.seq (nttP_tr Wb W.nt hK) ?_
  refine RelCT.seq (rowIf_tr Wb W.r0 hK) ?_
  refine RelCT.seq (frag_tr Wb W.f1 T.c1 v hb) ?_
  refine RelCT.seq (rowIf_tr Wb W.r1 hK) ?_
  refine RelCT.seq (fragCopy_tr Wb W.f2 T.c2 T.y2 v hb) ?_
  exact relInv (I' := Q) hl ht

end

/-! ## ML-KEM-768 with eight Keccak states -/

theorem sB_pub {σ₁ σ₂ : State} (h : (keyGenK K.L).pub σ₁ σ₂) : sB K σ₂ = sB K σ₁ := by
  funext e k
  rw [sB, sB, rho_pub h]

section
variable {V : KgRep} (W : KgH8Wf K)
include W

theorem seedsQ_tr : RelCT isa (R K.L (KE K 0 0)) (seqR (fun k => seedAt k (k / 3) (k % 3)) 0 8) fun _ _ => True := by
  refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => RQ kgR (kgW K.L) ρ 3 0 0 x y) (Q := fun _ _ => True) fun ρ => ?_)
    (fun x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ⟨rhoK K.L σ₁, kc_lrel W.toKgWfB p₁ p₂ pub h₁.kc h₂.kc,
      ⟨h₁.sb, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨by rw [h₂.sb, rho_pub pub], fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    fun _ _ h => h
  have := seqR_tr (f := fun k => seedAt k ((0 + k) / 3) ((0 + k) % 3)) (R := fun k => RQ kgR (kgW K.L) ρ 3 0 k) 8 0 fun k _ hk =>
    seed_tr (kgB_bases K.L) (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hk]) (by omega_using []) (W.sd k (by omega_using [hk]))
  simp only [Nat.zero_add] at this
  exact RelCT.mono this (fun _ _ h => h) fun _ _ _ => trivial

theorem startQA_tr : RelCT isa (R K.L (KQ K 0 0)) (start16 0 (kP K 0) K.oW) fun _ _ => True :=
  rel2_of (half_tr S8.start_fn rfl (by decide) (P := (S4H16 (kP K 0) K.oW · 0)) (fun _ h => h) fun _ _ h hv _ k => s4_16Pre h hv k)
    fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => by
      have l := kc_lrel W.toKgWfB p₁ p₂ pub h₁.kc h₂.kc
      have s₂ := h₂.seed (b := 0) (by decide)
      rw [sB_pub pub] at s₂
      exact ⟨.of l.1 W.a, .of l.2.1 W.a, l.eq (inS W.a), l.eq (inA W.a), l.2.2.2, bytes136_eq (h₁.seed (b := 0) (by decide)) s₂⟩

theorem startQB_tr : RelCT isa (R K.L fun σ s => KQ K 0 0 σ s ∧ S8.Sq3 s.mem (pa s (wA K)) (sB K σ 0) 0)
    (start16 102 (kP K 3) (K.oW + 8192)) fun _ _ => True :=
  rel2_of (half_tr S8.start_fn rfl (by decide) (P := (S4H16 (kP K 3) (K.oW + 8192) · 102)) (fun _ h => h)
      fun _ _ h hv _ k => s4_16Pre h hv k) fun σ₁ σ₂ x y p₁ p₂ pub ⟨h₁, _⟩ ⟨h₂, _⟩ => by
    have l := kc_lrel W.toKgWfB p₁ p₂ pub h₁.kc h₂.kc
    have s₂ := h₂.seed (b := 3) (by decide)
    rw [sB_pub pub] at s₂
    exact ⟨.of l.1 W.b, .of l.2.1 W.b, l.eq (inS W.b), l.eq (inA W.b), l.2.2.2, bytes136_eq (h₁.seed (b := 3) (by decide)) s₂⟩

theorem squeezeQ_tr : RelCT isa (R K.L (KR K 0 0)) (squeezeP16 K.oW (oG + 32)) fun _ _ => True := by
  refine RelCT.mono (RelCT.exists_ (P := fun (ρ : {ρ : List Byte // ρ.length = 32}) (x y : State) =>
      (SqP K.oW (oG + 32) 32 x ∧ S8.Sq3 x.mem (pa x (wA K)) (sd4 ρ.1 3 0) 0 ∧ S8.Sq3 x.mem (pa x (wB K)) (sd4 ρ.1 3 3) 0) ∧
      (SqP K.oW (oG + 32) 32 y ∧ S8.Sq3 y.mem (pa y (wA K)) (sd4 ρ.1 3 0) 0 ∧ S8.Sq3 y.mem (pa y (wB K)) (sd4 ρ.1 3 3) 0) ∧
      x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp) (Q := fun _ _ => True) fun ρ =>
        squeezeP16_tr (sd4_length ρ.2 3 0) (sd4_length ρ.2 3 3)) ?_ fun _ _ h => h
  rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
  have l := kc_lrel W.toKgWfB p₁ p₂ pub h₁.kc h₂.kc
  have a₂ := h₂.a
  have b₂ := h₂.b
  rw [sB_pub pub] at a₂ b₂
  exact ⟨⟨rhoK K.L σ₁, rhoK_length h₁.toKE⟩, ⟨.of l.1 W.q, h₁.a, h₁.b⟩, ⟨.of l.2.1 W.q, a₂, b₂⟩, l.eq (inS W.a), l.2.2.2⟩

omit W in
theorem finQ_tr (Wb : KgWfB K.L) {cm : Bool} {I : State → State → Prop} {oa : Ptr} {oz b : Nat} (ho : 34 * b < 2 ^ 31) (hb : b + 4 ≤ 8)
    (hc : s4_16Chk (kgB K.L) (kgW K.L) oa oz (34 * b) = true) {e n : Nat}
    (hI : ∀ σ s, I σ s → KQ K e n σ s ∧ S8.Sq3 s.mem (pa s (sc oz)) (sB K σ b) 3) :
    RelCT isa (R K.L I) (fin3At (34 * b) oa oz cm) fun _ _ => True := by
  refine RelCT.mono (RelCT.exists_ (Q := fun _ _ => True) fun (B : Nat → List Byte) => fin3At_tr ho (B := B)) ?_ fun _ _ h => h
  rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
  obtain ⟨q₁, a₁⟩ := hI _ _ h₁
  obtain ⟨q₂, a₂⟩ := hI _ _ h₂
  have l := kc_lrel Wb p₁ p₂ pub q₁.kc q₂.kc
  have s₂ := q₂.seed hb
  rw [sB_pub pub] at a₂ s₂
  exact ⟨sB K σ₁ b, ⟨.of l.1 hc, q₁.seed hb, a₁⟩, ⟨.of l.2.1 hc, s₂, a₂⟩, l.eq (inS hc), l.eq (inA hc), l.2.2.2⟩

theorem six_tr {A : Arith} (hA : ArithOk A) {cm : Bool} : RelCT isa (R K.L (KE K 0 0)) (six K A cm) (R K.L (KE K 6 6)) := by
  unfold six
  refine RelCT.seq (relInv (fun _ _ hp h => seedsQ_ok W hp h) (seedsQ_tr W)) ?_
  refine RelCT.seq (relInv (fun _ _ hp h => startQA_ok W hp h) (startQA_tr W)) ?_
  refine RelCT.seq (relInv (fun _ _ hp h => startQB_ok W hp h.1 h.2) (startQB_tr W)) ?_
  refine RelCT.seq (relInv (fun _ _ hp h => squeezeQ_ok W hp h) (squeezeQ_tr W)) ?_
  refine RelCT.seq (seqR_tr (f := cbd8 K A) (R := fun N => R K.L (KT K N)) 6 0 fun N _ hN => by
    have hc := W.c N (by omega_using [hN])
    simp only [Bool.and_eq_true] at hc
    exact relInv (fun _ _ hp h => cbdQ_ok W hp hA (by omega_using [hN]) h) (rel2_of (cbd2_16At_trL hA rbx_na hc.1.1)
      fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_lrel W.toKgWfB p₁ p₂ pub h₁.kc h₂.kc)) ?_
  refine RelCT.seq (relInv (fun _ _ hp h => finQA_ok W hp h)
    (finQ_tr W.toKgWfB (b := 0) (by decide) (by decide) W.a (e := 0) (n := 6) fun _ _ h => ⟨h.toKQ, h.a⟩)) ?_
  exact relInv (fun _ _ hp h => finQB_ok W hp h.1 h.2) (finQ_tr W.toKgWfB (b := 3) (by decide) (by decide) W.b (e := 3) (n := 6) fun _ _ h => h)

/-- The rows, and `fin` after the last one (`hl`, `ht`). -/
theorem sixThen_tr (T : KgH8T K) (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) {b : Nat → Prog isa}
    (hb : v.callee.batchHM16 = some b) {fin : Prog isa} {Q : State → State → Prop}
    (hl : ∀ σ s, (keyGenK K.L).pre σ → KH K V σ 2 9 3 s → WP isa fin s (Q σ))
    (ht : RelCT isa (R K.L (KH K V · 2 9 3)) fin fun _ _ => True) :
    RelCT isa (R K.L (KE K 0 0)) (sixThen K v.callee b fin) (R K.L Q) := by
  have Wb := W.toKgWfB
  unfold sixThen
  obtain ⟨_, t⟩ := T.zT
  refine RelCT.seq (six_tr W v.arith) ?_
  refine RelCT.seq (relInv (I' := KP K 6) (fun σ s hp hs => KE.hz Wb hp W.hz (by rw [W.k3]; exact hs))
    (rel2_of (trK Wb t) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_lrel Wb p₁ p₂ pub h₁.kc h₂.kc)) ?_
  refine RelCT.seq (nttP_tr Wb W.nt hK) ?_
  refine RelCT.seq (rowIf_tr Wb W.r0 hK) ?_
  refine RelCT.seq (rowIf_tr Wb W.r1 hK) ?_
  refine RelCT.seq (fragCopy_tr Wb W.f2 T.c2 T.y2 v hb) ?_
  exact relInv (I' := Q) hl ht

end

/-! ## ML-KEM-1024 -/

section
variable {V : KgRep} (W : KgH1024Wf K)
include W

/-- What two runs before the first eight entries of `Â` have in common. -/
theorem KBk.rq {e e₀ : Nat} {x y : State} (h : R K.L (KBk K e) x y) :
    ∃ ρ, RQ kgR (kgW K.L) ρ K.L.k e₀ 0 x y := by
  obtain ⟨σ₁, _, p₁, p₂, pub, h₁, h₂⟩ := h
  exact ⟨KPke.kgRho K.L.p (kgD σ₁), kc_lrel W.toKgWfB p₁ p₂ pub h₁.a.kc h₂.a.kc,
    ⟨h₁.a.sb, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    ⟨h₂.a.sb.trans (rho_pub pub).symm, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

theorem quadK_tr {n : String} {c : Prog isa} (v : S16Ok c) {q : Nat} (hq : q < 2) :
    RelCT isa (R K.L (KBk K (4 * q))) (quad16 (n, c) K.L.k (4 * q) (kP K (4 * q)) (sc K.oW)) fun _ _ => True := by
  have k4 := W.k4
  have hc := W.q4 q hq
  simp only [Bool.and_eq_true] at hc
  exact RelCT.mono (RelCT.exists_ fun ρ => quad16_tr (ρ := ρ) v (kgB_bases K.L) (by omega_using [hq])
    (fun t ht => by rw [k4]; omega_using [hq, ht]) hc.1) (fun _ _ h => KBk.rq W h) fun _ _ h => h

theorem octK_tr {cm : Bool} : RelCT isa (R K.L (KBk K 0)) (oct16 4 0 (kP K 0) K.oW cm) fun _ _ => True := by
  have hc := W.o8
  simp only [Bool.and_eq_true] at hc
  exact RelCT.mono (RelCT.exists_ fun ρ => oct16_tr (ρ := ρ) (kgB_bases K.L) (.of hc.1) (by decide)
    (fun t ht => by omega_using [ht])) (fun _ _ h => by have := KBk.rq W (e₀ := 0) h; rwa [W.k4] at this) fun _ _ h => h

/-- The first eight entries of `Â`. -/
theorem first8_tr {cm : Bool} (s8 : Bool) {n : String} {c : Prog isa} (v : S16Ok c) :
    RelCT isa (R K.L (KBk K 0)) (first8 K s8 (n, c) cm) (R K.L (KBk K 8)) := by
  unfold first8
  split
  · exact relInv (fun _ _ hp hs => octK_ok W hp hs) (octK_tr W)
  · exact RelCT.seq
      (relInv (I' := KBk K 4) (fun _ _ hp hs => quadK_ok W hp v (q := 0) (by decide) hs) (quadK_tr W v (q := 0) (by decide)))
      (relInv (fun _ _ hp hs => quadK_ok W hp v (q := 1) (by decide) hs) (quadK_tr W v (q := 1) (by decide)))

/-- The rows after the first eight entries of `Â`, and `fin` after the last one (`hl`, `ht`). -/
theorem rows4Then_tr (T : KgH1024T K) (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) {b : Nat → Prog isa}
    (hb : v.callee.batchHM16 = some b) {fin : Prog isa} {Q : State → State → Prop}
    (hl : ∀ σ s, (keyGenK K.L).pre σ → KH K V σ 3 16 8 s → WP isa fin s (Q σ))
    (ht : RelCT isa (R K.L (KH K V · 3 16 8)) fin fun _ _ => True) :
    RelCT isa (R K.L (KN K 8 0 (2 * K.L.k))) (rows4Then K v.callee b fin) (R K.L Q) := by
  have Wb := W.toKgWfB
  unfold rows4Then
  obtain ⟨_, t⟩ := T.zT
  refine RelCT.seq (relInv (I' := KP K 8) (fun σ s hp hs => hzP_ok W hp hs)
    (rel2_of (trK Wb t) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_lrel Wb p₁ p₂ pub h₁.kc h₂.kc)) ?_
  refine RelCT.seq (nttP_tr Wb W.nt hK) ?_
  refine RelCT.seq (rowIf_tr Wb W.r0 hK) ?_
  refine RelCT.seq (rowIf_tr Wb W.r1 hK) ?_
  refine RelCT.seq (frag_tr Wb W.f2 T.c2 v hb) ?_
  refine RelCT.seq (frag_tr Wb W.f3 T.c3 v hb) ?_
  refine RelCT.seq (rowIf_tr Wb W.r2 hK) ?_
  refine RelCT.seq (fragCopy_tr Wb W.f4 T.c4 T.y4 v hb) ?_
  exact relInv (I' := Q) hl ht

end

end KeyGenH

end VG.Proof.MlKem.X86_64
