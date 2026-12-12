module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedSecrets
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.EtaPack
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.EtaParse
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MaskThree
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMaskBytes
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.Arith

/-! # ML-DSA key generation on AArch64: the secrets, three polynomials at a time, are correct and constant time -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG.Proof.MlDsa.KeyGen (Small seedS seedS_eq bmax)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Spec.Sha3 (bytesAt)

/-! ## The seeds -/

/-- What follows the polynomial's number in seed `j`. -/
def tailLen (j : Nat) : Nat := if j<2 then 1 else 615
def tail (j : Nat) : List Byte :=
  if j<2 then [0] else 0 :: (Spec.Sha3.padding 136 Spec.Sha3.shakeSuffix 66++List.replicate 544 0)

/-- The seeds but for the polynomials' numbers. -/
structure Seeded (p : Params) (σ s : State) : Prop where
  rho : ∀j<3,bytesAt s.mem (pa s (sc (secretSlot j))) 64=rho'Of p σ
  tail : ∀j<3,bytesAt s.mem (pa s (sc (secretSlot j+65))) (tailLen j)=tail j

/-- After the numbers are set, from `r`. -/
structure Fed (p : Params) (σ : State) (r : Nat) (s : State) : Prop where
  ks : KSamp p σ (p.k*p.ℓ) r s
  sd : Seeded p σ s
  nr : ∀j<3,bytesAt s.mem (pa s (sc (secretSlot j+64))) 1=[BitVec.ofNat 8 (r+j)]

def tailChk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  (List.range 3).all fun j => keepB kgR (kgW p) ws (sc (secretSlot j+65)) (tailLen j)
def rhoChk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  (List.range 3).all fun j => keepB kgR (kgW p) ws (sc (secretSlot j)) 64

theorem all3 {f : Nat → Bool} (h : (List.range 3).all f=true) {j : Nat} (hj : j<3) : f j=true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

section
variable {p : Params} {S : Nat} {s s' : State} {ws : List (Ptr × Nat)} (L : Lay S kgR (kgW p) s) (hP : PPostB S s s' ws) {σ : State}
include L hP

theorem tail_keep (hc : tailChk p ws=true) (h : ∀j<3,bytesAt s.mem (pa s (sc (secretSlot j+65))) (tailLen j)=tail j) :
    ∀j<3,bytesAt s'.mem (pa s' (sc (secretSlot j+65))) (tailLen j)=tail j :=
  fun j hj => (L.keepBytes hP (all3 hc hj)).trans (h j hj)

theorem Seeded.keep (h : Seeded p σ s) (hc : tailChk p ws=true) (hr : rhoChk p ws=true) : Seeded p σ s' :=
  ⟨fun j hj => (L.keepBytes hP (all3 hr hj)).trans (h.rho j hj),tail_keep L hP hc h.tail⟩
end

theorem Fed.seed {p : Params} {σ s : State} {r : Nat} (h : Fed p σ r s) {j : Nat} (hj : j<3) :
    bytesAt s.mem (pa s (sc (secretSlot j))) (65+tailLen j)=rho'Of p σ++[BitVec.ofNat 8 (r+j)]++tail j := by
  rw [VG.Proof.MlKem.bytesAt_add _ _ 65,VG.Proof.MlKem.bytesAt_add _ _ 64 1,sc_add,sc_add,h.sd.rho j hj,h.nr j hj,h.sd.tail j hj]

theorem Fed.pair {p : Params} {σ s : State} {r : Nat} (h : Fed p σ r s) {j : Nat} (hj : j<2) (hr : r+j<256) :
    bytesAt s.mem (pa s (sc (1408+66*j))) 66=seedS (rho'Of p σ) (r+j) := by
  have e := h.seed (j := j) (by omega_using [hj])
  simp only [secretSlot,tailLen,tail,ite_eq_left hj] at e
  rw [e,seedS_eq _ hr,List.append_assoc]; rfl

theorem Fed.msg {p : Params} {σ s : State} {r : Nat} (h : Fed p σ r s) (hr : r+2<256) :
    bytesAt s.mem (pa s (sc 2048)) 680=MaskThree.seedMessage (seedS (rho'Of p σ) (r+2)) := by
  have e := h.seed (j := 2) (by decide)
  have hl : (rho'Of p σ).length=64 := by rw [← h.sd.rho 0 (by decide)]; exact VG.Proof.Sha3.bytesAt_length _ _ _
  simp only [secretSlot,tailLen,tail] at e
  refine e.trans ?_
  rw [MaskThree.seedMessage,Spec.Sha3.pad,seedS_eq _ hr,List.length_append,hl]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rfl

/-- One half of `ρ′`. The destination register was set before the two copies. -/
theorem secretCopyPart_ok {S : Nat} {p : Params} (hF : PFacts p) {s : State}
    (L : Lay S kgR (kgW p) s) {j b : Nat} (hj : j<3) (hb : b=0∨b=32)
    (hd : s.gpr .x10=pa s (sc (secretSlot j))) :
    WP isa (.block (VG.Impl.MlKem.AArch64.copy32 .x26 (oSB+b) .x10 b)) s fun t=>
      PPostB S s t [(sc (secretSlot j+b),32)] ∧ Keep [.x9] s t ∧
      bytesAt t.mem (pa s (sc (secretSlot j+b))) 32=bytesAt s.mem (pa s (sc (oSB+b))) 32 := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have hb8 : b%8=0 := by rcases hb with rfl|rfl <;> decide
  have hb32 : b≤32 := by omega_using [hb]
  have he : pa s (sc (secretSlot j))+BitVec.ofNat 64 b=pa s (sc (secretSlot j+b)) := sc_add _ _ _
  have hsep : sepB kgR (kgW p) (sc (oSB+b)) 32 (sc (secretSlot j+b)) 32=true := by layd
  have hread : inB (kgR++kgW p) (sc (oSB+b)) 32=true := by layd
  have hwrite : inB (kgW p) (sc (secretSlot j+b)) 32=true := by layd
  refine WP.mono (Proof.MlKem.AArch64.KeyGen.copy_ok (S := s.gpr .x26)
    (D := pa s (sc (secretSlot j))) (sb := .x26) (db := .x10) (so := oSB+b) (dO := b)
    (by decide) (by decide) (by dsimp only [oSB]; omega_using [hb]) ⟨hb8,by omega_using [hb]⟩
    (by rw [he]; change (⟨pa s (sc (oSB+b)),32⟩ : Region).Disjoint ⟨pa s (sc (secretSlot j+b)),32⟩; exact L.disj hsep) rfl hd
    (by change Covers [⟨pa s (sc (oSB+b)),32⟩] (s.rd++s.wr); exact L.cR hread) (by rw [he]; exact L.cW hwrite)) fun t ⟨ht,hf,hv⟩=>?_
  rw [he] at hf hv
  exact ⟨postB_of_keep ht (by decide) hf,ht,hv⟩

theorem secretCopy_ok {S : Nat} {p : Params} (hF : PFacts p) {s : State} (L : Lay S kgR (kgW p) s) {j : Nat} (hj : j<3) :
    WP isa (.block (secretCopy j)) s fun t=>
      PPostB S s t [(sc (secretSlot j),32),(sc (secretSlot j+32),32)] ∧ Keep [.x9,.x10] s t ∧
      bytesAt t.mem (pa t (sc (secretSlot j))) 64=bytesAt s.mem (pa s (sc oSB)) 64 := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  unfold secretCopy
  rw [List.append_assoc]
  refine lea_ok (by decide) _ fun s1 h1 e1=>?_
  have hP1 : PPostB S s s1 [] := postB_of_keep h1.keep (by decide)
    (by rw [h1.mem]; exact Frame.refl _ _)
  have L1:=L.post hP1
  rw [WP.block_append_iff]
  refine WP.mono (secretCopyPart_ok hF L1 hj (b := 0) (Or.inl rfl)
    (by rw [sc_pa hP1]; exact e1)) fun s2 ⟨hP2,hk2,hb2⟩=>?_
  have L2:=L1.post hP2
  refine WP.mono (secretCopyPart_ok hF L2 hj (b := 32) (Or.inr rfl)
    (by rw [hk2.get .x10,sc_pa hP2,sc_pa hP1]; exact e1)) fun t ⟨hP3,hk3,hb3⟩=>?_
  have hP23:=PPostB.trans hP2 hP3 (by simp) (ws := [(sc (secretSlot j),32),(sc (secretSlot j+32),32)])
    (by simp) (by simp)
  refine ⟨PPostB.trans hP1 hP23 (by simp) (by simp) (fun _ h=>h),
    ((h1.keep.trans hk2).trans hk3).mono (by simp),?_⟩
  rw [VG.Proof.MlKem.bytesAt_add t.mem _ 32 32,VG.Proof.MlKem.bytesAt_add s.mem _ 32 32,sc_add,sc_add]
  have hkeep : keepB kgR (kgW p) [(sc (secretSlot j+32),32)] (sc (secretSlot j)) 32=true := by layd
  have hsrc : keepB kgR (kgW p) [(sc (secretSlot j),32)] (sc (oSB+32)) 32=true := by layd
  have hlo:=L2.keepBytes hP3 hkeep
  have hhi:=L1.keepBytes hP2 hsrc
  simp only [sc_pa hP3,sc_pa hP2,sc_pa hP1,Nat.add_zero] at hlo hhi hb2 hb3 ⊢
  rw [hlo,hb2,hb3,hhi,h1.mem]

theorem secretInit_ok {p : Params} (hF : PFacts p) {S : Nat} {σ : State} (hp : kgPre p S σ) {r : Nat} (hr : r≤p.ℓ+p.k)
    {s : State} (h : KSamp p σ (p.k*p.ℓ) r s) :
    WP isa (.block secretInit) s fun t => KSamp p σ (p.k*p.ℓ) r t ∧ Seeded p σ t := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have L:=h.k1.kc.lay hF hp
  have cw : inB (kgW p) (sc 2048) 680=true := by layd
  unfold secretInit
  rw [WP.block_append_iff]
  refine WP.mono (MaskThree.zeroMessage_ok L (by decide) cw) fun s1 ⟨P1,z1,k1⟩ => ?_
  have h1:=h.keep hF hp P1 (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) (k1.gpr _ (by decide))
  have L1:=L.post P1
  rw [WP.block_append_iff]
  refine WP.mono (MaskThree.padSeed_ok L1 (by decide) cw) fun s2 ⟨P2,m2,k2⟩ => ?_
  have h2:=h1.keep hF hp P2 (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) (k2.gpr _ (by decide))
  have L2:=L1.post P2
  have t2 : bytesAt s2.mem (pa s2 (sc 2113)) 615=tail 2 := by
    rw [m2,sc_add,sc_add,sc_pa P2,← sc_add _ 2113 1,← sc_add _ 2113 70,VG.Proof.MlKem.bytesAt_writeW8 _ _ (by decide) (by decide),
      VG.Proof.MlKem.bytesAt_writeW8 _ _ (by decide) (by decide),sc_pa P1,← sc_add _ 2048 65,z1.bytes (by decide)]
    decide +kernel
  rw [WP.block_append_iff]
  refine WP.mono (setB_ok L2 (p := sc 1473) (v := 0) (by decide) (by layd) (by decide)) fun s3 ⟨P3,k3,m3⟩ => ?_
  have h3:=h2.keep hF hp P3 (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) (k3.gpr _ (by decide))
  have L3:=L2.post P3
  rw [WP.block_append_iff]
  refine WP.mono (setB_ok L3 (p := sc 1539) (v := 0) (by decide) (by layd) (by decide)) fun s4 ⟨P4,k4,m4⟩ => ?_
  have h4:=h3.keep hF hp P4 (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) (k4.gpr _ (by decide))
  have b1 (m : Mem) (a : Addr) (v : Byte) : bytesAt (m.writeW a v) a 1=[v] := by
    have e := VG.Proof.MlKem.bytesAt_writeW8 m a (i := 0) (len := 1) (by decide) (by decide) v
    rw [BitVec.add_zero] at e
    exact e
  have t4 : ∀j<3,bytesAt s4.mem (pa s4 (sc (secretSlot j+65))) (tailLen j)=tail j := fun j hj => by
    rcases (by omega_using [hj] : j=0∨j=1∨j=2) with rfl|rfl|rfl
    · refine (L3.keepBytes P4 (by layd)).trans ?_
      show bytesAt s3.mem (pa s3 (sc 1473)) 1=[0]
      rw [sc_pa P3,m3,b1]; rfl
    · show bytesAt s4.mem (pa s4 (sc 1539)) 1=[0]
      rw [sc_pa P4,m4,b1]; rfl
    · exact (L3.keepBytes P4 (by layd)).trans ((L2.keepBytes P3 (by layd)).trans t2)
  refine WP.mono (wp_range_flatMap (M := isa) (N := 3) (fun j t => KSamp p σ (p.k*p.ℓ) r t ∧
      (∀j<3,bytesAt t.mem (pa t (sc (secretSlot j+65))) (tailLen j)=tail j) ∧
      ∀i<j,bytesAt t.mem (pa t (sc (secretSlot i))) 64=rho'Of p σ) (fun j a hj ⟨ha,ta,ra⟩ => ?_) 3 (Nat.le_refl _) s4
      ⟨h4,t4,fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨ht,tt,rt⟩ => ⟨ht,rt,tt⟩
  have La:=ha.k1.kc.lay hF hp
  refine WP.mono (secretCopy_ok hF La hj) fun b ⟨Pb,kb,eb⟩ => ⟨ha.keep hF hp Pb (by unfold k1Chk kcChk; layd)
    (fun k hk=>by layd) (fun k hk=>by layd) (kb.gpr _ (by decide)),tail_keep La Pb (by unfold tailChk; layd) ta,fun i hi => ?_⟩
  by_cases e : i=j
  · rw [e,eb]; exact ha.k1.sb
  · exact (La.keepBytes Pb (by layd)).trans (ra i (by omega_using [hi, e]))

theorem secretNumbers_ok {p : Params} (hF : PFacts p) {S : Nat} {σ : State} (hp : kgPre p S σ) {r : Nat} (hr : r+3≤p.ℓ+p.k)
    {s : State} (h : KSamp p σ (p.k*p.ℓ) r s) (hs : Seeded p σ s) :
    WP isa (.block (secretNumbers r)) s (Fed p σ r) := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  refine WP.mono (wp_range_flatMap (M := isa) (N := 3) (fun j t => KSamp p σ (p.k*p.ℓ) r t ∧ Seeded p σ t ∧
      ∀i<j,bytesAt t.mem (pa t (sc (secretSlot i+64))) 1=[BitVec.ofNat 8 (r+i)]) (fun j a hj ⟨ha,sa,na⟩ => ?_) 3 (Nat.le_refl _) s
      ⟨h,hs,fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨ht,st,nt⟩ => ⟨ht,st,nt⟩
  have La:=ha.k1.kc.lay hF hp
  refine WP.mono (setB_ok La (p := sc (secretSlot j+64)) (v := r+j) (by layd) (by layd) (show Reg.x26∈keptRegs by decide)) fun b ⟨Pb,kb,mb⟩ =>
    ⟨ha.keep hF hp Pb (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) (kb.gpr _ (by decide)),
      sa.keep La Pb (by unfold tailChk; layd) (by unfold rhoChk; layd),fun i hi => ?_⟩
  by_cases e : i=j
  · have b1 := VG.Proof.MlKem.bytesAt_writeW8 a.mem (pa a (sc (secretSlot j+64))) (i := 0) (len := 1) (by decide) (by decide) (BitVec.ofNat 8 (r+j))
    rw [BitVec.add_zero] at b1
    rw [e,sc_pa Pb,mb,b1]; rfl
  · exact (La.keepBytes Pb (by layd)).trans (na i (by omega_using [hi, e]))

/-! ## The streams -/

/-- The bytes of `b` blocks of each stream. -/
structure Streams (p : Params) (σ : State) (r b : Nat) (s : State) : Prop where
  fed : Fed p σ r s
  raw : ∀j<3,bytesAt s.mem (pa s (sc (oR4 p+680*j))) (136*b)=H (seedS (rho'Of p σ) (r+j)) (136*b)

theorem streams_piece {p : Params} (hF : PFacts p) {S r b : Nat} (h48 : 48 ≤ S) (hr : r+3≤p.ℓ+p.k) (hb : b=2∨b=4) (sha3 : Bool) :
    Piece p S (Fed p · r) (Streams p · r b) (callAt (Impl.MlDsa.AArch64.Optimized.MaskThree.name sha3) (Impl.MlDsa.AArch64.Optimized.MaskThree.code sha3)
      (MaskThree.callArgs 1408 2048 (oR4 p) 2736 b)) := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have b1 : 1≤b := by omega_using [hb]
  have b5 : b≤5 := by omega_using [hb]
  have hc : MaskThree.callChk kgR (kgW p) 1408 2048 (oR4 p) 2736=true := by layd
  refine ⟨fun σ s hp h => ?_,rel_of (MaskThree.call_tr (Q := fun x y => Lay S kgR (kgW p) x ∧ Lay S kgR (kgW p) y ∧ x.gpr .x26=y.gpr .x26 ∧ x.sp=y.sp) hc sha3 (by omega) b1 b5 fun _ _ h => h)
    fun _ _ _ _ p₁ p₂ pub h₁ h₂ => ?_⟩
  · have L:=h.ks.k1.kc.lay hF hp
    refine WP.mono (MaskThree.call_ok L hc sha3 (by omega) b1 b5) fun u ⟨P,h2,h3,_,h24⟩ =>
      ⟨⟨h.ks.keep hF hp P (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) h24,
        h.sd.keep L P (by unfold tailChk; layd) (by unfold rhoChk; layd),fun j hj => (L.keepBytes P (by layd)).trans (h.nr j hj)⟩,
        fun j hj => ?_⟩
    have e66 : ∀j<3,(seedS (rho'Of p σ) (r+j)).length=66 := fun j hj => by
      rw [seedS_eq _ (by omega_using [hr,hl,hk,hj]),List.length_append,← h.sd.rho 0 (by decide),VG.Proof.Sha3.bytesAt_length]; rfl
    rcases (by omega_using [hj] : j<2∨j=2) with hj|rfl
    · have g := h2 j hj
      rw [h.pair hj (by omega_using [hr,hl,hk,hj])] at g
      exact ResidentMask.stream_bytes (by rcases hb with rfl|rfl <;> rfl) (e66 j (by omega_using [hj])) g
    · rw [h.msg (by omega_using [hr,hl,hk])] at h3
      exact MaskThree.third_bytes (by rcases hb with rfl|rfl <;> rfl) (by omega_using [hb]) (e66 2 (by decide)) h3
  · have T:=kc_two hF p₁ p₂ pub h₁.ks.k1.kc h₂.ks.k1.kc
    exact ⟨T.lx,T.ly,T.x26.2 _ (by simp),T.same.2⟩

/-! ## The polynomials -/

/-- The half-bytes that `x` is of, polynomial `i` of a group. -/
def Halves (p : Params) (s : State) (i : Nat) (x : IPoly) : Prop :=
  ∀k : Fin 256,x[k]=EtaParse.coeffI p.η (s.mem (pa s (sc (2736+256*i))+BitVec.ofNat 64 k)).toNat

/-- Polynomial `r + i` is small, and is that of the standard if `b` blocks are enough for it; if not,
`RejBoundedPoly` fails within them. -/
structure Fresh (p : Params) (σ : State) (r b : Nat) (s : State) (i : Nat) (x : IPoly) : Prop where
  buf : Halves p s i x
  is : PolyIs s.mem (pa s (sP p (r+i))) (toRq x)
  small : Small p.η x
  some : EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*b))=true →
    rejBoundedPoly p.η (136*b) (seedS (rho'Of p σ) (r+i))=some x
  none : EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*b))=false →
    ∀B≤136*b,rejBoundedPoly p.η B (seedS (rho'Of p σ) (r+i))=none

/-- The polynomials from `r` on; `x0` is 1 if `b` blocks were enough for all three, and 0 if not. -/
structure Parsed (p : Params) (σ : State) (r b : Nat) (s : State) : Prop where
  fed : Fed p σ r s
  ex : ∃fresh : Nat → IPoly,∀i<3,Fresh p σ r b s i (fresh i)
  x0 : s.gpr .x0=if (List.range 3).all fun i => EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*b)) then 1#64 else 0#64

theorem all3_congr {f g : Nat → Bool} (h : ∀i<3,f i=g i) : (List.range 3).all f=(List.range 3).all g := by
  show (f 0 && (f 1 && (f 2 && true)))=(g 0 && (g 1 && (g 2 && true)))
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide)]

theorem choose3 {α : Type} [Inhabited α] {P : Nat → α → Prop} (h : ∀i<3,∃x,P i x) : ∃f : Nat → α,∀i<3,P i (f i) := by
  classical
  refine ⟨fun i => if hi : i<3 then (h i hi).choose else default,fun i hi => ?_⟩
  show P i (dite _ _ _)
  rw [dite_eq_left hi]
  exact (h i hi).choose_spec

theorem eta24 {p : Params} (hF : PFacts p) : p.η=2∨p.η=4 := by
  rcases hF.eta with h|h; exact Or.inl h.1; exact Or.inr h.1

theorem secretPoly_add (p : Params) (r i : Nat) : oP (p.k*p.ℓ+r)+1024*i=oP (p.k*p.ℓ+(r+i)) := by
  unfold oP; omega_using []

theorem parsed_piece {p : Params} (hF : PFacts p) {S r b : Nat} (hr : r+3≤p.ℓ+p.k) (hb : b=2∨b=4) :
    Piece p S (Streams p · r b) (Parsed p · r b) (callAt secretParse Impl.MlDsa.AArch64.Optimized.EtaParse.code
      (EtaParse.callArgs (oR4 p) (oP (p.k*p.ℓ+r)) 2736 (b*136/16) p.η)) := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have hc : EtaParse.callChk kgR (kgW p) (oR4 p) (oP (p.k*p.ℓ+r)) 2736=true := by layd
  have b1 : 1≤b*136/16 := by omega_using [hb]
  have b5 : b*136/16≤42 := by omega_using [hb]
  have e16 : 16*(b*136/16)=136*b := by rcases hb with rfl|rfl <;> rfl
  refine ⟨fun σ s hp h => ?_,rel_of (EtaParse.call_tr (Q := fun x y => Lay S kgR (kgW p) x ∧ Lay S kgR (kgW p) y ∧ x.gpr .x26=y.gpr .x26 ∧ x.sp=y.sp ∧
      ∀i<3,EtaParse.Same p.η x.mem y.mem (pa x (sc (oR4 p+680*i))) (16*(b*136/16))) hc secretParse b1 b5 (eta24 hF) fun _ _ h => h)
    fun _ _ _ _ p₁ p₂ pub h₁ h₂ => ?_⟩
  · have L:=h.fed.ks.k1.kc.lay hF hp
    refine WP.mono (EtaParse.call_ok L hc secretParse b1 b5 (eta24 hF)) fun u ⟨P,ho,h0,h24⟩ =>
      ⟨⟨h.fed.ks.keep hF hp P (by unfold k1Chk kcChk; layd) (fun k hk=>by lay) (fun k hk=>Bool.and_eq_true_iff.mpr ⟨by lay,by layd⟩) h24,
        h.fed.sd.keep L P (by unfold tailChk; layd) (by unfold rhoChk; layd),fun j hj => (L.keepBytes P (by layd)).trans (h.fed.nr j hj)⟩,
        ?_,?_⟩
    · refine choose3 (α := IPoly) fun i hi => ?_
      have g := ho i hi
      rw [EtaParse.inBytes,e16,h.raw i hi,secretPoly_add] at g
      obtain ⟨x,h1,h2,h0,h3,h4⟩ := g.poly (eta24 hF)
      exact ⟨x,h0,h1,h2,h3,h4⟩
    · rw [h0]
      have e : ∀i<3,EtaParse.enough p.η (EtaParse.inBytes s (oR4 p) (b*136/16) i)=
          EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*b)) := fun i hi => by
        rw [EtaParse.inBytes,e16,h.raw i hi]
      rw [all3_congr e]
  · have T:=kc_two hF p₁ p₂ pub h₁.fed.ks.k1.kc h₂.fed.ks.k1.kc
    have e28 := T.x26.2 _ (List.mem_singleton_self _)
    refine ⟨T.lx,T.ly,e28,T.same.2,fun i hi => ?_⟩
    rw [e16]
    refine EtaParse.same_of_leak (eta24 hF) (rej_pub pub (r := r+i) (by omega_using [hr,hi])) (by omega_using [hb]) (h₁.raw i hi) ?_
    exact (congrArg (fun x => bytesAt _ (x+_) _) e28).trans (h₂.raw i hi)

/-! ## A group -/

/-- The result says whether the polynomials from `r` on are those of the standard. -/
structure Grouped (p : Params) (σ : State) (r : Nat) (s : State) : Prop where
  fed : Fed p σ r s
  ex : ∃fresh : Nat → IPoly,(∀i<3,PolyIs s.mem (pa s (sP p (r+i))) (toRq (fresh i)) ∧ Small p.η (fresh i) ∧ Halves p s i (fresh i)) ∧
    ((s.gpr .x0=1 ∧ ∃B : Bounds,∀i<3,rejBoundedPoly p.η B.rejBounded (seedS (rho'Of p σ) (r+i))=some (fresh i)) ∨
     (s.gpr .x0=0 ∧ ∃i<3,rejBoundedPoly p.η minBounds.rejBounded (seedS (rho'Of p σ) (r+i))=none))

theorem Parsed.ok {p : Params} {σ s : State} {r b : Nat} (h : Parsed p σ r b s) (hb : b=4 ∨ s.gpr .x0≠0) : Grouped p σ r s := by
  obtain ⟨fresh,hs⟩ := h.ex
  refine ⟨h.fed,fresh,fun i hi => ⟨(hs i hi).is,(hs i hi).small,(hs i hi).buf⟩,?_⟩
  have e0 := h.x0
  by_cases ha : ((List.range 3).all fun i => EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*b)))=true
  · rw [ite_eq_left ha] at e0
    exact .inl ⟨e0,⟨0,136*b,0,0⟩,fun i hi => (hs i hi).some (all3 ha hi)⟩
  · rw [ite_eq_right ha] at e0
    have hb : b=4 := hb.resolve_right fun h => h e0
    obtain ⟨i,hi,he⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr ha)
    have hi := List.mem_range.mp hi
    exact .inr ⟨e0,i,hi,(hs i hi).none (Bool.eq_false_iff.mpr he) _ (by rw [hb]; decide)⟩

theorem try_piece {p : Params} (hF : PFacts p) {S r b : Nat} (h48 : 48 ≤ S) (hr : r+3≤p.ℓ+p.k) (hb : b=2∨b=4) (c : Impl.Sha3.AArch64.Callee) :
    Piece p S (Fed p · r) (Parsed p · r b) (secretTry c p r b) :=
  (streams_piece hF h48 hr hb c.pairedSha3).seq (parsed_piece hF hr hb)

theorem retry_piece {p : Params} (hF : PFacts p) {S r : Nat} (h48 : 48 ≤ S) (hr : r+3≤p.ℓ+p.k) (c : Impl.Sha3.AArch64.Callee) :
    Piece p S (Parsed p · r 2) (Grouped p · r) (.ite (.zero .x .x0) (secretTry c p r 4) (.block [])) := by
  have T := try_piece (S := S) hF h48 hr (.inr rfl) c
  have ev (s : State) : isa.eval (.zero .x .x0) s=some (s.gpr .x0==0) := rfl
  refine ⟨fun σ s hp h => WP.ite (s.gpr .x0==0) (ev s) (fun _ => WP.mono (T.ok σ s hp h.fed) fun _ h => h.ok (.inl rfl))
    fun h0 => WP.block_nil (h.ok (.inr (by simpa using h0))),RelCT.ite ?_ ?_ ?_⟩
  · rintro s t ⟨σ,τ,_,_,pub,hs,ht⟩
    have e : ∀i<3,EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*2))=
        EtaParse.enough p.η (H (seedS (rho'Of p τ) (r+i)) (136*2)) := fun i hi =>
      EtaParse.enough_of_leak (eta24 hF) (rej_pub pub (by omega_using [hr,hi])) (by decide)
    rw [ev,ev,hs.x0,ht.x0,all3_congr e]
  · exact RelCT.mono T.tr (fun _ _ ⟨⟨σ,τ,p₁,p₂,pub,hs,ht⟩,_⟩ => ⟨σ,τ,p₁,p₂,pub,hs.fed,ht.fed⟩) fun _ _ _ => trivial
  · exact block_nomem_tr fun _ hi _ => absurd hi List.not_mem_nil

/-! ## All of them -/

/-- Fewer polynomials. -/
theorem _root_.VG.Proof.MlDsa.AArch64.KeyGen.KSamp.down {p : Params} {σ s : State} {e r r' : Nat} (h : KSamp p σ e r s) (hr : r'≤r) : KSamp p σ e r' s := by
  obtain ⟨A,P,hA,hP,hg⟩ := h.ex
  refine ⟨h.k1,A,P,hA,fun i hi => hP i (Nat.lt_of_lt_of_le hi hr),?_⟩
  rcases hg with ⟨hv,B,ha,hs⟩|hg
  · exact .inl ⟨hv,B,ha,fun i hi => hs i (Nat.lt_of_lt_of_le hi hr)⟩
  · exact .inr hg

def secretUpdate (r : Nat) (old fresh : Nat → IPoly) (i : Nat) : IPoly := if r≤i then fresh (i-r) else old i

/-- What holds between the groups. -/
abbrev GI (p : Params) (r : Nat) (σ s : State) : Prop := KSamp p σ (p.k*p.ℓ) r s ∧ Seeded p σ s

/-- The group's polynomials are there, but not in `sk` yet. -/
structure Joined (p : Params) (σ : State) (r : Nat) (s : State) : Prop where
  k1 : K1 p σ s
  sd : Seeded p σ s
  ex : ∃ (A : Nat → Poly) (T : Nat → IPoly),(∀e'<p.k*p.ℓ,PolyIs s.mem (pa s (aP e')) (A e')) ∧
    (∀r'<r+3,PolyIs s.mem (pa s (sP p r')) (toRq (T r')) ∧ Small p.η (T r')) ∧
    (∀r'<r,bytesAt s.mem (pa s (.x27,128+lenS p*r')) (lenS p)=bitPack (T r') p.η p.η) ∧
    (∀i<3,Halves p s i (T (r+i))) ∧ Good p σ (p.k*p.ℓ) (r+3) A T (s.gpr .x24)

theorem Grouped.and_ok {p : Params} (hF : PFacts p) {S : Nat} {σ : State} (hp : kgPre p S σ) {r : Nat} (hr : r+3≤p.ℓ+p.k)
    {s : State} (h : Grouped p σ r s) : WP isa (.block and24) s (Joined p σ r) := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have L:=h.fed.ks.k1.kc.lay hF hp
  refine WP.mono (and24_ok s) fun t ⟨ht,hv⟩ => ?_
  have P : PPostB S s t [] := postB_of_keep ht.keep (by decide) (by rw [ht.mem]; exact Frame.refl _ _)
  obtain ⟨A,old,hA,hS,hG⟩ := h.fed.ks.ex
  obtain ⟨fresh,hs,ho⟩ := h.ex
  refine ⟨h.fed.ks.k1.step hF hp P (by unfold k1Chk kcChk; layd),h.fed.sd.keep L P (by unfold tailChk; layd) (by unfold rhoChk; layd),
    A,secretUpdate r old fresh,fun i hi=>L.keepPoly P (by layd) (hA i hi),fun i hi=>?_,fun i hi=>?_,fun i hi=>?_,?_⟩
  · unfold secretUpdate
    by_cases hir : r≤i
    · rw [ite_eq_left hir]
      have g := hs (i-r) (by omega_using [hi,hir])
      rw [show r+(i-r)=i by omega_using [hir]] at g
      exact ⟨L.keepPoly P (by lay) g.1,g.2.1⟩
    · rw [ite_eq_right hir]
      exact ⟨L.keepPoly P (by lay) (hS i (by omega_using [hir])).1,(hS i (by omega_using [hir])).2.1⟩
  · unfold secretUpdate
    rw [ite_eq_right (by omega_using [hi]),P.pa (show Reg.x27∈keptRegs by decide),ht.mem]
    exact (hS i hi).2.2
  · unfold secretUpdate
    rw [ite_eq_left (Nat.le_add_right r i),show r+i-r=i by omega_using []]
    intro k
    rw [sc_pa P,ht.mem]
    exact (hs i hi).2.2 k
  · rcases ho with ⟨e0,B,hB⟩|⟨e0,i,hi,hf⟩
    · rcases hG with ⟨hv1,C,ha,hb⟩|⟨hv0,hf⟩
      · refine .inl ⟨by rw [hv,hv1,e0]; decide,bmax C B,fun i hi => VG.Proof.MlDsa.KeyGen.rejNTTPoly_mono
          (VG.Proof.MlDsa.KeyGen.Bounds.le_max_left C B).rejNTT (ha i hi),fun i hi => ?_⟩
        unfold secretUpdate
        by_cases hir : r≤i
        · have g := VG.Proof.MlDsa.KeyGen.rejBoundedPoly_mono
            (VG.Proof.MlDsa.KeyGen.Bounds.le_max_right C B).rejBounded (hB (i-r) (by omega_using [hi,hir]))
          rw [show r+(i-r)=i by omega_using [hir]] at g
          rw [ite_eq_left hir]; exact g
        · rw [ite_eq_right hir]
          exact VG.Proof.MlDsa.KeyGen.rejBoundedPoly_mono
            (VG.Proof.MlDsa.KeyGen.Bounds.le_max_left C B).rejBounded (hb i (by omega_using [hir]))
      · exact .inr ⟨by rw [hv,hv0,e0]; decide,hf⟩
    · exact .inr ⟨by rw [hv,e0]; rcases good_01 hG with h|h <;> rw [h] <;> decide,
        VG.Proof.MlDsa.KeyGen.keyGenInternal_none_S (by omega_using [hr,hi]) hf⟩

theorem lenS_wd {p : Params} (hF : PFacts p) : lenS p=32*EtaPack.wd p.η := by
  rcases hF.eta with ⟨h,e⟩|⟨h,e⟩ <;> rw [e,h] <;> rfl

theorem packGroup_piece {p : Params} (hF : PFacts p) {S r : Nat} (hr : r+3≤p.ℓ+p.k) :
    Piece p S (Joined p · r) (GI p (r+3)) (callAt (secretPack p.η) (Impl.MlDsa.AArch64.Optimized.EtaPack.code p.η)
      (EtaPack.callArgs (sc 2736) (.x27,128+lenS p*r))) := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have hc : EtaPack.callChk kgR (kgW p) p.η (sc 2736) (.x27,128+lenS p*r)=true := by layd
  have hw : 128+lenS p*r+EtaPack.size p.η≤p.skLen := by layd
  refine ⟨fun σ s hp h => ?_,rel_of (EtaPack.call_tr (kgOk p) (eta24 hF) hc (secretPack p.η) (Q := Two p S) fun _ _ h => ⟨h.lx,h.ly,h.same⟩)
    fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.k1.kc h₂.k1.kc⟩
  have L:=h.k1.kc.lay hF hp
  refine WP.mono (EtaPack.call_ok L (eta24 hF) hc (secretPack p.η)) fun u ⟨P,h24,hq⟩ => ?_
  obtain ⟨A,T,hA,hT,hb,hf,hG⟩ := h.ex
  refine ⟨⟨h.k1.step hF hp P (by unfold k1Chk kcChk; layd),A,T,fun i hi => L.keepPoly P (by lay) (hA i hi),
    fun i hi => ⟨L.keepPoly P (by layd) (hT i hi).1,(hT i hi).2,?_⟩,by rw [h24]; exact hG⟩,h.sd.keep L P (by unfold tailChk; layd) (by unfold rhoChk; layd)⟩
  by_cases hir : i<r
  · exact (L.keepBytes P (by layd)).trans (hb i hir)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hir)
    have hj : j<3 := by omega_using [hi]
    have g := hq j hj (T (r+j)) fun k => by rw [sc_add]; exact hf j hj k
    rw [← lenS_wd hF] at g
    rw [P.pa (show Reg.x27∈keptRegs by decide),← g,pa,pa,BitVec.add_assoc,← BitVec.ofNat_add,Nat.mul_add,Nat.add_assoc]

theorem group_piece {p : Params} (hF : PFacts p) {S r r' : Nat} (h48 : 48 ≤ S) (hr : r+3≤p.ℓ+p.k) (h' : r≤r') (c : Impl.Sha3.AArch64.Callee) :
    Piece p S (GI p r') (GI p (r+3)) (secretGroup c p r) := by
  have hn : Piece p S (GI p r') (Fed p · r) (.block (secretNumbers r)) := by
    refine ⟨fun σ s hp h => secretNumbers_ok hF hp hr (h.1.down h') h.2,?_⟩
    have hc : ∃h,(taint.check (Taint.ofRegs [.x26]) (.block (secretNumbers r)) h).isSome=true := ⟨.block [],by with_unfolding_all rfl⟩
    obtain ⟨_,hc⟩ := hc
    exact rel_of (taintRel [.x26] (fun _ _ h=>Two.x26 h) hc) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.1.k1.kc h₂.1.k1.kc
  exact hn.seq ((try_piece hF h48 hr (.inl rfl) c).seq ((retry_piece hF h48 hr c).seq
    (Piece.seq ⟨fun σ s hp h => h.and_ok hF hp hr,block_nomem_tr fun i hi _ => by
      simp only [and24,List.mem_singleton] at hi; subst i; rfl⟩ (packGroup_piece hF hr))))

theorem init_piece {p : Params} (hF : PFacts p) {S : Nat} : Piece p S (KSamp p · (p.k*p.ℓ) 0) (GI p 0) (.block secretInit) := by
  refine ⟨fun σ s hp h => secretInit_ok hF hp (Nat.zero_le _) h,?_⟩
  have hc : ∃h,(taint.check (Taint.ofRegs [.x26]) (.block secretInit) h).isSome=true := ⟨.block [],by with_unfolding_all rfl⟩
  obtain ⟨_,hc⟩ := hc
  exact rel_of (taintRel [.x26] (fun _ _ h=>Two.x26 h) hc) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.k1.kc h₂.k1.kc

theorem secrets_piece (c : Impl.Sha3.AArch64.Callee) {p : Params} (hF : PFacts p) (S : Nat) (h48 : 48 ≤ S) :
    Piece p S (KSamp p · (p.k*p.ℓ) 0) (KSamp p · (p.k*p.ℓ) (p.ℓ+p.k)) (secretsWith c p) := by
  have hN : 3≤p.ℓ+p.k := by rcases hF.mem with rfl|rfl|rfl <;> decide
  refine (init_piece hF).seq ((Piece.seqR (I := fun g => GI p (min (3*g) (p.ℓ+p.k))) ((p.ℓ+p.k+2)/3) 0 fun g _ hg => ?_).mono
    (fun _ _ _ h => by simpa using h) fun _ _ _ h => ?_)
  · have e : min (3*(g+1)) (p.ℓ+p.k)=secretFirst p g+3 := by unfold secretFirst; omega_using [hN]
    rw [e]
    exact group_piece hF h48 (by unfold secretFirst; omega_using [hN]) (by unfold secretFirst; omega_using [hN]) c
  · rw [show min (3*(0+(p.ℓ+p.k+2)/3)) (p.ℓ+p.k)=p.ℓ+p.k by omega_using []] at h
    exact h.1

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized
