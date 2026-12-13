module

public import VerifiedGarbage.Impl.AesGcm.AArch64.DirectGather.Medium
public import VerifiedGarbage.Proof.AesGcm.AArch64.Callee
public import VerifiedGarbage.Proof.AesGcm.AArch64.Crypt
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.LeafCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumFinish
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumStart
public import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.AesCcm.BytesAt
import VerifiedGarbage.Proof.AesGcm.ScratchGather
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Cmac.Stream
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Gcm.Compose
import VerifiedGarbage.Proof.Gcm.Short


/-! Entry and exit conditions for the medium gather keystream. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather
open VG VG.AArch64
open VG.Spec.Gcm (Block blockAt inc32)
open VG.Proof.Gcm (ksByte)

structure MediumKeysPre (W K : Addr) (R blocks : Nat) (s : State) : Prop where
  x19 : s.gpr .x19 = W
  x21 : s.gpr .x21 = K
  x22 : s.gpr .x22 = BitVec.ofNat 64 R
  x25 : s.gpr .x25 = BitVec.ofNat 64 (16*blocks)
  rounds : R=10 ∨ R=12 ∨ R=14
  bound : blocks ≤ 15
  wrap : W.toNat + 752 ≤ 2^64
  work : Covers [⟨W,752⟩] s.wr
  key : Covers [⟨K,240⟩] (s.rd++s.wr)
  apart : (⟨K,240⟩ : Region).Disjoint ⟨W,752⟩
  nonce0 : InRegions (s.rd++s.wr) (s.gpr .x23+BitVec.ofNat 64 0) 8
  nonce8 : InRegions (s.rd++s.wr) (s.gpr .x23+BitVec.ofNat 64 8) 4
  zero : ∀ i < blocks+1, blockAt s.mem (W+224+BitVec.ofNat 64 (16*i)) = 0

abbrev medD (W : Addr) := W+BitVec.ofNat 64 224
abbrev medS (W : Addr) := W+BitVec.ofNat 64 736
abbrev medKept := [Reg.x19,.x21,.x22,.x23,.x24,.x25,.x26]

structure MediumKeysPost (W K : Addr) (R blocks : Nat) (s t : State) : Prop where
  mask : blockAt t.mem (medD W) = ciphOf s.mem K R (Counters.jZero s)
  stream : ∀ k < 16*blocks, t.mem (W+240+BitVec.ofNat 64 k) = ksByte (ciphOf s.mem K R) (inc32 (Counters.jZero s)) k
  frame : Frame [⟨W,16⟩,⟨medD W,256⟩] s.mem t.mem
  kept : ∀ r ∈ medKept, t.gpr r = s.gpr r
  desc : t.gpr .x27 = s.gpr .x6
  count : t.gpr .x28 = s.gpr .x7
  sp : t.sp = s.sp
  rd : t.rd = s.rd
  wr : t.wr = s.wr

end VG.Proof.AesGcm.AArch64.DirectGather

end

/-! Permissions, padded inputs, and memory agreement for the bounded CTR-call leaf. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather.Mid
open VG VG.AArch64 VG.Proof.AesGcm.AArch64.Gather
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (zeros padLen)
open VG.WriteBytes
open VG.Impl.AesGcm.AArch64.DirectGather

abbrev size : Fin 753 := ⟨Medium.work,by decide⟩
abbrev base (s : State) := s.sp - BitVec.ofNat 64 Medium.work
abbrev scratch (s : State) : Region := ⟨base s,Medium.work⟩
abbrev LocalMem := Compact.LocalMem size
abbrev scratchArg := Compact.scratchArg size

structure Cursors (s t : State) : Prop where
  d : t.gpr .x2 = Dst s
  auth : t.gpr .x3 = base s + BitVec.ofNat 64 (textOff s)
  key : t.gpr .x1 = base s + 240
  ds : t.gpr .x6 = Src s
  n : t.gpr .x7 = s.gpr .x7

abbrev ghBase (s : State) := base s + BitVec.ofNat 64 Medium.authO

structure Header (s t : State) (len : Nat := L s) : Prop extends LocalMem s t where
  sp : t.sp = base s
  saved : SavedAt t.mem (base s) s
  x19 : t.gpr .x19 = base s
  x21 : t.gpr .x21 = K s
  x22 : t.gpr .x22 = s.gpr .x1
  x23 : t.gpr .x23 = Nn s
  x24 : t.gpr .x24 = BitVec.ofNat 64 (AL s)
  x25 : t.gpr .x25 = BitVec.ofNat 64 (16*((len+15)/16))
  x26 : t.gpr .x26 = BitVec.ofNat 64 len
  x6 : t.gpr .x6 = Src s
  x7 : t.gpr .x7 = s.gpr .x7

theorem aadInputAt {len : Nat} (hn : len ≤ 224) :
    (Medium.authO+224-16*((len+15)/16)) = Medium.authO + (224-16*((len+15)/16)) := by
  unfold Medium.authO
  omega

/-- The zeroed input after filling the AAD slot. The following bytes form
the padded ciphertext slot, and the last 16 bytes will hold the lengths. -/
theorem zeroAad_layoutAt {s : State} {m : Mem} {len : Nat} (hn : len ≤ 224) (hal : AL s ≤ 16)
    (hz : bytesAt m (ghBase s) 256 = zeros 256) :
    bytesAt (writeBytes m (base s + BitVec.ofNat 64 ((Medium.authO+224-16*((len+15)/16)))) (aadBytes s)) (ghBase s) 256 =
      zeros (16*(14-((len+15)/16))) ++ aadBytes s ++ zeros (16-AL s) ++ zeros (16*((len+15)/16)) ++ zeros 16 := by
  have bound : ((len+15)/16) ≤ 14 := by omega
  have al : (aadBytes s).length = AL s := Proof.AesCcm.length_bytesAt _ _ _
  rw [aadInputAt hn,← Offset.add_add,show 224-16*((len+15)/16) = 16*(14-((len+15)/16)) by omega]
  simpa only [al] using paddedAad (G := ghBase s) (k := 14) (b := ((len+15)/16))
    (aadBytes s) bound (by rw [al]; exact hal) (by decide) hz

abbrev aadLayout (s : State) (len : Nat := L s) := zeros (16*(14-((len+15)/16))) ++ aadBytes s ++
  zeros (16-AL s) ++ zeros (16*((len+15)/16)) ++ zeros 16

theorem Header.advance {s t u : State} {len : Nat} (h : Header s t len) {d n : Nat}
    (f : Frame [⟨base s + BitVec.ofNat 64 d,n⟩] t.mem u.mem)
    (low : 216 ≤ d) (high : d+n ≤ Medium.work)
    (g : ∀ r, r ∉ loopRegs → u.gpr r = t.gpr r) (sp : u.sp = t.sp)
    (rd : u.rd = t.rd) (wr : u.wr = t.wr) : Header s u len := by
  have subF : Frame [scratch s] t.mem u.mem := f.sub fun r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨_,List.mem_singleton_self _,Offset.sub_base _ high⟩
  refine ⟨⟨h.frame.trans subF,rd.trans h.rd,wr.trans h.wr⟩,sp.trans h.sp,h.saved.frame f ?_,
    (g _ (by decide)).trans h.x19,(g _ (by decide)).trans h.x21,(g _ (by decide)).trans h.x22,
    (g _ (by decide)).trans h.x23,(g _ (by decide)).trans h.x24,(g _ (by decide)).trans h.x25,
    (g _ (by decide)).trans h.x26,(g _ (by decide)).trans h.x6,(g _ (by decide)).trans h.x7⟩
  intro r hr; obtain rfl := List.mem_singleton.mp hr
  exact Offset.disjoint _ (.inl low) (by decide) (by change d+n ≤ 752 at high; omega)

theorem fillAad (early : Bool) {s z : State} {len : Nat} (hn : len ≤ 224) (hal : AL s ≤ 16)
    (ba : (scratch s).Disjoint (aR s)) (ar : Covers [aR s] (s.rd ++ s.wr))
    (hz : Header s z len) (z4 : z.gpr .x4 = Ad s)
    (z0 : bytesAt z.mem (ghBase s) 256 = zeros 256) :
    WP isa (Medium.aadWith early) z fun t =>
      Header s t len ∧ bytesAt t.mem (ghBase s) 256 = aadLayout s len ∧
        Frame [⟨base s+BitVec.ofNat 64 (Medium.authO+224-16*((len+15)/16)),AL s⟩] z.mem t.mem := by
  have al : (aadBytes s).length = AL s := Proof.AesCcm.length_bytesAt _ _ _
  have b6 : ((len+15)/16) ≤ 14 := by omega
  have asub : (⟨base s + BitVec.ofNat 64 (Medium.authO+224-16*((len+15)/16)), AL s⟩ : Region).Sub (scratch s) :=
    Offset.sub_base _ (by change 480+224-16*((len+15)/16)+AL s ≤ 752; omega)
  have ad : bytesAt z.mem (z.gpr .x4) (AL s) = aadBytes s := by
    rw [z4]; exact bytesAt_frame hz.frame (by simpa only [List.mem_singleton,forall_eq] using
      ba.symm) (by omega)
  refine (aadWith_ok early b6 z hz.x19 hz.x25 hz.x24 ?_).mono ?_
  · rw [z4]
    exact ⟨by omega,ar.trans hz.toLocalMem.read,
      covers_off hz.scratchWr (by change 480+224-16*((len+15)/16)+AL s ≤ 752; omega) (by decide),
      (ba.sub_left asub).symm⟩
  · intro t ⟨tm,tg,tsp,trd,twr⟩
    rw [ad] at tm
    have f : Frame [⟨base s+BitVec.ofNat 64 (Medium.authO+224-16*((len+15)/16)),AL s⟩] z.mem t.mem := by
      rw [tm]; apply writeBytes_frame
      rw [al]; exact Region.contains_self _ _
    refine ⟨hz.advance f (by change 216 ≤ 480+224-16*((len+15)/16); omega)
      (by change 480+224-16*((len+15)/16)+AL s ≤ 752; omega) tg tsp trd twr,?_,f⟩
    · rw [tm]; exact zeroAad_layoutAt hn hal z0

theorem authFilledFor {s : State} {m m' : Mem} {n : Nat} {D : Addr}
    (apart : (scratch s).Disjoint ⟨D,n⟩)
    (hn : n ≤ 224) (hal : AL s ≤ 16) (ct : List Byte) (hlen : ct.length = n)
    (f : Frame [(⟨D,n⟩ : Region),⟨base s + BitVec.ofNat 64 ((Medium.authO+240-16*((n+15)/16))),n⟩] m m')
    (b : bytesAt m (ghBase s) 256 = aadLayout s n)
    (v : bytesAt m' (base s + BitVec.ofNat 64 ((Medium.authO+240-16*((n+15)/16)))) (n) = ct) :
    bytesAt m' (ghBase s) 240 = zeros (16*(14-((n+15)/16))) ++ aadBytes s ++ zeros (16-AL s) ++ ct ++
      zeros (padLen (n)) := by
  let pre := zeros (16*(14-((n+15)/16))) ++ aadBytes s ++ zeros (16-AL s)
  have ha := Proof.AesCcm.length_bytesAt s.mem (Ad s) (AL s)
  change (aadBytes s).length = AL s at ha
  have hc : ((n+15)/16) ≤ 14 := by omega
  have hp : pre.length = 240-16*((n+15)/16) := by simp [pre,zeros,ha]; omega
  have pad : n + padLen (n) = 16 * ((n+15)/16) := by unfold padLen; omega
  have u := fillSlot (width := 240) (by decide) (m := m) (m' := m') (G := ghBase s) (dst := (⟨D,n⟩ : Region))
    pre (zeros (padLen (n))) ct
  have pos : ghBase s + BitVec.ofNat 64 pre.length = base s + BitVec.ofNat 64 ((Medium.authO+240-16*((n+15)/16))) := by
    rw [hp,ghBase,Offset.add_add]
    congr 2
    unfold Medium.authO; omega
  apply u
  · simpa only [pos,hlen] using f
  · exact apart.sub_left (Offset.sub_base _ (by decide))
  · simp [hp,hlen,zeros]; omega
  · rw [Proof.AesCcm.bytesAt_prefix _ _ (show 240 ≤ 256 by decide),b]
    have eq : aadLayout s n = (pre ++ zeros ct.length ++ zeros (padLen (n))) ++ zeros 16 := by
      change (pre ++ zeros (16*((n+15)/16))) ++ zeros 16 = _
      rw [List.append_assoc pre (zeros ct.length),show zeros ct.length ++ zeros (padLen (n)) = zeros (16*((n+15)/16)) by
        rw [zeros,zeros,zeros,List.replicate_append_replicate,hlen,pad]]
    rw [eq,List.take_left']
    simp [hp,zeros,hlen]; omega
  · simpa only [pos,hlen] using v

end VG.Proof.AesGcm.AArch64.DirectGather.Mid

end

/-! Compose the CTR call and direct fragment encryption inside the bounded gather frame. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather.Mid
open VG VG.AArch64 VG.Proof.AesGcm.AArch64.Gather VG.Impl.AesGcm.AArch64.DirectGather
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blockAt inc32 zeros)
open VG.AArch64.Scrub

theorem keyCipherAt {o s : State} (rounds : VG.Proof.AesGcm.AArch64.rounds (o.gpr .x1))
    (sk : (scratch o).Disjoint (kR .plain o)) (h : LocalMem o s) :
    ciphOf s.mem (K o) (o.gpr .x1).toNat = shortCipher o := by
  let n := (o.gpr .x1).toNat
  have small : n ≤ 14 := by rcases rounds with e|e|e <;> simp only [n,e] <;> decide
  have sub : (⟨K o,16*(n+1)⟩ : Region).Sub (kR .plain o) := Region.sub_prefix (by change 16*(n+1) ≤ 256; omega)
  unfold ciphOf
  rw [bytesAt_frame h.frame (by simpa only [List.mem_singleton,forall_eq] using
    (sk.symm.sub_left sub)) (by change 16*(n+1) ≤ 2^64; omega)]
  rfl

theorem keyNonceAt {o s : State} {len : Nat} (sn : (scratch o).Disjoint (nR o))
    (iv : NL o = 12) (h : Header o s len) :
    Counters.jZero s = shortJ0 o := by
  unfold Counters.jZero Counters.nonce shortJ0
  rw [h.x23,Proof.Gcm.j0_12 _ (by rw [Proof.Cmac.bytesAt_length,iv]),← iv]
  rw [bytesAt_frame h.frame (by simpa only [List.mem_singleton,forall_eq] using
    sn.symm) (Nat.le_of_lt (o.gpr .x3).isLt)]

end VG.Proof.AesGcm.AArch64.DirectGather.Mid
