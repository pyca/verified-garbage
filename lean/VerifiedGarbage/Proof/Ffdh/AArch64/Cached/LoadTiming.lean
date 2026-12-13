module

public import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTDefs
public import VerifiedGarbage.Proof.Bignum.AArch64.PubSetup
public import VerifiedGarbage.Proof.Ffdh.AArch64.Cached.Const
public import VerifiedGarbage.Proof.Ffdh.AArch64.Cached.Copy
import VerifiedGarbage.Proof.Ffdh.AArch64.Cached.Header
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Impl.Bignum.AArch64.Core
meta import VerifiedGarbage.Impl.Ffdh.AArch64.Cached.Layout
meta import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
meta import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.TCB.AArch64.Isa

/-! Reuse native big-endian byte loading for the checked public domain and sampled scalar. -/
@[expose] public section
namespace VG.Proof.Ffdh.AArch64.Cached
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

theorem loadArray_ok {s : State} {B src : Addr} {Z w k a : Nat} {mi : BitVec 64} {bs : List Byte}
 (good : Good s B Z w mi) (room : slot w 8≤Z) (words : w=(k+7)/8) (positive : 0<k)
 (size : k<2^31) (array : a<8) (source : Src s B Z src bs) (length : bs.length=k)
 (pointer : s.gpr .x1=src) (count : s.gpr .x2=BitVec.ofNat 64 k) :
 WP isa (VG.Impl.Ffdh.AArch64.Cached.load a) s fun t =>
 Good t B Z w mi ∧ wv t.mem B (slot w a) w=Spec.Rsa.os2ip bs ∧ Arrays B w [a] s.mem t.mem ∧ Keep mmRegs s t := by
 have arrHdr : sArr a<32 := by unfold sArr;omega_using [array]
 unfold VG.Impl.Ffdh.AArch64.Cached.load
 rw [WP.seq_iff]
 refine WP.mono (WP.keep [.x8,.x12] (Q:=fun u =>u.gpr .x8=off B (slot w a) ∧ u.mem=s.mem) ?_ rfl rfl rfl) ?_
 · brun [good.x0,hdr_enc arrHdr,hdr_enc (show sW<32 by decide),
    good.scr.ld (d:=8*sArr a) (by have := hdr_lt_slot w 8 arrHdr;omega_using [room, this]),
    good.scr.ld (d:=8*sW) (by have := hdr_lt_slot w 8 (show sW<32 by decide);omega_using [room, this]),good.hdr.harr a array]
 · rintro u ⟨⟨dest,mem⟩,rest⟩
   have sourceU := source.congrK (fun x _ => by rw [mem]) rest
   have destW : u.gpr .x8=off B (slot ((k+7)/8) a) := by rw [words] at dest;exact dest
   refine WP.mono (loadArr_ok (good.scr.congr rest.wr) array (by rw [←words];exact room) sourceU
    length (by omega_using [positive]) size ((rest.gpr .x1 (by decide)).trans pointer)
    ((rest.gpr .x2 (by decide)).trans count) destW) ?_
   rintro t ⟨value,frame,keep⟩
   rw [←words,mem] at frame
   rw [←words] at value
   have totalRest : Keep mmRegs s t := (rest.trans keep).mono (by simp [mmRegs])
   exact ⟨good_after_arrays good frame totalRest ((totalRest.gpr .x0 (by simp [mmRegs])).trans good.x0),value,frame,totalRest⟩

end VG.Proof.Ffdh.AArch64.Cached

end

/-! ### `Ffdh.AArch64.Cached.CopyTiming`, which the modules that import this one used -/

section

/-! Native array copies share the established CRT constant-time proof. -/
@[expose] public section
namespace VG.Proof.Ffdh.AArch64.Cached
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64

theorem copy_ct {a b : Nat} (left : a<8) (right : b<8) {hc : VG.Taint.Hint VG.AArch64.Taint.T}
 (check : (taint.check (Taint.ofRegs [.x0]) (.block [ldh .x12 sW,ldh .x16 (sArr b),ldh .x17 (sArr a)]) hc).isSome=true) :
 RelCT isa (Two GoodW) (VG.Impl.Ffdh.AArch64.Cached.copy a b) (fun _ _ => True) := by
 change RelCT isa (Two GoodW) (seqs (VG.Impl.Rsa.AArch64.Crt.copyArr a b)) _
 exact copyArr_ct left right check

end VG.Proof.Ffdh.AArch64.Cached

end

end

/-! Big-endian array loading reveals pointers and lengths, never the loaded limbs. -/
@[expose] public section
namespace VG.Proof.Ffdh.AArch64.Cached
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64

structure LoadPublic where
 workspace : Ws
 src : Addr
 k : Nat

def LoadReady (p : LoadPublic) (s : State) : Prop :=
 GoodW p.workspace s ∧ s.gpr .x1=p.src ∧ s.gpr .x2=BitVec.ofNat 64 p.k

theorem load_ct {a : Nat} (array : a<8) {hc : VG.Taint.Hint VG.AArch64.Taint.T}
 (check : (taint.check (Taint.ofRegs [.x0]) (.block [ldh .x8 (sArr a),ldh .x12 sW]) hc).isSome=true) :
 RelCT isa (Two LoadReady) (VG.Impl.Ffdh.AArch64.Cached.load a) (fun _ _ =>True) := by
 unfold VG.Impl.Ffdh.AArch64.Cached.load
 refine RelCT.seq (two_piece (Ψ:=fun p s =>s.gpr .x8=off p.workspace.B (slot p.workspace.w a) ∧
  s.gpr .x12=BitVec.ofNat 64 p.workspace.w ∧ s.gpr .x1=p.src ∧ s.gpr .x2=BitVec.ofNat 64 p.k)
  [.x0] (fun _ s t hs ht =>pins_goodW _ s t hs.1 ht.1) check ?_)
  (two_taint [.x8,.x12,.x1,.x2] ?_ (by taint_decide))
 · rintro p s ⟨⟨mi,good,room⟩,ptr,len⟩
   brun [good.x0,hdr_enc (show sArr a<32 by unfold sArr;omega_using [array]),hdr_enc (show sW<32 by decide),
    header_read good room (show sArr a<32 by unfold sArr;omega_using [array]),header_read good room (show sW<32 by decide),
    good.hdr.harr a array,good.hdr.hw,ptr,len]
 · intro p s t hs ht r hr
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with rfl|rfl|rfl|rfl
   · exact hs.1.trans ht.1.symm
   · exact hs.2.1.trans ht.2.1.symm
   · exact hs.2.2.1.trans ht.2.2.1.symm
   · exact hs.2.2.2.trans ht.2.2.2.symm

end VG.Proof.Ffdh.AArch64.Cached
