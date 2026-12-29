module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.AesGcm.X86.Contiguous
public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.AesGcm.X86.DirectGather.Crypt
public import VerifiedGarbage.Proof.AesGcm.X86.Fn
public import VerifiedGarbage.Proof.AesGcm.X86.Gather.LoopCT
public import VerifiedGarbage.Proof.AesGcm.X86.Open
public import VerifiedGarbage.Proof.AesGcm.X86.Scrub
public import VerifiedGarbage.Proof.Framework.X86.AllocFrame
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86.Rel2
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
import VerifiedGarbage.Proof.AesGcm.Local
public import VerifiedGarbage.Spec.Gcm.Contiguous
import VerifiedGarbage.Proof.AesGcm.CtxFrame
import VerifiedGarbage.Proof.AesGcm.X86.DirectGather.CryptCT
import VerifiedGarbage.Proof.AesGcm.X86.Loops
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.Scrub
import VerifiedGarbage.Proof.Gcm.Compose
import VerifiedGarbage.Proof.Gcm.Stream
meta import VerifiedGarbage.Impl.AesGcm.X86
meta import VerifiedGarbage.Impl.AesGcm.X86.Contiguous
meta import VerifiedGarbage.Proof.AesGcm.X86.Scrub
meta import VerifiedGarbage.Proof.Framework.X86.RelCT
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Framework.X86.Taint
meta import VerifiedGarbage.TCB.X86.Isa
meta import VerifiedGarbage.TCB.X86.State

/-! The same IA-32 entry reads the caller's stack arguments directly for both layouts. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86 VG.Impl.AesGcm.X86 VG.Impl.AesGcm.X86.Contiguous

theorem workBytes_big : 768 ≤ workBytes := by cases size with | mk b => cases b <;> decide

theorem workBytes_max : workBytes ≤ 2560 := by cases size with | mk b => cases b <;> decide

theorem callerAddress (sp : BitVec 32) (i : Nat) :
    argA (sp - (BitVec.ofNat 32 privateFrameBytes)) (callerSlot i) = argA sp i := by
  have shift : 4 + 4 * callerSlot i = privateFrameBytes + (4 + 4 * i) := by
    cases size with
    | mk b =>
      cases b
      · change 4 + 4 * (643+i) = 2572 + (4 + 4*i); omega
      · change 4 + 4 * (195+i) = 780 + (4 + 4*i); omega
  have add : BitVec.ofNat 32 (privateFrameBytes + (4 + 4*i)) =
      BitVec.ofNat 32 privateFrameBytes + BitVec.ofNat 32 (4 + 4*i) := BitVec.ofNat_add _ _
  rw [argA, shift, add, ←BitVec.add_assoc, BitVec.sub_add_cancel]

/-- The tag pass reads the destination found in the caller's original slot. -/
theorem readCaller {s : State} {sp w : BitVec 32} {i o : Nat}
    (esp : s.gpr .esp = sp - (BitVec.ofNat 32 privateFrameBytes)) (ebp : s.gpr .esi = w)
    (fw : w.toNat + workBytes ≤ 2^32) (hw : Covers [⟨w64 w,workBytes⟩] s.wr)
    (readable : InRegions (s.rd ++ s.wr) (argA sp i) 4) (fits : o + 4 ≤ 768) :
    ∃ z, runBlock isa (keep (callerSlot i) o) s = some z ∧
      z.mem = s.mem.writeW (w64 w + BitVec.ofNat 64 o) (s.mem.readW (argA sp i) 32) ∧
      (∀ r, r ≠ .eax → z.gpr r = s.gpr r) ∧ z.rd = s.rd ∧ z.wr = s.wr := by
  have read : InRegions (s.rd ++ s.wr) (argA (sp-(BitVec.ofNat 32 privateFrameBytes)) (callerSlot i)) 4 := callerAddress sp i ▸ readable
  simpa only [callerAddress] using keep_readable esp ebp fw hw read (Nat.le_trans fits workBytes_big)

theorem setup_rel {s t : State} (sameStack : s.gpr .esp = t.gpr .esp) :
    RelCT isa (Eq2 s t) (.block setup) TT :=
  rel_taint [.esp] (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact sameStack)
    (by cases size with | mk b => cases b <;> exact ⟨_, by taint_decide⟩)

end VG.Proof.AesGcm.X86.Contiguous

end

/-! Encrypt contiguous IA-32 plaintext into the destination and authenticate that ciphertext. Both payload layouts share the proof and restore the caller’s registers. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86 VG.Impl.AesGcm.X86
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blockAt ctxCiph ctxH inc32)
open DirectGather (PiecePost)

def destParams (p : BitVec 32 × (Nat → BitVec 32)) (T : BitVec 32) :
    BitVec 32 × (Nat → BitVec 32) := ⟨p.1,fun i => if i=6 then T else p.2 i⟩

abbrev cipherFrame (p : BitVec 32 × (Nat → BitVec 32)) (T : BitVec 32) :=
  crFrame workBytes (stOf (p.2 8)) (p.2 8) p.1 32 T (p.2 7).toNat

theorem ctrTagState {p} {T : BitVec 32} (G : OL workBytes p) (Q : OL workBytes (destParams p T)) (D : OLD (destParams p T))
    {ref s y : State} (h : OAad workBytes p ref s)
    (o : PiecePost workBytes s (p.2 0) (stOf (p.2 8)) (p.2 8) p.1 (p.2 6) T
      (ctxCiph ref.mem (w64 (p.2 0)) (p.2 1).toNat) (inc32 (jOf p ref)) 0 (p.2 7).toNat y) :
    OTIn workBytes p ref y := by
  have big := workBytes_big
  have f : Frame ((⟨w64 T,(p.2 7).toNat⟩ : Region)::oFF workBytes p) s.mem y.mem :=
    Frame.oDD (p:=destParams p T) (o.frame.sub (crFrame_oF Q))
  have e := h.o.env
  have env : OEnv workBytes p ref y := by
    refine h.o.frameG G (fun h₁ h₂ r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) f
      (o.env.esi.trans e.esi.symm) (o.env.esp.trans e.esp.symm) o.rd o.wr
    all_goals rcases List.mem_cons.mp hr with rfl|hr
    · exact (Q.d_w.sub_right (Lay.wSub (by simp only [auxO,rO] at h₂; omega_arith))).symm
    · exact slot_oF G h₁ h₂ r hr
    · exact D.c_d
    · exact ctx_oF G r hr
    · exact D.a_d
    · exact aad_oF G r hr
    · exact Q.r_d
    · exact ret_oF G r hr
  have jf := blockAt_frame o.frame (st_crFrameO Q (d:=0) (by decide))
  rw [BitVec.add_zero] at jf
  have hl : (xA p ref).length%16=0 := by
    simp only [xA,List.length_append,length_bytesAt,Proof.Gcm.length_zeros]
    exact Proof.Gcm.length_pad_mod _
  exact ⟨env,jf.trans h.j,h.y.congr (blockAt_frame o.frame (st_crFrameO Q (by decide))) (by rw [hl]; rfl)⟩

abbrev dataSlot (W : BitVec 32) : Region := ⟨w64 W + BitVec.ofNat 64 dataO,4⟩

theorem destinationTagState {p} {T : BitVec 32} (G : OL workBytes p) {ref y z : State}
    (h : OTIn workBytes p ref y) (write : Frame [dataSlot (p.2 8)] y.mem z.mem)
    (bp : z.gpr .esi=y.gpr .esi) (sp : z.gpr .esp=y.gpr .esp)
    (rd : z.rd=y.rd) (wr : z.wr=y.wr) (data : slotv z.mem (p.2 8) dataO=T)
    (read : Covers [⟨w64 T,(p.2 7).toNat⟩] (z.rd++z.wr)) : OTIn workBytes (destParams p T) ref z := by
  have big := workBytes_big
  have sl {i : Nat} (apart : i+4≤dataO ∨ dataO+4≤i) (fit : i+4≤768) :
      slotv z.mem (p.2 8) i=slotv y.mem (p.2 8) i :=
    slot_frame write (fun r hr => List.mem_singleton.mp hr ▸ Lay.w_w apart fit (by decide))
  have wk {R : Region} (dis : R.Disjoint ⟨w64 (p.2 8),workBytes⟩) : ∀ r∈[dataSlot (p.2 8)], R.Disjoint r :=
    fun r hr => List.mem_singleton.mp hr ▸ dis.sub_right (Lay.wSub (by decide))
  have st {d : Nat} (hd : d+16≤48) : ∀ r∈[dataSlot (p.2 8)],
      (⟨w64 (stOf (p.2 8))+BitVec.ofNat 64 d,16⟩ : Region).Disjoint r := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    rw [st_eq G]
    exact Lay.w_w (.inl (by change 16+d+16≤168; omega_using [hd])) (by omega_using [hd]) (by decide)
  have o := h.o
  have en : OEnv workBytes (destParams p T) ref z := by
    refine ⟨o.env.keep bp sp rd wr (sl (i:=ctxO) (by decide) (by decide)) (sl (i:=stP) (by decide) (by decide)),
      ⟨(sl (by decide) (by decide)).trans o.rounds.1,o.rounds.2⟩,
      (sl (by decide) (by decide)).trans o.aadO,(sl (by decide) (by decide)).trans o.alO,data,
      (sl (by decide) (by decide)).trans o.lenO,(sl (by decide) (by decide)).trans o.zO,
      (sl (by decide) (by decide)).trans o.nlO,(sl (by decide) (by decide)).trans o.tp,
      o.saved.frame write (fun r hr => List.mem_singleton.mp hr ▸ Lay.w_w (.inl (by decide)) (by decide) (by decide)),
      (ret_kept write (wk G.r_w)).trans o.ret, (ciph_frame write (wk G.L.cw) G.rounds).trans o.ciph,?_,
      (bytesAt_frame write (wk G.a_w) (by omega_using [G.fa])).trans o.aad,rd.trans o.rd,wr.trans o.wr,?_,?_,read⟩
    · exact (blockAt_frame write (fun r hr => ((wk G.L.cw) r hr).sub_left (Lay.ctxSub (by decide)))).trans o.hk
    · rw [rd,wr]; exact o.nIn
    · rw [rd,wr]; exact o.aIn
  have jf := blockAt_frame write (st (d:=0) (by decide))
  rw [BitVec.add_zero] at jf
  have hl : (xA p ref).length%16=0 := by
    simp only [xA,List.length_append,length_bytesAt,Proof.Gcm.length_zeros]
    exact Proof.Gcm.length_pad_mod _
  exact ⟨en,jf.trans h.j,h.y.congr (blockAt_frame write (st (by decide))) (by rw [hl]; rfl)⟩

open VG.Impl.AesGcm.X86.Contiguous (callerSlot)

abbrev textWrites (p : BitVec 32 × (Nat → BitVec 32)) (T : BitVec 32) :=
  dataSlot (p.2 8)::cipherFrame p T

structure PayloadPre (p : BitVec 32 × (Nat → BitVec 32)) (caller T : BitVec 32) (b : State × State) (s : State) : Prop where
  aad : OAad workBytes p b.1 s
  access : DirectGather.PieceAccess s p.1 (p.2 6) T (p.2 7).toNat
  ptr : s.mem.readW (argA caller 7) 32=T
  readable : InRegions (s.rd++s.wr) (argA caller 7) 4
  entry : s=b.2

structure PayloadPost (p : BitVec 32 × (Nat → BitVec 32)) (T : BitVec 32) (b : State × State) (s : State) : Prop where
  tag : OTIn workBytes (destParams p T) b.1 s
  ct : bytesAt s.mem (w64 T) (p.2 7).toNat =
    Proof.Gcm.xorKs (ctxCiph b.1.mem (w64 (p.2 0)) (p.2 1).toNat) (inc32 (jOf p b.1)) 0
      (bytesAt b.2.mem (w64 (p.2 6)) (p.2 7).toNat)
  frame : Frame (textWrites p T) b.2.mem s.mem

private theorem destinationSlotTaint :
    ∃ h, (VG.X86.taint.check (τr [.esp,.esi]) (.block (keep (callerSlot 7) dataO)) h).isSome = true := by
  cases size with | mk b => cases b <;> exact ⟨_, by taint_decide⟩

theorem payload_pc (v : GcmImpl) [WSize workBytes v.ctr.scr] (p : BitVec 32 × (Nat → BitVec 32)) (caller T : BitVec 32)
    (sp : p.1=caller-(BitVec.ofNat 32 privateFrameBytes)) (G : OL workBytes p) (Q : OL workBytes (destParams p T)) (D : OLD (destParams p T))
    (P : DirectGather.PieceRegions workBytes (p.2 0) (p.2 8) p.1 (p.2 6) T (p.2 7).toNat) (wsp : p.2 8 = p.1+12#32)
    (apart : ∀ r∈cipherFrame p T, (⟨argA caller 7,4⟩ : Region).Disjoint r) :
    Pc (PayloadPre p caller T)
      (.seq (Open.decTo v.callees v.callees.ctr (Open.wAt 12) true) (.block (keep (callerSlot 7) dataO))) (PayloadPost p T) := by
  have big := workBytes_big
  let done (b : State × State) (y : State) :=
    PayloadPre p caller T b b.2 ∧
    PiecePost workBytes b.2 (p.2 0) (stOf (p.2 8)) (p.2 8) p.1 (p.2 6) T
      (ctxCiph b.1.mem (w64 (p.2 0)) (p.2 1).toNat) (inc32 (jOf p b.1)) 0 (p.2 7).toNat y
  refine Pc.seq (Q:=done) ⟨?_,?_⟩ ?_
  · intro b s h
    have len := h.aad.o.lenO.trans (ofNat_toNat32 _).symm
    have result := DirectGather.decTo_ok G.L rfl P v wsp h.aad.o.env h.access h.aad.o.rounds h.aad.o.dataO
      len (p.2 7).isLt (fun _ => rfl) h.aad.o.ciph (Proof.Gcm.ctr_zero _ _ _ _ h.aad.cb) true
    refine result.mono fun y hy => ?_
    dsimp only [done]
    rw [←h.entry]
    exact ⟨h,hy⟩
  · apply (DirectGather.decTo_ct v G.L rfl P (p.2 7).isLt (off:=0) (fun _ => rfl) (by taint_decide) true).mono
    rintro s ⟨b,h⟩
    refine ⟨⟨h.aad.o.env,h.access,h.aad.o.rounds,h.aad.o.dataO,?_⟩,inc32 (jOf p b.1),?_⟩
    · rw [ofNat_toNat32]; exact h.aad.o.lenO
    · rw [h.aad.o.ciph]; exact Proof.Gcm.ctr_zero _ _ _ _ h.aad.cb
  obtain ⟨hint, valid⟩ := destinationSlotTaint (size:=size)
  refine Pc.taint [.esp,.esi] ?_ (fun _ _ s t ⟨_,hs⟩ ⟨_,ht⟩ r hr => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact hs.env.esp.trans ht.env.esp.symm
    · exact hs.env.esi.trans ht.env.esi.symm) valid
  rintro b y ⟨h,hy⟩
  have ar : InRegions (y.rd++y.wr) (argA caller 7) 4 := by rw [hy.rd,hy.wr]; exact h.readable
  have ptr := (hy.frame.readW (r:=⟨argA caller 7,4⟩) (Region.contains_self _ _) apart (by decide)).trans h.ptr
  obtain ⟨z,run,m,regs,rd,wr⟩ := readCaller (hy.env.esp.trans sp) hy.env.esi G.L.fw hy.env.wW ar (by decide : dataO+4≤768)
  rw [ptr] at m
  have fr : Frame [dataSlot (p.2 8)] y.mem z.mem := by rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have enc := ctrTagState G Q D h.aad hy
  refine WP.of_runBlock ⟨z,run,⟨destinationTagState G enc fr (regs _ (by decide)) (regs _ (by decide))
    rd wr (by rw [slotv_eq,m,Mem.readW_writeW_self32]) ?_,?_,?_⟩⟩
  · rw [rd,wr,hy.rd,hy.wr]; exact covers_left h.access.wr
  · rw [bytesAt_frame fr (fun r hr => List.mem_singleton.mp hr ▸ P.dstWork.sub_right (Lay.wSub (by decide))) (by omega_using [P.fT])]
    exact hy.out
  · exact (hy.frame.mono fun _ hr => List.mem_cons_of_mem _ hr).trans (fr.mono fun r hr => List.mem_singleton.mp hr ▸ List.mem_cons_self ..)

end VG.Proof.AesGcm.X86.Contiguous

namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86 VG.X86.RegUpd VG.Impl.AesGcm.X86
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxCiph ctxH fullTag)
abbrev Params := BitVec 32 × (Nat → BitVec 32)

abbrev ctAt (p : Params) (s : State) := bytesAt s.mem (w64 (p.2 6)) (p.2 7).toNat
abbrev tagAt (p : Params) (s₀ s : State) :=
  fullTag (ctxCiph s₀.mem (w64 (p.2 0)) (p.2 1).toNat) (ctxH s₀.mem (w64 (p.2 0)))
    (bytesAt s₀.mem (w64 (p.2 2)) (p.2 3).toNat) (bytesAt s₀.mem (w64 (p.2 4)) (p.2 5).toNat) (ctAt p s)

abbrev tagFrame (p : Params) (tag : BitVec 32) := (⟨w64 tag,16⟩ : Region)::oT workBytes p 0

structure TagPost (p : Params) (s₀ entry s : State) : Prop where
  env : OEnv workBytes p s₀ s
  ct : ctAt p s = ctAt p entry
  tag : bytesAt s.mem (w64 (p.2 8) + BitVec.ofNat 64 0) 16 = tagAt p s₀ entry
  frame : Frame (oT workBytes p 0) entry.mem s.mem

theorem computeTag (v : GcmImpl) [WSize workBytes v.ctr.scr] (p : Params) (G : OL workBytes p) :
    Pc (fun (b : State × State) s => OTIn workBytes p b.1 s ∧ s = b.2)
      (oneTag v.callees 0) (fun b s => TagPost p b.1 b.2 s) := by
  refine (oneTag_pc (vg:=v) G (o:=0) (.inl rfl)).mono (fun _ _ h => h) ?_
  rintro ⟨ref,entry⟩ y ⟨env,tag,frame⟩
  refine ⟨env,bytesAt_frame (oT_oF frame) (d_woF G (by decide)) (by have h := G.fd; omega),?_,frame⟩
  rw [tag]
  simp only [tagAt,ctAt,Proof.Gcm.fullTag_eq,padded_eq,length_bytesAt,xA,jOf]

/-- The restore block keeps the frame pointer as its current ESP. Three of
its other nonvolatile registers come from the caller saved by the entry
block, and `ebp`, which no instruction writes, is the caller's. -/
abbrev frameCaller (p : Params) (ref : State) := ref.setReg .esp p.1

structure Finished (p : Params) (tag : BitVec 32) (ref entry s : State) : Prop where
  abi : s.gpr .ebp = (frameCaller p ref).gpr .ebp → abiPreserved (frameCaller p ref) s
  rd : s.rd=ref.rd
  wr : s.wr=ref.wr
  ct : ctAt p s=ctAt p entry
  auth : bytesAt s.mem (w64 tag) 16=tagAt p ref entry
  frame : Frame (tagFrame p tag) entry.mem s.mem

theorem finish_pc (v : GcmImpl) [WSize workBytes v.ctr.scr] (p : Params) (G : OL workBytes p) (T : BitVec 32)
    (fits : T.toNat+16≤2^32) (tw : (⟨w64 T,16⟩ : Region).Disjoint ⟨w64 (p.2 8),workBytes⟩)
    (dt : (⟨w64 (p.2 6),(p.2 7).toNat⟩ : Region).Disjoint ⟨w64 T,16⟩)
    (rt : (⟨w64 p.1,4⟩ : Region).Disjoint ⟨w64 T,16⟩) :
    Pc (fun (b : State × State) s => (OTIn workBytes p b.1 s ∧ s=b.2) ∧ arg b.1 8=T ∧ Covers [⟨w64 T,16⟩] b.1.wr)
      (.seq (oneTag v.callees 0) (.seq (tagOut 0) (.block restore))) (fun b s => Finished p T b.1 b.2 s) := by
  have big := workBytes_big
  refine Pc.seq (Pc.lift (computeTag v p G) (fun b _ => b) (fun _ _ h => h.1)) ?_
  refine Pc.seq (Pc.of (I:=fun s => WEnv workBytes (p.2 8) s ∧ slotv s.mem (p.2 8) tpO=T ∧ Covers [⟨w64 T,16⟩] s.wr)
    (R:=fun s t => bytesAt t.mem (w64 T) 16=bytesAt s.mem (w64 (p.2 8)+BitVec.ofNat 64 0) 16 ∧
      Frame [⟨w64 T,16⟩] s.mem t.mem ∧ t.gpr .esi=s.gpr .esi ∧ t.gpr .ebp=s.gpr .ebp ∧
      t.gpr .esp=s.gpr .esp ∧ t.rd=s.rd ∧ t.wr=s.wr)
    (fun _ h => tagOut_ok h.1 (by decide) h.2.1 h.2.2 fits) (tagOut_ct rfl fun _ h => ⟨h.1,h.2.1⟩) _
    (fun _ _ ⟨_,⟨_,ptr,cov⟩,h,_⟩ => ⟨⟨h.env.env.esi,h.env.env.wW,G.L.fw,workBytes_big⟩,h.env.tp.trans ptr,h.env.wr ▸ cov⟩)) ?_
  refine Pc.taint [.esi] ?_ (fun _ _ _ _ ⟨_,⟨_,_,h₁,_⟩,_,_,bp₁,_⟩ ⟨_,⟨_,_,h₂,_⟩,_,_,bp₂,_⟩ r hr => by
    obtain rfl := List.mem_singleton.mp hr
    rw [bp₁,bp₂,h₁.env.env.esi,h₂.env.env.esi]) (by taint_decide)
  rintro ⟨ref,entry⟩ s ⟨y,⟨_,_,tag,_⟩,auth,f,bp,_,sp,rd,wr⟩
  have saved := tag.env.saved.frame f (fun r hr => List.mem_singleton.mp hr ▸ (tw.sub_right (Lay.wSub (by decide))).symm)
  have pos : (frameCaller p ref).gpr .esp=p.1 := gpr_setReg_self ..
  have ret : s.mem.readW (w64 p.1) 32=ref.mem.readW (w64 p.1) 32 := by
    rw [ret_kept f (fun r hr => List.mem_singleton.mp hr ▸ rt)]; exact tag.env.ret
  refine (exit_ok (s₀:=frameCaller p ref) (bp.trans tag.env.env.esi) ((sp.trans tag.env.env.esp).trans pos.symm)
    (by rw [rd,wr]; exact covers_left tag.env.env.wW) G.L.fw (show SavedAt _ _ _ from saved)
    (by rw [pos]; exact ret)).mono ?_
  rintro z ⟨abi,mem,_,rd',wr'⟩
  refine ⟨abi,rd'.trans (rd.trans tag.env.rd),wr'.trans (wr.trans tag.env.wr),?_,?_,?_⟩
  · unfold ctAt; rw [mem,bytesAt_frame f (fun r hr => List.mem_singleton.mp hr ▸ dt) (by have h:=G.fd; omega)]; exact tag.ct
  · rw [mem,auth]; exact tag.tag
  · rw [mem]
    exact (tag.frame.mono (fun _ h => List.mem_cons_of_mem _ h)).trans
      (f.mono fun r hr => List.mem_singleton.mp hr ▸ List.mem_cons_self ..)

end VG.Proof.AesGcm.X86.Contiguous

namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86 VG.Impl.AesGcm.X86 VG.Impl.AesGcm.X86.Contiguous
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxCiph ctxH encryptWith inc32)

abbrev sealedInput (p : Params) (ref s : State) :=
  encryptWith (ctxCiph ref.mem (w64 (p.2 0)) (p.2 1).toNat) (ctxH ref.mem (w64 (p.2 0))) 16
    (bytesAt ref.mem (w64 (p.2 2)) (p.2 3).toNat) (ctAt p s)
    (bytesAt ref.mem (w64 (p.2 4)) (p.2 5).toNat)

abbrev sealWrites (p : Params) (dst tag : BitVec 32) := textWrites p dst ++ tagFrame (destParams p dst) tag

structure Sealed (p : Params) (dst tag : BitVec 32) (ref entry s : State) : Prop where
  abi : s.gpr .ebp = (frameCaller p ref).gpr .ebp → abiPreserved (frameCaller p ref) s
  rd : s.rd=ref.rd
  wr : s.wr=ref.wr
  result : sealedInput p ref entry=(bytesAt s.mem (w64 dst) (p.2 7).toNat, bytesAt s.mem (w64 tag) 16)
  frame : Frame (sealWrites p dst tag) entry.mem s.mem

abbrev sealTail (v : GcmImpl) : Prog isa := .seq (Open.decTo v.callees v.callees.ctr (Open.wAt 12) true)
  (.seq (.block (keep (callerSlot 7) dataO)) (.seq (oneTag v.callees 0) (.seq (tagOut 0) (.block restore))))

theorem sealTail_pc (v : GcmImpl) [WSize workBytes v.ctr.scr] (p : Params) (caller dst tag : BitVec 32)
    (sp : p.1=caller-(BitVec.ofNat 32 privateFrameBytes)) (G : OL workBytes p) (Q : OL workBytes (destParams p dst)) (D : OLD (destParams p dst))
    (P : DirectGather.PieceRegions workBytes (p.2 0) (p.2 8) p.1 (p.2 6) dst (p.2 7).toNat) (wsp : p.2 8 = p.1+12#32)
    (apart : ∀ r∈cipherFrame p dst, (⟨argA caller 7,4⟩ : Region).Disjoint r)
    (fits : tag.toNat+16≤2^32) (tw : (⟨w64 tag,16⟩ : Region).Disjoint ⟨w64 (p.2 8),workBytes⟩)
    (dt : (⟨w64 dst,(p.2 7).toNat⟩ : Region).Disjoint ⟨w64 tag,16⟩)
    (rt : (⟨w64 p.1,4⟩ : Region).Disjoint ⟨w64 tag,16⟩) :
    Pc (fun b s => PayloadPre p caller dst b s ∧ arg b.1 8=tag ∧ Covers [⟨w64 tag,16⟩] b.1.wr)
      (sealTail v) (fun b s => Sealed p dst tag b.1 b.2 s) := by
  let start (b : State × State) (s : State) := PayloadPre p caller dst b s ∧ arg b.1 8=tag ∧ Covers [⟨w64 tag,16⟩] b.1.wr
  let mid (b : State × State) (s : State) := PayloadPost p dst b s ∧ arg b.1 8=tag ∧ Covers [⟨w64 tag,16⟩] b.1.wr
  have crypt := payload_pc v p caller dst sp G Q D P wsp apart
  have a := (Pc.lift (P':=start) crypt (fun b _ => b) fun _ _ h => h.1).mono (fun _ _ h => h)
    (fun b s ⟨_,h,z,_⟩ => (show mid b s from ⟨z,h.2⟩))
  have f := finish_pc v (destParams p dst) Q tag fits tw dt rt
  have last := Pc.lift (P':=mid) f (fun b s => (b.1,s)) (fun _ _ h => ⟨⟨h.1.tag,rfl⟩,h.2⟩)
  have bounded := Pc.seq a (last.mono (fun _ _ h => h) (fun b s ⟨y,h,z,_⟩ => by
    refine (show Sealed p dst tag b.1 b.2 s from ⟨z.abi,z.rd,z.wr,?_,?_⟩)
    · have c : Spec.Gcm.gctr (ctxCiph b.1.mem (w64 (p.2 0)) (p.2 1).toNat) (inc32 (jOf p b.1))
          (ctAt p b.2) = ctAt (destParams p dst) y := by rw [Proof.Gcm.gctr_eq]; exact h.1.ct.symm
      unfold sealedInput encryptWith
      change (_,_) = (ctAt (destParams p dst) s,_)
      rw [show Spec.Gcm.j0 _ _ = jOf p b.1 from rfl,c,z.ct,z.auth]
      congr 1
      exact List.take_of_length_le (by rw [Proof.Gcm.fullTag_eq,Proof.Cmac.toBytes_length])
    · exact (h.1.frame.mono fun r hi => List.mem_append_left _ hi).trans (z.frame.mono fun r hi => List.mem_append_right _ hi)))
  exact ⟨fun b s h => (bounded.wp b s h).assoc,RelCT.assoc bounded.ct⟩

end VG.Proof.AesGcm.X86.Contiguous

end

/-! Bind the direct caller slots to the IA-32 workspace. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86 VG.X86.RegUpd VG.Impl.AesGcm.X86 VG.Impl.AesGcm.X86.Contiguous

private theorem frameFacts : privateFrameBytes = workBytes + 12 ∧ scrubBytes = privateFrameBytes + 32 := ⟨rfl,rfl⟩

private theorem casesBytes : workBytes = 768 ∨ workBytes = 2560 := by
  cases size with | mk b => cases b <;> decide

scoped macro "frame_decide" : tactic =>
  `(tactic| first | decide | exact Nat.le_trans (by decide) workBytes_big | omega_using [workBytes_big, workBytes_max, frameFacts] | (rcases casesBytes with h | h <;> simp only [scrubBytes, privateFrameBytes, h] <;> decide))

abbrev startCode : List Instr :=
  [.mov .eax (.reg .esp), .alu .add .eax (imm 12)] ++ saveAt ++ stHere

theorem start_run (s : State) {W : BitVec 32} (work : s.gpr .esp + 12#32 = W)
    (ww : Covers [⟨w64 W, workBytes⟩] s.wr) (fits : W.toNat + workBytes ≤ 2^32) :
    ∃ t, runBlock isa startCode s = some t ∧ t.gpr .esi = W ∧ slotv t.mem W stP = stOf W ∧
      t.gpr .esp = s.gpr .esp ∧ SavedAt t.mem W s ∧
      Frame [savedR W, ⟨w64 W + BitVec.ofNat 64 stP, 4⟩] s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have big := workBytes_big
  have ptr : ∃ u, runBlock isa [.mov .eax (.reg .esp), .alu .add .eax (imm 12)] s = some u ∧
      u.gpr .eax = W ∧ (∀ r, r ≠ .eax → u.gpr r = s.gpr r) ∧
      u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr := by
    refine ⟨_, by xrun [], ?_, ?_, ?_, ?_, ?_⟩
    · regs [← work]
    · intro r h; cases r <;> first | contradiction | rfl
    all_goals rfl
  obtain ⟨u, ptr, eax, regs0, mem0, rd0, wr0⟩ := ptr
  obtain ⟨v, save, ebp, regs1, rd1, wr1, saved, frame⟩ := save_ok u eax (wr0 ▸ ww) fits workBytes_big
  obtain aS : w64 (W + BitVec.ofNat 32 stP) = w64 W + BitVec.ofNat 64 stP := w64_add (by unfold stP; omega_using [fits, big])
  obtain wS : InRegions v.wr (w64 W + BitVec.ofNat 64 stP) 4 :=
    in_off (wr1.trans wr0 ▸ ww) (Nat.le_trans (by decide) big) (by omega_using [workBytes_max])
  have statePtr : ∃ t, runBlock isa stHere v = some t ∧
      (∀ r, r ≠ .eax → t.gpr r = v.gpr r) ∧ t.mem = v.mem.writeW (w64 W + BitVec.ofNat 64 stP) (stOf W) ∧
      t.rd = v.rd ∧ t.wr = v.wr := by
    refine ⟨_, by xrun [stHere, ebp, aS, wS], ?_, ?_, ?_, ?_⟩
    · intro r h; cases r <;> first | contradiction | rfl
    all_goals rfl
  obtain ⟨t, finish, regs2, mem2, rd2, wr2⟩ := statePtr
  have savedS : SavedAt v.mem W s := by
    obtain ⟨b, i, d⟩ := saved
    exact ⟨b.trans (regs0 _ (by decide)), i.trans (regs0 _ (by decide)),
      d.trans (regs0 _ (by decide))⟩
  have fS : Frame [⟨w64 W + BitVec.ofNat 64 stP, 4⟩] v.mem t.mem := by
    rw [mem2]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have f0 : Frame [savedR W] s.mem v.mem := mem0 ▸ frame
  refine ⟨t, runBlock_app_of (runBlock_app_of ptr save) finish, (regs2 _ (by decide)).trans ebp,
    by rw [slotv_eq, mem2, Mem.readW_writeW_self32],
    (regs2 _ (by decide)).trans ((regs1 _ (by decide)).trans (regs0 _ (by decide))),
    savedS.frame fS (fun r hr => List.mem_singleton.mp hr ▸ Lay.w_w (.inl (by decide)) (by decide) (by decide)),
    (f0.mono fun r hr => List.mem_singleton.mp hr ▸ List.mem_cons_self ..).trans
      (fS.mono fun r hr => List.mem_singleton.mp hr ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _)),
    rd2.trans (rd1.trans rd0), wr2.trans (wr1.trans wr0)⟩

/-- Read argument words directly above the allocated frame. The copies share
the existing argument-slot proof with the unframed routines. -/
theorem copyCallerSlots {s : State} {caller W : BitVec 32} (ps : List (Nat × Nat))
    (fields : ∀ p ∈ ps, p.1 < 10 ∧ p.2 + 4 ≤ 768 ∧ p.2 % 4 = 0)
    (distinct : (ps.map (·.2)).Nodup)
    (esp : s.gpr .esp = caller - (BitVec.ofNat 32 privateFrameBytes)) (ebp : s.gpr .esi = W)
    (wW : Covers [⟨w64 W, workBytes⟩] s.wr) (fw : W.toNat + workBytes ≤ 2^32)
    (args : Covers [argsR caller 10] (s.rd ++ s.wr))
    (apart : (argsR caller 10).Disjoint ⟨w64 W, workBytes⟩)
    (fa : caller.toNat + 4 + 4 * 10 ≤ 2^32) :
    ∃ t, runBlock isa (ps.flatMap fun p => keep (callerSlot p.1) p.2) s = some t ∧
      (∀ p ∈ ps, slotv t.mem W p.2 = s.mem.readW (argA caller p.1) 32) ∧
      Frame (ps.map (keepR W)) s.mem t.mem ∧
      (∀ r, r ≠ .eax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  simpa only [callerAddress] using keeps_at callerSlot ps fields distinct esp ebp wW fw workBytes_big
    (fun i hi => callerAddress caller i ▸ args _ _ ⟨_, List.mem_singleton_self _, argA_contains hi fa⟩)
    (fun i hi => callerAddress caller i ▸ apart.sub_left (argA_sub hi fa))

/-- The nonce length is read once and written into both slots used by GCM. -/
theorem copyNonceLength {s : State} {W SP : BitVec 32}
    (esp : s.gpr .esp = SP - (BitVec.ofNat 32 privateFrameBytes)) (ebp : s.gpr .esi = W)
    (fw : W.toNat + workBytes ≤ 2^32) (hw : Covers [⟨w64 W,workBytes⟩] s.wr)
    (readable : InRegions (s.rd ++ s.wr) (argA SP 3) 4) :
    ∃ t, runBlock isa (keep (callerSlot 3) nO ++ ([.store (at_ .esi nlO) .eax] : List Instr)) s = some t ∧
      t.mem = (s.mem.writeW (w64 W + BitVec.ofNat 64 nO) (s.mem.readW (argA SP 3) 32)).writeW
        (w64 W + BitVec.ofNat 64 nlO) (s.mem.readW (argA SP 3) 32) ∧
      (∀ r, r ≠ .eax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have ar := callerAddress SP 3
  have wrN := in_off hw (d:=nO) (n:=4) (Nat.le_trans (by decide) workBytes_big) (by omega_using [workBytes_max])
  have wrL := in_off hw (d:=nlO) (n:=4) (Nat.le_trans (by decide) workBytes_big) (by omega_using [workBytes_max])
  have aN : w64 (W + BitVec.ofNat 32 nO) = w64 W + BitVec.ofNat 64 nO :=
    w64_add (by unfold nO; omega_using [workBytes_big,fw])
  have aL : w64 (W + BitVec.ofNat 32 nlO) = w64 W + BitVec.ofNat 64 nlO :=
    w64_add (by unfold nlO; omega_using [workBytes_big,fw])
  refine ⟨_, by xrun [keep,esp,ebp,ar,aN,aL,wrN,wrL,readable], ?_, ?_, ?_,?_⟩
  · mems []
  · intro r hr; simp only [gpr_setMem, gpr_setReg_of_ne _ _ hr]
  all_goals rfl

/-- Record the ciphertext destination for the shared payload call, then zero
the workspace word used as the length of the trailing piece. -/
theorem finishSlots {s : State} {W SP : BitVec 32}
    (esp : s.gpr .esp = SP - (BitVec.ofNat 32 privateFrameBytes)) (ebp : s.gpr .esi = W)
    (fw : W.toNat + workBytes ≤ 2^32) (hw : Covers [⟨w64 W,workBytes⟩] s.wr)
    (readable : InRegions (s.rd ++ s.wr) (argA SP 7) 4)
    (slot : InRegions s.wr (w64 (SP - (BitVec.ofNat 32 privateFrameBytes))) 4) :
    ∃ t, runBlock isa [.mov .eax (argOp (callerSlot 7)), .store (at_ .esp 0) .eax,
      .mov .eax (imm 0), .store (at_ .esi zO) .eax] s = some t ∧
      t.mem = (s.mem.writeW (w64 (SP - (BitVec.ofNat 32 privateFrameBytes))) (s.mem.readW (argA SP 7) 32)).writeW
        (w64 W + BitVec.ofNat 64 zO) (0#32) ∧
      (∀ r, r ≠ .eax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have ar := callerAddress SP 7
  have wrZ := in_off hw (d:=zO) (n:=4) (Nat.le_trans (by decide) workBytes_big) (by omega_using [workBytes_max])
  have aZ : w64 (W + BitVec.ofNat 32 zO) = w64 W + BitVec.ofNat 64 zO :=
    w64_add (by unfold zO; omega_using [workBytes_big,fw])
  refine ⟨_, by xrun [esp,ebp,ar,aZ,wrZ,readable,slot,BitVec.add_zero], ?_, ?_,?_,?_⟩
  · mems []
  · intro r hr; simp only [gpr_setMem, gpr_setReg_of_ne _ _ hr]
  all_goals rfl

end VG.Proof.AesGcm.X86.Contiguous

/-! The contiguous seal's IA-32 stack layout and its two permitted payload layouts. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86

abbrev publicContract := Spec.Gcm.sealContiguousContract X86.abi scrubBytes
abbrev caller (s : State) := s.gpr .esp
abbrev sp (s : State) := caller s - (BitVec.ofNat 32 privateFrameBytes)
abbrev work (s : State) := sp s + 12#32
abbrev keyR (s : State) : Region := ⟨w64 (arg s 0),256⟩
abbrev ivR (s : State) : Region := ⟨w64 (arg s 2),(arg s 3).toNat⟩
abbrev aadR (s : State) : Region := ⟨w64 (arg s 4),(arg s 5).toNat⟩
abbrev srcR (s : State) : Region := ⟨w64 (arg s 6),(arg s 8).toNat⟩
abbrev dstR (s : State) : Region := ⟨w64 (arg s 7),(arg s 8).toNat⟩
abbrev tagR (s : State) : Region := ⟨w64 (arg s 9),16⟩
abbrev stackR (s : State) : Region := ⟨w64 (caller s)-(BitVec.ofNat 64 scrubBytes),scrubBytes⟩
abbrev retR (s : State) : Region := ⟨w64 (caller s),4⟩
abbrev incoming (s : State) := argsR (caller s) 10
abbrev external (s : State) := [keyR s, ivR s, aadR s, srcR s, dstR s, tagR s, incoming s]

structure Layout (s : State) : Prop where
  down : scrubBytes ≤ (caller s).toNat
  up : (caller s).toNat + 44 ≤ 2^32
  readable : ∀ r ∈ [keyR s,ivR s,aadR s,srcR s], r ∈ s.rd ++ s.wr
  writable : ∀ r ∈ [dstR s,tagR s,incoming s], r ∈ s.wr
  sourceLayout : arg s 6 = arg s 7 ∨ (srcR s).Disjoint (dstR s)
  metadata : ∀ r ∈ [keyR s,ivR s,aadR s], r.Disjoint (dstR s)
  tag : (dstR s).Disjoint (tagR s)
  arguments : (dstR s).Disjoint (incoming s)
  stack : ∀ r ∈ external s, (stackR s).Disjoint r
  ret : ∀ r ∈ external s, (retR s).Disjoint r
  fits : ∀ r ∈ external s, r.base.toNat + r.len ≤ 2^32
  rounds : roundsOk s 1

theorem public_layout {s : State} (h : publicContract.pre s) : Layout s := by
  have widen (x y : BitVec 32) : (x.setWidth 64 = y.setWidth 64) ↔ x = y :=
    ⟨fun h => by simpa using congrArg (BitVec.setWidth 32) h, congrArg _⟩
  have small (x : BitVec 32) : x.toNat % 18446744073709551616 = x.toNat :=
    Nat.mod_eq_of_lt (by have := x.isLt; omega)
  by_cases eq : arg s 6 = arg s 7
  all_goals
    sig_pre [publicContract,Spec.Gcm.sealContiguousContract,Spec.Gcm.sealContiguousSig,
      Spec.Gcm.sealPre,X86.abi,argVal,argBytes,sw32,toNat_w64,↓reduceIte,Nat.reduceEqDiff,
      Nat.reduceDiv,List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.reduceMul,Sig.bufs,Sig.lists] at h
    simp [small,widen,eq,Sig.pairFacts,Sig.conj,List.filterMap_cons,and_assoc] at h
  case pos =>
    obtain ⟨down, up, rd, wr, kd, _, _, nd, _, _, ad, _, _, dt, dg, _, rk, rn, ra, rdst, rt, rg, sk, sn, sa, sdst, stg, sgarg, fk, fn, fa, fd, ft, rounds⟩ := h
    have sourceLayout : srcR s = dstR s := by simp [srcR,dstR,eq]
    change (caller s).toNat ≤ 4294967252 at up
    have fargs : (incoming s).base.toNat + (incoming s).len ≤ 2^32 := by
      change (w64 (caller s + 4#32)).toNat + 40 ≤ 2^32
      rw [toNat_w64,toNat_add32 (by change (caller s).toNat + 4 < 2^32; omega)]
      change (caller s).toNat + 4 + 40 ≤ 2^32
      omega
    refine ⟨down, by omega, ?_, ?_, .inl eq, ?_, dt, dg, ?_, ?_, ?_, rounds⟩
    · simp [rd, wr, keyR, ivR, aadR, srcR, w64, eq]
    · simp [wr, dstR, tagR, incoming, argsR, w64, argAddr]
    · simp only [List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true]
      exact ⟨kd, nd, ad⟩
    · simp only [external,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true,sourceLayout]
      exact ⟨sk, sn, sa, sdst, sdst, stg, sgarg⟩
    · simp only [external,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true,sourceLayout]
      exact ⟨rk, rn, ra, rdst, rdst, rt, rg⟩
    · simp only [external,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true,sourceLayout]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fargs⟩ <;>
        simp only [toNat_w64] <;> omega
  case neg =>
    obtain ⟨down, up, rd, wr, kd, _, _, nd, _, _, ad, _, _, sd, st, sg, dt, dg, _, rk, rn, ra, rs, rdst, rt, rg, sk, sn, sa, ss, sdst, stg, sgarg, fk, fn, fa, fs, fd, ft, rounds⟩ := h
    change (caller s).toNat ≤ 4294967252 at up
    have fargs : (incoming s).base.toNat + (incoming s).len ≤ 2^32 := by
      change (w64 (caller s + 4#32)).toNat + 40 ≤ 2^32
      rw [toNat_w64,toNat_add32 (by change (caller s).toNat + 4 < 2^32; omega)]
      change (caller s).toNat + 4 + 40 ≤ 2^32
      omega
    refine ⟨down, by omega, ?_, ?_, .inr sd, ?_, dt, dg, ?_, ?_, ?_, rounds⟩
    · simp [rd, wr, keyR, ivR, aadR, srcR, w64]
    · simp [wr, dstR, tagR, incoming, argsR, w64, argAddr]
    · simp only [List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true]
      exact ⟨kd, nd, ad⟩
    · simp only [external,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true]
      exact ⟨sk, sn, sa, ss, sdst, stg, sgarg⟩
    · simp only [external,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true]
      exact ⟨rk, rn, ra, rs, rdst, rt, rg⟩
    · simp only [external,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fargs⟩ <;>
        simp only [toNat_w64] <;> omega

/-- Offsets relative to the lowest address reserved for calls and the allocated frame. -/
abbrev part (s : State) (d n : Nat) : Region := ⟨(stackR s).base + BitVec.ofNat 64 d,n⟩

theorem spNat {s : State} (h : Layout s) : (sp s).toNat = (caller s).toNat - privateFrameBytes :=
  by
    have low : privateFrameBytes ≤ (caller s).toNat := by omega_using [h.down,frameFacts]
    change ((caller s) - (BitVec.ofNat 32 privateFrameBytes)).toNat = _
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
    have := (caller s).isLt
    omega

theorem workNat {s : State} (h : Layout s) : (work s).toNat = (sp s).toNat + 12 :=
  toNat_add32 (by omega_using [spNat h,h.up,h.down,frameFacts])

theorem spAddr {s : State} (h : Layout s) : w64 (sp s) = (stackR s).base + 32#64 := by
  change (caller s - (BitVec.ofNat 32 privateFrameBytes)).setWidth 64 = (caller s).setWidth 64 - (BitVec.ofNat 64 scrubBytes) + 32#64
  rw [Taint.sub_setWidth (by omega_using [h.down,frameFacts] : privateFrameBytes ≤ (caller s).toNat)]
  rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  congr 1
  simp only [scrubBytes,privateFrameBytes]
  rcases casesBytes with h | h <;> rw [h] <;> rfl

theorem workAddr {s : State} (h : Layout s) : w64 (work s) = (stackR s).base + 44#64 := by
  change w64 (sp s + 12#32) = _
  rw [w64_add (by omega_using [spNat h,h.up,h.down,frameFacts] : (sp s).toNat + 12 < 2^32),spAddr h,BitVec.add_assoc]
  rfl

theorem callZone {s : State} (h : Layout s) : below (sp s) 32 = part s 0 32 := by
  rw [←below_eq (by omega_using [spNat h,h.down,frameFacts] : 32 ≤ (sp s).toNat)]
  change (⟨w64 (sp s) - 32#64,32⟩ : Region) = _
  rw [spAddr h,BitVec.add_sub_cancel]
  change (⟨(stackR s).base,32⟩ : Region) = ⟨(stackR s).base + 0#64,32⟩
  rw [BitVec.add_zero]

theorem partSub (s : State) {d n : Nat} (h : d+n ≤ scrubBytes) : (part s d n).Sub (stackR s) :=
  Offset.sub_base _ h

theorem workSub {s : State} (h : Layout s) : (⟨w64 (work s),workBytes⟩ : Region).Sub (stackR s) := by
  rw [workAddr h]; exact partSub s (d:=44) (by frame_decide)

theorem callSub {s : State} (h : Layout s) : (below (sp s) 32).Sub (stackR s) := by
  rw [callZone h]; exact partSub s (by frame_decide)

theorem slotSub {s : State} (h : Layout s) : (⟨w64 (sp s),4⟩ : Region).Sub (stackR s) := by
  rw [spAddr h]; exact partSub s (d:=32) (by frame_decide)

theorem slotWork {s : State} (h : Layout s) :
    (⟨w64 (sp s),4⟩ : Region).Disjoint ⟨w64 (work s),workBytes⟩ := by
  rw [spAddr h,workAddr h]
  exact Offset.disjoint _ (d:=32) (e:=44) (by frame_decide) (by frame_decide) (by frame_decide)

theorem pieceRegions {s : State} (h : Layout s) :
    DirectGather.PieceRegions workBytes (arg s 0) (work s) (sp s) (arg s 6) (arg s 7) (arg s 8).toNat := by
  have ss := h.stack _ (by simp [external] : srcR s ∈ external s)
  have sd := h.stack _ (by simp [external] : dstR s ∈ external s)
  refine ⟨(ss.sub_left (workSub h)).symm,(sd.sub_left (workSub h)).symm,h.metadata _ (by simp),
    h.sourceLayout,ss.sub_left (callSub h),sd.sub_left (callSub h),slotWork h,sd.sub_left (slotSub h),
    by omega_using [spNat h,h.down,h.up,frameFacts],?_,?_⟩
  · simpa only [srcR,toNat_w64] using h.fits (srcR s) (by simp [external])
  · simpa only [dstR,toNat_w64] using h.fits (dstR s) (by simp [external])

/-- Map the public argument order to the existing GCM workspace. -/
def params (s : State) (text : BitVec 32) : BitVec 32 × (Nat → BitVec 32) :=
  ⟨sp s, fun i => if i = 6 then text else if i = 7 then arg s 8 else if i = 8 then work s else if i < 6 then arg s i else 0⟩

theorem oldLayout {s : State} (h : Layout s) {text : BitVec 32}
    (member : (⟨w64 text,(arg s 8).toNat⟩ : Region) ∈ external s) : OL workBytes (params s text) := by
  have big := workBytes_big
  let W := work s
  have fw : W.toNat + workBytes ≤ 2^32 := by change (work s).toNat + workBytes ≤ _; rw [workNat h,spNat h]; omega_using [h.up,h.down,frameFacts]
  have sf := stOf_w64 fw workBytes_big
  have sub : (⟨w64 (stOf W),80⟩ : Region).Sub ⟨w64 W,workBytes⟩ := by
    rw [sf]; exact Lay.wSub (by decide)
  have workAway {r : Region} (mem : r ∈ external s) := ((h.stack _ mem).sub_left (workSub h)).symm
  have callAway {r : Region} (mem : r ∈ external s) := (h.stack _ mem).sub_left (callSub h)
  have slotAway {r : Region} (mem : r ∈ external s) := (h.stack _ mem).sub_left (slotSub h)
  have kw : (below (sp s) 32).Disjoint ⟨w64 W,workBytes⟩ := by
    rw [callZone h]; change (part s 0 32).Disjoint ⟨w64 (work s),workBytes⟩
    rw [workAddr h]; exact Offset.disjoint _ (d:=0) (e:=44) (by frame_decide) (by frame_decide) (by frame_decide)
  have mk : keyR s ∈ external s := by simp [external]
  have mn : ivR s ∈ external s := by simp [external]
  have ma : aadR s ∈ external s := by simp [external]
  have fit {x : BitVec 32} {n : Nat} (hh : (⟨w64 x,n⟩ : Region) ∈ external s) : x.toNat + n ≤ 2^32 := by
    simpa only [toNat_w64] using h.fits _ hh
  change OL workBytes (params s text)
  refine ⟨⟨fit mk, ?_, fw, by decide, by decide, by change 32 ≤ (sp s).toNat; omega_using [spNat h,h.down,frameFacts],
    (workAway mk).sub_right sub,workAway mk,?_,?_,callAway mk,kw.sub_right sub,kw,workBytes_big⟩,
    workAway mn,workAway ma,workAway member,slotAway member,slotWork h,
    callAway mn,callAway ma,callAway member,fit mn,fit ma,fit member,h.rounds⟩
  · change (stOf W).toNat + 80 ≤ _; rw [toNat_add32 (by omega_arith)]; omega_arith
  · change (⟨w64 (stOf W),80⟩ : Region).Disjoint ⟨w64 W,16⟩
    rw [sf]; simpa only [BitVec.add_zero] using
      (Lay.w_w (W:=W) (a:=16) (n:=80) (d:=0) (k:=16) (.inr (by decide)) (by decide) (by decide))
  · change (⟨w64 (stOf W),80⟩ : Region).Disjoint _
    rw [sf]; exact Offset.disjoint _ (d:=16) (e:=96) (by frame_decide) (by frame_decide) (by omega_using [workBytes_max])

end VG.Proof.AesGcm.X86.Contiguous

/-! Compose the IA-32 contiguous record over the public caller's original buffers. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86 VG.Impl.AesGcm.X86
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxCiph ctxH encryptWith)

abbrev srcParams (s : State) := params s (arg s 6)

/-- The straight-line setup leaves the original payload and caller metadata available
while giving the CTR callee its writable output address in the private frame. -/
structure Ready (s ref e : State) : Prop where
  o : OEnt workBytes (srcParams s) ref e
  access : DirectGather.PieceAccess e (sp s) (arg s 6) (arg s 7) (arg s 8).toNat
  ptr : e.mem.readW (argA (caller s) 7) 32 = arg s 7
  readable : InRegions (e.rd ++ e.wr) (argA (caller s) 7) 4
  tag : arg ref 8 = arg s 9
  tw : Covers [tagR s] ref.wr
  refFrame : Frame [stackR s] s.mem ref.mem
  entryFrame : Frame [stackR s] s.mem e.mem
  saved : ∀ r ∈ calleeSaved, r ≠ .esp → ref.gpr r = s.gpr r

private theorem destParams_eq (s : State) :
    destParams (srcParams s) (arg s 7) = params s (arg s 7) := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  by_cases hi : i=6 <;> simp [destParams,srcParams,params,hi]

private theorem dstLayout {s : State} (l : Layout s) :
    OL workBytes (destParams (srcParams s) (arg s 7)) := by
  rw [destParams_eq]
  apply oldLayout l
  exact (show dstR s ∈ external s by simp [external])

private theorem writeLayout {s : State} (l : Layout s) :
    OLD (destParams (srcParams s) (arg s 7)) := by
  refine ⟨?_,?_⟩
  · exact l.metadata (keyR s) (by simp)
  · exact l.metadata (aadR s) (by simp)

private theorem workPart {s : State} (l : Layout s) (d n : Nat) (h : d+n≤workBytes) :
    (⟨w64 (work s)+BitVec.ofNat 64 d,n⟩ : Region).Sub (stackR s) :=
  fun x hx => workSub l x (Lay.wSubN h x hx)

private theorem aadWriteSub {s : State} (l : Layout s) (text : BitVec 32) {r : Region}
    (member : r ∈ oF workBytes (params s text)) : r.Sub (stackR s) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact workPart l 16 112 (by frame_decide)
  · exact workPart l auxO 4 (by frame_decide)
  · exact workPart l rO 16 (by frame_decide)
  · exact workPart l 240 (workBytes-240) (by omega_using [workBytes_big])
  · exact callSub l

private theorem incomingSub {s : State} (l : Layout s) :
    (⟨argA (caller s) 7,4⟩ : Region).Sub (incoming s) :=
  argA_sub (by decide) (by omega_using [l.up])

private theorem physicalArgAway {s : State} (l : Layout s) :
    ∀ r∈cipherFrame (srcParams s) (arg s 7), (⟨argA (caller s) 7,4⟩ : Region).Disjoint r := by
  intro r hr
  let p := params s (arg s 7)
  have G : OL workBytes p := oldLayout l (show dstR s ∈ external s by simp [external])
  have ht : r∈crFrame workBytes (stOf (work s)) (work s) (sp s) 32 (arg s 7) (arg s 8).toNat := hr
  obtain ⟨q,hq,sub⟩ := crFrame_oF (p:=p) G r ht
  apply Region.Disjoint.sub_right _ sub
  rcases List.mem_cons.mp hq with he|hq
  · subst q; exact l.arguments.symm.sub_left (incomingSub l)
  · have away := (l.stack (incoming s) (by simp [external])).symm
    exact (away.sub_left (incomingSub l)).sub_right (aadWriteSub l (arg s 7) hq)

private theorem aadFrame {s : State} (l : Layout s) {a b : Mem}
    (h : Frame (oF workBytes (srcParams s)) a b) : Frame [stackR s] a b :=
  h.sub fun _r hr => ⟨_,List.mem_singleton_self _,aadWriteSub l _ hr⟩

/-- The authenticated prefix leaves the original plaintext, destination pointer
and caller stack arguments available for either contiguous layout. -/
theorem afterAad {s ref e a : State} (l : Layout s) (h : Ready s ref e)
    (y : OAad workBytes (srcParams s) ref a) (f : Frame (oF workBytes (srcParams s)) e.mem a.mem) :
    PayloadPre (srcParams s) (caller s) (arg s 7) (ref,a) a := by
  have rd := y.o.rd.trans h.o.o.rd.symm
  have wr := y.o.wr.trans h.o.o.wr.symm
  have G := oldLayout l (text:=arg s 6) (show srcR s ∈ external s by simp [external])
  have argSaved := ret_oF G
  refine ⟨y,⟨?_,?_,y.o.dIn,?_⟩,?_,?_,rfl⟩
  · exact (f.readW (r:=⟨w64 (sp s),4⟩) (Region.contains_self _ _)
      (fun r hr => argSaved r (List.mem_cons_of_mem _ hr)) (by decide)).trans h.access.dstArg
  · rw [rd,wr]; exact h.access.argR
  · rw [wr]; exact h.access.wr
  · have aw := (l.stack (incoming s) (by simp [external])).symm.sub_left (incomingSub l)
    exact ((aadFrame l f).readW (r:=⟨argA (caller s) 7,4⟩) (Region.contains_self _ _)
      (fun r hr => List.mem_singleton.mp hr ▸ aw) (by decide)).trans h.ptr
  · rw [rd,wr]; exact h.readable

theorem tailPc (v : GcmImpl) [WSize workBytes v.ctr.scr] {s : State} (l : Layout s) :
    Pc (fun b a => PayloadPre (srcParams s) (caller s) (arg s 7) b a ∧
        arg b.1 8=arg s 9 ∧ Covers [tagR s] b.1.wr)
      (sealTail v) (fun b a => Sealed (srcParams s) (arg s 7) (arg s 9) b.1 b.2 a) := by
  have tagMem : tagR s ∈ external s := by simp [external]
  have safe := (l.stack (tagR s) tagMem).symm
  exact sealTail_pc v _ _ _ _ rfl (oldLayout l (show srcR s ∈ external s by simp [external]))
    (dstLayout l) (writeLayout l) (pieceRegions l) rfl (physicalArgAway l)
    (by simpa only [tagR,toNat_w64] using l.fits _ tagMem) (safe.sub_right (workSub l))
    l.tag (safe.sub_right (slotSub l)).symm

abbrev Equation (s : State) (m : Mem) :=
  encryptWith (ctxCiph s.mem (w64 (arg s 0)) (arg s 1).toNat) (ctxH s.mem (w64 (arg s 0))) 16
    (bytesAt s.mem (w64 (arg s 2)) (arg s 3).toNat) (bytesAt s.mem (w64 (arg s 6)) (arg s 8).toNat)
    (bytesAt s.mem (w64 (arg s 4)) (arg s 5).toNat) =
    (bytesAt m (w64 (arg s 7)) (arg s 8).toNat, bytesAt m (w64 (arg s 9)) 16)

private theorem outside {s : State} (l : Layout s) {r : Region} (hr : r∈external s) :
    ∀ q ∈ [stackR s], r.Disjoint q := by
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact (l.stack r hr).symm

private theorem sourceEquation {s ref e a z : State} (l : Layout s) (h : Ready s ref e)
    (f : Frame (oF workBytes (srcParams s)) e.mem a.mem) (out : Sealed (srcParams s) (arg s 7) (arg s 9) ref a z) :
    Equation s z.mem := by
  have ⟨key,hash⟩ := Proof.AesGcm.ctx_frame h.refFrame (outside l (r:=keyR s) (by simp [external])) l.rounds
  have iv := Proof.Cmac.bytesAt_frame h.refFrame (outside l (r:=ivR s) (by simp [external])) (by omega_using [(arg s 3).isLt])
  have ad := Proof.Cmac.bytesAt_frame h.refFrame (outside l (r:=aadR s) (by simp [external])) (by omega_using [(arg s 5).isLt])
  have pt := Proof.Cmac.bytesAt_frame (h.entryFrame.trans (aadFrame l f)) (outside l (r:=srcR s) (by simp [external]))
    (by omega_using [(arg s 8).isLt])
  have result := out.result
  change encryptWith (ctxCiph ref.mem (w64 (arg s 0)) (arg s 1).toNat) (ctxH ref.mem (w64 (arg s 0))) 16
    (bytesAt ref.mem (w64 (arg s 2)) (arg s 3).toNat) (bytesAt a.mem (w64 (arg s 6)) (arg s 8).toNat)
    (bytesAt ref.mem (w64 (arg s 4)) (arg s 5).toNat) = _ at result
  rw [key,hash,iv,ad,pt] at result
  exact result

theorem publicPost {s z : State} (eqn : Equation s z.mem) : publicContract.post s z := by
  sig_post [publicContract,Spec.Gcm.sealContiguousContract,Spec.Gcm.sealContiguousSig,
    Spec.Gcm.sealContiguousPost,X86.abi,argVal,argBytes,sw32,toNat_w64,Nat.reduceEqDiff,
    Nat.reduceDiv,List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.reduceMul]
  intro key hk
  obtain ⟨cipher,hash,_⟩ := Proof.AesGcm.keyRounds_ctx hk
  unfold Equation at eqn
  rwa [cipher,hash,←Spec.Gcm.encrypt_eq] at eqn

theorem retOutside (s : State) : (retR s).Disjoint (stackR s) := by
  have pos : w64 (caller s)=(stackR s).base+(BitVec.ofNat 64 scrubBytes) := by
    change _=w64 (caller s)-(BitVec.ofNat 64 scrubBytes)+(BitVec.ofNat 64 scrubBytes)
    rw [BitVec.sub_add_cancel]
  unfold retR
  rw [pos]
  exact Offset.disjoint_base _ (by frame_decide) (by frame_decide)

private theorem tagWriteSub {s : State} (l : Layout s) {r : Region}
    (hr : r∈oT workBytes (params s (arg s 7)) 0) : r.Sub (stackR s) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact workPart l 16 48 (by frame_decide)
  · exact workPart l 96 16 (by frame_decide)
  · exact workPart l 0 16 (by frame_decide)
  · exact workPart l 240 (workBytes-240) (by omega_using [workBytes_big])
  · exact callSub l

private theorem retSeal {s : State} (l : Layout s) :
    ∀ r∈sealWrites (srcParams s) (arg s 7) (arg s 9), (retR s).Disjoint r := by
  intro r hr
  rcases List.mem_append.mp hr with text|tag
  · rcases List.mem_cons.mp text with h|h
    · subst r; exact (retOutside s).sub_right (workPart l dataO 4 (by frame_decide))
    · let p := params s (arg s 7)
      have G : OL workBytes p := oldLayout l (show dstR s ∈ external s by simp [external])
      have hr : r∈crFrame workBytes (stOf (work s)) (work s) (sp s) 32 (arg s 7) (arg s 8).toNat := h
      obtain ⟨q,hq,sub⟩ := crFrame_oF (p:=p) G r hr
      apply Region.Disjoint.sub_right _ sub
      rcases List.mem_cons.mp hq with eq|rest
      · subst q; exact l.ret (dstR s) (by simp [external])
      · exact (retOutside s).sub_right (aadWriteSub l (arg s 7) rest)
  · rcases List.mem_cons.mp tag with h|h
    · subst r; exact l.ret (tagR s) (by simp [external])
    · rw [destParams_eq] at h
      exact (retOutside s).sub_right (tagWriteSub l h)

structure Done (s z : State) : Prop where
  saved : z.gpr .ebp=s.gpr .ebp → ∀ r ∈ calleeSaved, r≠.esp → z.gpr r=s.gpr r
  sp : z.gpr .ebp=s.gpr .ebp → z.gpr .esp=sp s
  ret : z.mem.readW (w64 (caller s)) 32=s.mem.readW (w64 (caller s)) 32
  eqn : Equation s z.mem

theorem afterSetup_wp (v : GcmImpl) [WSize workBytes v.ctr.scr] {s ref e : State} (l : Layout s) (h : Ready s ref e) :
    WP isa (.seq (oneAad v.callees) (sealTail v)) e (Done s) := by
  let p := srcParams s
  have G : OL workBytes p := oldLayout l (show srcR s ∈ external s by simp [external])
  refine WP.seq (((oneAad_pc (vg:=v) G).wp (ref,e) e ⟨h.o,rfl⟩).mono ?_)
  intro a ha
  have pay := (tailPc v l).wp (ref,a) a ⟨afterAad l h ha.1 ha.2,h.tag,h.tw⟩
  refine pay.mono fun z out => ⟨?_,?_,?_,sourceEquation l h ha.2 out⟩
  · intro hbp r hr ne
    have abi := out.abi (hbp.trans ((VG.X86.RegUpd.gpr_setReg_of_ne _ _ (by decide)).trans
      (h.saved .ebp (by decide) (by decide))).symm)
    exact ((abi.1 r hr).trans (VG.X86.RegUpd.gpr_setReg_of_ne _ _ ne)).trans (h.saved r hr ne)
  · intro hbp
    have abi := out.abi (hbp.trans ((VG.X86.RegUpd.gpr_setReg_of_ne _ _ (by decide)).trans
      (h.saved .ebp (by decide) (by decide))).symm)
    exact (abi.1 .esp (by decide)).trans (VG.X86.RegUpd.gpr_setReg_self ..)
  · have q : z.mem.readW (w64 (caller s)) 32=a.mem.readW (w64 (caller s)) 32 := out.frame.readW (r:=retR s) (Region.contains_self _ _) (retSeal l) (by decide)
    have f := h.entryFrame.trans (aadFrame l ha.2)
    exact q.trans (f.readW (r:=retR s) (Region.contains_self _ _)
      (fun _ hr => List.mem_singleton.mp hr ▸ retOutside s) (by decide))

end VG.Proof.AesGcm.X86.Contiguous

/-! The caller's argument slots and the private workspace during the IA-32 prologue. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86 VG.Impl.AesGcm.X86 VG.Impl.AesGcm.X86.Contiguous

abbrev allocated (s : State) := allocFrame privateFrameBytes s
abbrev workR (s : State) : Region := ⟨w64 (work s),workBytes⟩
abbrev tempR (s : State) : Region := ⟨w64 (sp s),4⟩
abbrev cell (s : State) (offset : Nat) : Region := ⟨w64 (work s) + BitVec.ofNat 64 offset,4⟩
abbrev firstArgs : List (Nat × Nat) := [(0,ctxO),(1,roundsO),(2,dO)]
abbrev nonceArgs : List (Nat × Nat) := [(3,nO),(3,nlO)]
abbrev otherArgs : List (Nat × Nat) := [(4,aadO),(5,alO),(6,dataO),(8,lenO),(9,tpO)]

structure Bound (s : State) (ps : List (Nat × Nat)) (t : State) : Prop where
  bp : t.gpr .esi = work s
  st : t.gpr .esp = sp s
  stv : slotv t.mem (work s) stP = stOf (work s)
  rd : t.rd = (allocated s).rd
  wr : t.wr = (allocated s).wr
  saved : SavedAt t.mem (work s) (allocated s)
  slots : ∀ p ∈ ps, slotv t.mem (work s) p.2 = arg s p.1
  frame : Frame [stackR s] s.mem t.mem

theorem allocatedWork {s : State} (l : Layout s) : Covers [workR s] (allocated s).wr := by
  apply Covers.of_sub
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨_,List.mem_cons_self,12,?_,by change 12+workBytes≤privateFrameBytes; frame_decide⟩
  exact w64_add (by omega_using [spNat l,l.up,l.down,frameFacts])

theorem allocatedSlot {s : State} : Covers [tempR s] (allocated s).wr := by
  apply Covers.of_sub
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨_,List.mem_cons_self,0,(BitVec.add_zero _).symm,by change 0+4≤privateFrameBytes; frame_decide⟩

theorem workFit {s : State} (l : Layout s) : (work s).toNat + workBytes ≤ 2^32 := by
  rw [workNat l,spNat l]; omega_using [l.up,l.down,frameFacts]

theorem allocatedArgs {s : State} (l : Layout s) :
    Covers [incoming s] ((allocated s).rd ++ (allocated s).wr) :=
  Covers.of_mem fun _ h => List.mem_singleton.mp h ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (l.writable (incoming s) (by simp)))

theorem Bound.args {s t : State} {ps} (b : Bound s ps t) (l : Layout s) {i : Nat} (hi : i < 10) :
    t.mem.readW (argA (caller s) i) 32 = arg s i := by
  apply b.frame.readW (r:=⟨argA (caller s) i,4⟩) (Region.contains_self _ _)
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ((l.stack _ (by simp [external] : incoming s ∈ external s)).symm).sub_left
      (argA_sub hi (by omega_using [l.up]))
  · decide

theorem Bound.advance {s t u : State} {ps qs : List (Nat × Nat)} (b : Bound s ps t)
    {regions : List Region} (writes : Frame regions t.mem u.mem)
    (small : ∀ r ∈ regions, r.Sub (stackR s))
    (saved : ∀ r ∈ regions, (savedR (work s)).Disjoint r)
    (apart : ∀ p ∈ ps, ∀ r ∈ regions, (cell s p.2).Disjoint r)
    (stA : ∀ r ∈ regions, (cell s stP).Disjoint r)
    (slots : ∀ p ∈ qs, slotv u.mem (work s) p.2 = arg s p.1)
    (g : ∀ r, r ≠ .eax → u.gpr r = t.gpr r) (rd : u.rd=t.rd) (wr : u.wr=t.wr) :
    Bound s (qs ++ ps) u := by
  refine ⟨(g _ (by decide)).trans b.bp,(g _ (by decide)).trans b.st,(slot_frame writes stA).trans b.stv,
    rd.trans b.rd,wr.trans b.wr,b.saved.frame writes saved,?_,
    b.frame.trans (writes.sub fun r hr => ⟨_,List.mem_singleton_self _,small r hr⟩)⟩
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact slots p h
  · exact (slot_frame writes (apart p h)).trans (b.slots p h)

theorem startBound {s : State} (l : Layout s) :
    ∃ t, runBlock isa startCode (allocated s) = some t ∧ Bound s [] t := by
  have big := workBytes_big
  obtain ⟨t,run,bp,stv,st,saved,frame,rd,wr⟩ := start_run (allocated s)
    (W:=work s) (by rw [allocFrame_esp]) (allocatedWork l) (workFit l)
  refine ⟨t,run,bp,st.trans (allocFrame_esp ..),stv,rd,wr,saved,by simp,?_⟩
  exact frame.sub fun r hr => ⟨_,List.mem_singleton_self _, by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun a hc => workSub l a (Lay.wSub (by decide : 128+16≤768) big a hc)
    · obtain rfl := List.mem_singleton.mp hr
      exact fun a hc => workSub l a (Lay.wSub (by decide : stP+4≤768) big a hc)⟩

theorem Bound.copy {s t : State} {ps} (b : Bound s ps t) (l : Layout s) (qs : List (Nat × Nat))
    (fields : ∀ p ∈ qs, p.1 < 10 ∧ 144 ≤ p.2 ∧ p.2 + 4 ≤ 768 ∧ p.2 % 4 = 0)
    (old : ∀ p ∈ ps, p.2+4 ≤ 768)
    (apart : ∀ p ∈ ps, ∀ q ∈ qs, p.2+4 ≤ q.2 ∨ q.2+4 ≤ p.2)
    (stq : ∀ q ∈ qs, stP+4 ≤ q.2 ∨ q.2+4 ≤ stP)
    (unique : (qs.map (·.2)).Nodup) :
    ∃ u, runBlock isa (qs.flatMap fun p => keep (callerSlot p.1) p.2) t = some u ∧ Bound s (qs ++ ps) u := by
  have big := workBytes_big
  obtain ⟨u,run,slots,frame,g,rd,wr⟩ := copyCallerSlots qs (fun p hp => ⟨(fields p hp).1,(fields p hp).2.2⟩)
    unique b.st b.bp (b.wr ▸ allocatedWork l) (workFit l) (by rw [b.rd,b.wr]; exact allocatedArgs l)
    (((l.stack _ (by simp [external] : incoming s ∈ external s)).sub_left (workSub l)).symm)
    (by omega_using [l.up])
  refine ⟨u,run,b.advance frame ?_ ?_ ?_ ?_ (fun p hp => (slots p hp).trans (b.args l (fields p hp).1)) g rd wr⟩
  · intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact fun a hc => workSub l a (Lay.wSub (fields q hq).2.2.1 big a hc)
  · intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact Lay.w_w (.inl (fields q hq).2.1) (by decide) (fields q hq).2.2.1
  · intro p hp r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact Lay.w_w (apart _ hp _ hq) (old _ hp) (fields q hq).2.2.1
  · intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact Lay.w_w (stq q hq) (by decide) (fields q hq).2.2.1

theorem Bound.nonce {s t : State} {ps} (b : Bound s ps t) (l : Layout s)
    (old : ∀ p ∈ ps, p.2+4 ≤ 768)
    (apart : ∀ p ∈ ps, ∀ q ∈ nonceArgs, p.2+4 ≤ q.2 ∨ q.2+4 ≤ p.2) :
    ∃ u, runBlock isa (keep (callerSlot 3) nO ++ ([.store (at_ .esi nlO) .eax] : List Instr)) t = some u ∧
      Bound s (nonceArgs ++ ps) u := by
  have big := workBytes_big
  have read := allocatedArgs l _ _ ⟨_,List.mem_singleton_self _,argA_contains (by decide : 3 < 10)
    (by omega_using [l.up])⟩
  obtain ⟨u,run,mem,g,rd,wr⟩ := copyNonceLength b.st b.bp (workFit l) (b.wr ▸ allocatedWork l)
    (by rw [b.rd,b.wr]; exact read)
  let regions := nonceArgs.map (keepR (work s))
  have fr : Frame regions t.mem u.mem := by
    rw [mem]
    apply Frame.writeW _ (by simp [regions,keepR]) _ (Region.contains_self _ _)
    exact (Frame.refl _ _).writeW (by simp [regions,keepR]) _ (Region.contains_self _ _)
  have fields : ∀ q ∈ nonceArgs, 144 ≤ q.2 ∧ q.2+4 ≤ 768 := by decide
  refine ⟨u,run,b.advance fr ?_ ?_ ?_ ?_ ?_ g rd wr⟩
  · intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact fun a hc => workSub l a (Lay.wSub (fields _ hq).2 big a hc)
  · intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact Lay.w_w (.inl (fields _ hq).1) (by decide) (fields _ hq).2
  · intro p hp r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact Lay.w_w (apart p hp q hq) (old p hp) (fields _ hq).2
  · have stq : ∀ q ∈ nonceArgs, stP+4 ≤ q.2 ∨ q.2+4 ≤ stP := by decide
    intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact Lay.w_w (stq q hq) (by decide) (fields _ hq).2
  · intro p hp
    simp only [nonceArgs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · rw [slotv_eq,mem,Mem.readW_writeW_sep (Offset.sep _ (.inr (by decide)) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_self32]
      exact b.args l (by decide)
    · rw [slotv_eq,mem,Mem.readW_writeW_self32]; exact b.args l (by decide)

abbrev allArgs := otherArgs ++ (nonceArgs ++ (firstArgs ++ []))

abbrev endCode : List Instr :=
  [.mov .eax (argOp (callerSlot 7)), .store (at_ .esp 0) .eax,
   .mov .eax (imm 0), .store (at_ .esi zO) .eax]

theorem Bound.finish {s t : State} (b : Bound s allArgs t) (l : Layout s) :
    ∃ u, runBlock isa endCode t = some u ∧ Bound s allArgs u ∧
      slotv u.mem (work s) zO = 0 ∧ u.mem.readW (w64 (sp s)) 32 = arg s 7 := by
  have big := workBytes_big
  have get := allocatedArgs l _ _ ⟨_,List.mem_singleton_self _,argA_contains (by decide : 7 < 10)
    (by omega_using [l.up])⟩
  have slot := allocatedSlot (s:=s) _ _ ⟨_,List.mem_singleton_self _,Region.contains_self _ _⟩
  obtain ⟨u,run,mem,g,rd,wr⟩ := finishSlots b.st b.bp (workFit l) (b.wr ▸ allocatedWork l)
    (by rw [b.rd,b.wr]; exact get) (b.wr ▸ slot)
  let regions := [tempR s,cell s zO]
  have fr : Frame regions t.mem u.mem := by
    rw [mem]
    apply Frame.writeW _ (by simp [regions,cell]) _ (Region.contains_self _ _)
    exact (Frame.refl _ _).writeW (by simp [regions,tempR,sp]) _ (Region.contains_self _ _)
  have sep := (slotWork l).sub_right (Lay.wSub (by decide : zO+4≤768))
  refine ⟨u,run,b.advance (qs:=[]) fr ?_ ?_ ?_ ?_ (by simp) g rd wr,?_,?_⟩
  · intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · exact slotSub l
    · obtain rfl := List.mem_singleton.mp hr; exact fun a hc => workSub l a (Lay.wSub (by decide) big a hc)
  · intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · exact (slotWork l).symm.sub_left (Lay.wSub (by decide))
    · obtain rfl := List.mem_singleton.mp hr; exact Lay.w_w (.inl (by decide)) (by decide) (by decide)
  · have bounds : ∀ p ∈ allArgs, p.2+4≤768 ∧ (p.2+4≤zO ∨ zO+4≤p.2) := by decide
    intro p hp r hr; rcases List.mem_cons.mp hr with rfl | hr
    · exact (slotWork l).symm.sub_left (Lay.wSub (bounds _ hp).1)
    · obtain rfl := List.mem_singleton.mp hr; exact Lay.w_w (bounds _ hp).2 (bounds _ hp).1 (by decide)
  · intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · exact (slotWork l).symm.sub_left (Lay.wSub (by decide))
    · obtain rfl := List.mem_singleton.mp hr; exact Lay.w_w (.inr (by decide)) (by decide) (by decide)
  · rw [slotv_eq,mem,Mem.readW_writeW_self32]; rfl
  · rw [mem,Mem.readW_writeW_sep (sep.sep (Region.contains_self _ _) (Region.contains_self _ _)) (by decide),Mem.readW_writeW_self32]
    exact b.args l (by decide)

theorem setupSlots {s : State} (l : Layout s) :
    ∃ t, runBlock isa setup (allocated s) = some t ∧ Bound s allArgs t ∧
      slotv t.mem (work s) zO = 0 ∧ t.mem.readW (w64 (sp s)) 32 = arg s 7 := by
  obtain ⟨t0,a,h0⟩ := startBound l
  obtain ⟨t1,b,h1⟩ := h0.copy l firstArgs (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t2,c,h2⟩ := h1.nonce l (by decide) (by decide)
  obtain ⟨t3,d,h3⟩ := h2.copy l otherArgs (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t4,e,h4,z,dst⟩ := h3.finish l
  have run := runBlock_app_of (runBlock_app_of (runBlock_app_of (runBlock_app_of a b) c) d) e
  have code : setup = startCode ++ (firstArgs.flatMap fun p => keep (callerSlot p.1) p.2) ++
      (keep (callerSlot 3) nO ++ ([.store (at_ .esi nlO) .eax] : List Instr)) ++
      (otherArgs.flatMap fun p => keep (callerSlot p.1) p.2) ++ endCode := by
    simp [setup,startCode,firstArgs,otherArgs,endCode,List.append_assoc]
  exact ⟨t4,code ▸ run,h4,z,dst⟩

end VG.Proof.AesGcm.X86.Contiguous

/-! Connect the physical prologue to the GCM pieces' private calling convention. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86 VG.Impl.AesGcm.X86 VG.Impl.AesGcm.X86.Contiguous

/-- The old GCM pieces number the detached tag at argument 8. Rebase their
reference stack by one word, retaining the post-setup memory and permissions. -/
private def reference (s t : State) : State :=
  { s.setReg .esp (caller s + 4#32) with mem := t.mem, rd := t.rd, wr := t.wr }

private theorem referenceTag {s t : State} (b : Bound s allArgs t) (l : Layout s) :
    arg (reference s t) 8 = arg s 9 := by
  have addr : (caller s + 4#32) + 36#32 = caller s + 40#32 := BitVec.add_assoc _ _ _
  change t.mem.readW (w64 ((caller s + 4#32) + 36#32)) 32 = arg s 9
  exact (congrArg (fun v => t.mem.readW (w64 v) 32) addr).trans (b.args (i:=9) l (by decide))

private theorem referenceSaved {s t : State} (b : Bound s allArgs t) :
    SavedAt t.mem (work s) (reference s t) := by
  obtain ⟨b0,b1,b2⟩ := b.saved
  exact ⟨b0,b1,b2⟩

private theorem Bound.readable {s t : State} {ps} (b : Bound s ps t) {r : Region} (mem : r ∈ s.rd ++ s.wr) : Covers [r] (t.rd ++ t.wr) := by
  rw [b.rd,b.wr]
  apply Covers.of_mem
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  rcases List.mem_append.mp mem with hm | hm
  · exact List.mem_append_left _ hm
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)

private theorem Bound.writable {s t : State} {ps} (b : Bound s ps t) {r : Region} (mem : r ∈ s.wr) : Covers [r] t.wr := by
  rw [b.wr]
  exact Covers.of_mem fun q hq => List.mem_singleton.mp hq ▸ List.mem_cons_of_mem _ mem

private theorem readyOfBindings {s t : State} (l : Layout s) (b : Bound s allArgs t)
    (zero : slotv t.mem (work s) zO = 0) (dst : t.mem.readW (w64 (sp s)) 32 = arg s 7) :
    Ready s (reference s t) t := by
  have wk := b.wr ▸ allocatedWork l
  have stmem : Covers [⟨w64 (stOf (work s)),80⟩] t.wr := by
    apply Covers.trans _ wk
    apply Covers.of_sub
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨_,List.mem_singleton_self _,16,stOf_w64 (workFit l) workBytes_big,by change 16+80≤workBytes; frame_decide⟩
  have spmem : Covers [tempR s] t.wr := b.wr ▸ allocatedSlot
  have src := b.readable (l.readable (srcR s) (by simp))
  have iv := b.readable (l.readable (ivR s) (by simp))
  have aad := b.readable (l.readable (aadR s) (by simp))
  have key := b.readable (l.readable (keyR s) (by simp))
  have tag := referenceTag b l
  have sv := referenceSaved b
  have env : Env workBytes (arg s 0) (stOf (work s)) (work s) (sp s) t :=
    ⟨b.bp,b.st,key,stmem,wk,b.slots (0,ctxO) (by decide),b.stv⟩
  have rounds : RoundsAt t.mem (work s) (arg s 1).toNat :=
    ⟨(b.slots (1,roundsO) (by decide)).trans (ofNat_toNat32 _).symm,l.rounds⟩
  have o : OEnv workBytes (srcParams s) (reference s t) t :=
    ⟨env,rounds,b.slots (4,aadO) (by decide),b.slots (5,alO) (by decide),b.slots (6,dataO) (by decide),
     b.slots (8,lenO) (by decide),zero,b.slots (3,nlO) (by decide),(b.slots (9,tpO) (by decide)).trans tag.symm,
     sv,rfl,rfl,rfl,rfl,rfl,rfl,iv,aad,src⟩
  refine ⟨⟨o,b.slots (2,dO) (by decide),b.slots (3,nO) (by decide),rfl,rfl,Frame.refl _ _⟩,
    ⟨dst,spmem.right,src,b.writable (l.writable (dstR s) (by simp))⟩,b.args (i:=7) l (by decide),?_,tag,
    b.writable (l.writable (tagR s) (by simp)),b.frame,b.frame,?_⟩
  · rw [b.rd,b.wr]
    exact allocatedArgs l _ _ ⟨_,List.mem_singleton_self _,argA_contains (by decide : 7<10) (by omega_using [l.up])⟩
  · intro r _ hr; simp [reference,State.setReg,hr]

theorem setupReady {s : State} (l : Layout s) :
    WP isa (.block setup) (allocated s) fun t => ∃ ref, Ready s ref t := by
  obtain ⟨t,run,b,z,d⟩ := setupSlots l
  exact WP.of_runBlock ⟨t,run,_,readyOfBindings l b z d⟩

end VG.Proof.AesGcm.X86.Contiguous

/-! The contiguous IA-32 public entry, including the allocation and release of its private frame. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86 VG.X86.RegUpd VG.Impl.AesGcm.X86

abbrev SetupOk := ∀ s : State, Layout s →
  WP isa (.block Impl.AesGcm.X86.Contiguous.setup) (Gather.allocated privateFrameBytes s) fun e => ∃ ref, Ready s ref e

private theorem srcParams_eq {s t : State} (h : pubN 10 s t) : srcParams t=srcParams s := by
  have sp : Contiguous.sp t=Contiguous.sp s := congrArg (·-(BitVec.ofNat 32 privateFrameBytes)) h.1.symm
  refine Prod.ext sp ?_
  funext i
  by_cases six : i=6
  · subst i; exact (h.2 6 (by decide)).symm
  by_cases seven : i=7
  · subst i; exact (h.2 8 (by decide)).symm
  by_cases eight : i=8
  · subst i; exact congrArg (·+12#32) sp
  by_cases publicWord : i<6
  · simpa only [srcParams,params,six,seven,eight,publicWord,ite_true,ite_false] using (h.2 i (by omega)).symm
  · simp only [srcParams,params,six,seven,eight,publicWord,ite_false]

omit [FrameSize] in
private theorem fixedCT {P : State → Prop} {c : Prog isa} {s t : State}
    (ct : CT P c) (hs : P s) (ht : P t) : RelCT isa (Eq2 s t) c TT :=
  RelCT.mono ct (fun _ _ ⟨rfl,rfl⟩ => ⟨hs,ht⟩) fun _ _ _ => trivial

theorem afterSetup_rel (v : GcmImpl) [WSize workBytes v.ctr.scr] {s t ref ref' e e' : State} (l : Layout s) (l' : Layout t)
    (hp : pubN 10 s t) (h : Ready s ref e) (k : Ready t ref' e') :
    RelCT isa (Eq2 e e') (.seq (oneAad v.callees) (sealTail v)) TT := by
  have p := srcParams_eq hp
  have j := oneAad_pc (vg:=v) (oldLayout l (show srcR s∈external s by simp [external]))
  have ko : OEnt workBytes (srcParams s) ref' e' := p ▸ k.o
  refine rel_seq (fixedCT j.ct ⟨(ref,e),h.o,rfl⟩ ⟨(ref',e'),ko,rfl⟩)
    (j.wp (ref,e) e ⟨h.o,rfl⟩) (j.wp (ref',e') e' ⟨ko,rfl⟩) ?_
  intro a b ha hb
  change OAad workBytes (srcParams s) ref' b ∧ Frame (oF workBytes (srcParams s)) e'.mem b.mem at hb
  rw [←p] at hb
  have kb := afterAad l' k hb.1 hb.2
  have tc := tailPc v l
  refine fixedCT tc.ct ⟨(ref,a),afterAad l h ha.1 ha.2,h.tag,h.tw⟩ ⟨(ref',b),?_,?_,?_⟩
  · rw [←p,show caller s=caller t from hp.1,hp.2 7 (by decide)]; exact kb
  · exact k.tag.trans (hp.2 9 (by decide)).symm
  · simpa only [tagR,hp.2 9 (by decide)] using k.tw

theorem publicArgs {s t : State} (hp : publicContract.pub s t) : pubN 10 s t := by
  sig_pub [publicContract,Spec.Gcm.sealContiguousContract,Spec.Gcm.sealContiguousSig,Spec.Gcm.sealPre,
    X86.abi,argVal,↓reduceIte,Nat.reduceEqDiff,argBytes,Nat.reduceDiv,List.sum_cons,List.sum_nil,
    Nat.reduceAdd,Nat.reduceMul,sw32,toNat_w64] at hp
  obtain ⟨sp,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := hp
  refine ⟨sp, fun i hi => ?_⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9]

theorem constantTime (v : GcmImpl) [WSize workBytes v.ctr.scr] (setup : SetupOk) :
    ConstantTime isa publicContract.pre publicContract.pub (Impl.AesGcm.X86.Contiguous.sealContiguous v.callees) := by
  apply ct_of
  intro s t hs ht pub
  have hp := publicArgs pub
  have l := public_layout hs
  have l' := public_layout ht
  apply Gather.rel_alloc
  refine rel_seq (setup_rel (congrArg (·-(BitVec.ofNat 32 privateFrameBytes)) hp.1)) (setup s l) (setup t l') ?_
  intro a b ha hb
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  exact afterSetup_rel v l l' hp hx hy

open VG.Impl.AesGcm.X86.Contiguous (body sealContiguous)

/-- The shared body preserves the hardware stack pointer between allocation and release. -/
theorem bodySafe (v : GcmImpl) : (body v.callees).all (fun i => !isa.writesSp i)=true := by
  simp only [body,Open.decTo,Open.wholeTo,Open.ctrToCall,absorb,absorbHead,absorbWhole,ctrCall,flush,
    ghCall,ghash1,j0,j0hash,lens,oneAad,oneTag,tag,tagOut,Code.all,GcmImpl.callees,
    v.ctr.spSafe,v.gh.spSafe,Bool.and_true]
  cases size with | mk b => cases b <;> decide +kernel

theorem coreFp (v : GcmImpl) : noFp (sealContiguous v.callees) = true := by
  simp only [noFp,sealContiguous,body,Open.decTo,Open.wholeTo,Open.ctrToCall,absorb,absorbHead,absorbWhole,ctrCall,
    flush,ghCall,ghash1,j0,j0hash,lens,oneAad,oneTag,tag,tagOut,Code.all,GcmImpl.callees,
    ctr_fp v,gh_fp v,Bool.and_true]
  cases size with | mk b => cases b <;> decide +kernel

theorem coreSafe (v : GcmImpl) : (sealContiguous v.callees).all (fun i => !isa.writesSp i)=true := by
  change ((true && _) && true)=true
  rw [bodySafe]; rfl

private theorem releaseSub {s : State} (l : Layout s) : (below (caller s) privateFrameBytes).Sub (stackR s) := by
  have st : below (caller s) scrubBytes=stackR s := (below_eq l.down).symm
  rw [←st]
  exact X86.below_sub (Nat.le_add_right _ _) l.down

private theorem releaseEqn {s z : State} (l : Layout s) {m : Mem} (h : Equation s z.mem)
    (f : Frame [below (caller s) privateFrameBytes] z.mem m) : Equation s m := by
  have away {r : Region} (hr : r∈external s) : ∀ q∈[below (caller s) privateFrameBytes], r.Disjoint q :=
    fun _ hq => List.mem_singleton.mp hq ▸ (l.stack _ hr).symm.sub_right (releaseSub l)
  exact h.trans (Prod.ext (Proof.Cmac.bytesAt_frame f (away (r:=dstR s) (by simp [external])) (by omega_using [(arg s 8).isLt])).symm
    (Proof.Cmac.bytesAt_frame f (away (r:=tagR s) (by simp [external])) (by decide)).symm)

theorem correct (v : GcmImpl) [WSize workBytes v.ctr.scr] (setup : SetupOk) (s : State) (hs : publicContract.pre s) :
    WP isa (sealContiguous v.callees) s fun z => abiPreserved s z ∧ publicContract.post s z := by
  have l := public_layout hs
  refine WP.of_fp (coreFp v) ?_
  apply Gather.WP.alloc ⟨by frame_decide,by frame_decide,by frame_decide⟩ (by change privateFrameBytes≤(caller s).toNat; omega_using [l.down,frameFacts])
    (VG.X86.noSp_of_all (bodySafe v))
  refine WP.seq ((setup s l).mono ?_)
  intro e he
  obtain ⟨ref,h⟩ := he
  refine (afterSetup_wp v l h).mono ?_
  intro out done m u f hbp
  obtain e₁ : out.gpr .ebp = s.gpr .ebp :=
    (gpr_setReg_of_ne out (r := .esp) (out.gpr .esp + BitVec.ofNat 32 privateFrameBytes)
      (by decide : ¬Reg.ebp = .esp)).symm.trans hbp
  refine ⟨⟨?_,?_⟩,publicPost (releaseEqn l done.eqn f)⟩
  · intro r hr
    by_cases eq : r=.esp
    · subst r
      change out.gpr .esp+(BitVec.ofNat 32 privateFrameBytes)=caller s
      rw [done.sp e₁]; exact BitVec.sub_add_cancel _ _
    · exact (gpr_setReg_of_ne _ _ eq).trans (done.saved e₁ r hr eq)
  · change m.readW (w64 (caller s)) 32=_
    refine Eq.trans (f.readW (r:=retR s) (Region.contains_self _ _) ?_ (by decide)) done.ret
    exact fun _ hq => List.mem_singleton.mp hq ▸ (retOutside s).sub_right (releaseSub l)

def witness : State where
  gpr r := match r with | .esp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := fun a => if a=0x8005 then 0x10 else if a=0x8008 then 10 else if a=0x8029 then 0x50 else 0
  rd := [⟨0x1000,256⟩,⟨0,0⟩,⟨0,0⟩]
  wr := [⟨0,0⟩,⟨0x5000,16⟩,⟨0x8004,40⟩]

theorem satisfiable : ∃ s, publicContract.pre s := by
  obtain ⟨b⟩ := size
  cases b
  all_goals
    refine ⟨witness,?_⟩
    sig_pre [publicContract,Spec.Gcm.sealContiguousContract,Spec.Gcm.sealContiguousSig,Spec.Gcm.sealPre,
      X86.abi,argVal,argSlots,argBytes,sw32,toNat_w64,↓reduceIte,Nat.reduceEqDiff,Nat.reduceDiv,
      List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.reduceMul,Sig.bufs,Sig.lists,
      witness,arg,argAddr,Mem.readW,Mem.read]
    simp
    repeat' apply And.intro
    all_goals first | decide | exact Region.disjoint_of_sep (by decide)

theorem verified (v : GcmImpl) [WSize workBytes v.ctr.scr] (setup : SetupOk) : Verified target (sealContiguous v.callees) publicContract :=
  ⟨correct v setup,constantTime v setup,satisfiable⟩

end VG.Proof.AesGcm.X86.Contiguous

/-! Scrub the private IA-32 frame and caller-scratch registers after sealing. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86.Contiguous
open VG.Impl.AesGcm.X86.Contiguous (FrameSize privateFrameBytes workBytes scrubBytes)
variable [size : FrameSize]
open VG VG.X86 VG.X86.Scrub VG.Impl.AesGcm.X86

theorem public_postOut : VG.X86.Scrub.PostOut publicContract 0 := by
  apply VG.X86.Scrub.postOut_of_local (leak := none) VG.X86.Scrub.ScrubAbi.plain
  intro vs _ _ _ _ hlen hb h
  match_len vs, hlen with
  | [ctx, rounds, nonce, nl, aad, al, src, dst, len, tag], _ =>
    by_cases eq : src = dst
    all_goals
      simp only [Spec.Gcm.sealContiguousSig, Sig.bufs, eq, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk
      apply (h key hk).trans
      apply Prod.ext
      · first | exact (Scrub.bytesAt_of hb.2.2.2.1 (Scrub.len_le len)).symm | exact (Scrub.bytesAt_of hb.2.2.2.2.1 (Scrub.len_le len)).symm
      · first | exact (Scrub.bytesAt_of hb.2.2.2.2 (Nat.le_refl 16)).symm | exact (Scrub.bytesAt_of hb.2.2.2.2.2 (Nat.le_refl 16)).symm

private theorem stub_side : scrubFSide (Impl.AesGcm.X86.Contiguous.sealContiguous Scrub.stub) [] scrubBytes = true := by
  cases size with | mk b => cases b <;> lit_decide

theorem scrub_side (v : GcmImpl) : scrubFSide (Impl.AesGcm.X86.Contiguous.sealContiguous v.callees) [] scrubBytes = true := by
  obtain ⟨hc,hk,hg⟩ := Scrub.holes v
  exact scrubFSide_of_fill (n:=0) (by fill_calls) stub_side (hW := by frame_decide)

omit [FrameSize] in
theorem sizeFor (v : GcmImpl) : WSize (@workBytes (FrameSize.forScratch v.ctr.scr)) v.ctr.scr := by
  change WSize (if decide (v.ctr.scr ≤ 256) then 768 else 2560) v.ctr.scr
  by_cases fits : v.ctr.scr ≤ 256
  · simpa [fits] using WSize.small fits
  · simpa [fits] using WSize.full v.ctr

/-- `verifiedScrub` without the frame record. -/
theorem verifiedScrubBody (v : GcmImpl) [WSize workBytes v.ctr.scr] :
    VerifiedScrubbed target (Impl.AesGcm.X86.Contiguous.scrubbedBody v.callees) publicContract 0 :=
  verifiedScrubbedAll (api:=Spec.Gcm.sealContiguousApi)
    {code := Impl.AesGcm.X86.Contiguous.sealContiguous v.callees,
     verified := verified v (fun _ h => setupReady h), spSafe := coreSafe v}
    public_postOut (hs:=scrub_side v)

theorem body_frameable (v : GcmImpl) :
    X86.Scrub.Frameable (Impl.AesGcm.X86.Contiguous.scrubbedBody v.callees) [] scrubBytes :=
  (X86.Scrub.Frameable.of_scrub (scrub_side v) (coreSafe v)).scrubAll _

theorem framed_sat : ∃ s, (Spec.Gcm.sealContiguousContract X86.abi (scrubBytes + 48)).pre s := by
  have h : scrubBytes + 48 ≤ 2 ^ 20 := by cases size with | mk b => cases b <;> decide
  generalize scrubBytes + 48 = N at h
  exact X86.sat_args [0, 10] h (.inl rfl) (by decide +kernel)

theorem verifiedScrub (v : GcmImpl) [WSize workBytes v.ctr.scr] :
    VerifiedScrubbed target (Impl.AesGcm.X86.Contiguous.scrubbed v.callees)
      (Spec.Gcm.sealContiguousContract X86.abi (scrubBytes + 48)) 0 :=
  X86.Scrub.framedWipedOf (K := fun n => Spec.Gcm.sealContiguousContract X86.abi n) (W := scrubBytes)
    (AesGcm.sealContiguous_local X86.abi) framed_sat (verifiedScrubBody v)
    (hc := body_frameable v) (hN := rfl)

theorem scrubbedSafe (v : GcmImpl) :
    (Impl.AesGcm.X86.Contiguous.scrubbed v.callees).all (fun i => !isa.writesSp i)=true :=
  X86.Scrub.framedWiped_spSafe (scrubAll_spSafe (coreSafe v))

end VG.Proof.AesGcm.X86.Contiguous
