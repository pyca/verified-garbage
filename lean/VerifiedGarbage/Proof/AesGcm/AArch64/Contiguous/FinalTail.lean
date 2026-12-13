module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Aligned
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.TagMask
public import VerifiedGarbage.Proof.AesGcm.AArch64.Crypt
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortSeal
import VerifiedGarbage.Proof.Aes.AArch64.Aese.Ctr32
import VerifiedGarbage.Proof.Aes.Bitsliced
import VerifiedGarbage.Proof.Aes.Blocks
import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GenericAlignedCT
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Impl.AesGcm.AArch64
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Tag
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Tail
meta import VerifiedGarbage.Impl.Gcm.AArch64.Stitch
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase

/-! Encrypt a live counter into the final partial block’s keystream buffer. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Tag
open VG VG.AArch64 VG.Proof.Aes.AArch64.Aese
open VG.Impl.AesGcm.AArch64.Contiguous.Tag (counter)
open VG.Proof.Gcm.AArch64.Stitch (sch)
open VG.Impl.Gcm.AArch64.Stitch (byRounds)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_taint)

structure CounterOut (nr : Nat) (s t : State) : Prop where
  bytes : ∃ v : BitVec 128, st v = Spec.Aes.cipher nr (sch nr s) (st (s.mem.readW (s.gpr .x20+48#64) 128)) ∧
    t.mem = s.mem.write (s.gpr .x20+64#64) 16 v
  reg : ∀ r, r ≠ .x13 → r ≠ .x14 → t.gpr r = s.gpr r
  vec : ∀ r, r ∉ changed → t.v r = s.v r
  sp : t.sp = s.sp
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem counter_ok {nr : Nat} (rounds : nr = 10 ∨ nr = 12 ∨ nr = 14) (s : State)
    (roundReg : s.gpr .x22 = BitVec.ofNat 64 nr) (key : keyReadable nr s)
    (ctrRead : InRegions (s.rd++s.wr) (s.gpr .x20+48#64) 16)
    (outWrite : InRegions s.wr (s.gpr .x20+64#64) 16) :
    WP isa (byRounds counter) s (CounterOut nr s) := by
  apply Stitch.byRoundsG_ok rounds roundReg
  intro u ug um uv usp ur uw
  have stp := ug .x20 (by decide) (by decide)
  have kp := ug .x21 (by decide) (by decide)
  have keys : keyReadable nr u := by simpa only [keyReadable,ur,uw,kp] using key
  have rd : InRegions (u.rd++u.wr) (u.gpr .x20+48#64) 16 := by rwa [ur,uw,stp]
  unfold counter
  rw [WP.block_append_iff]
  refine (maskAt_ok (offset := 48) (by decide) (by omega_using [rounds]) u keys rd).mono ?_
  intro b ⟨val,frame⟩
  have wr : InRegions b.wr (b.gpr .x20+64#64) 16 := by rwa [frame.wr,uw,frame.gpr,stp]
  refine WP.block_cons_iff.mpr ⟨_,exec_strq (s := b) (t := .v28) (n := .x20) (off := 64) (by decide) wr,WP.block_nil ?_⟩
  refine ⟨⟨b.v .v28,?_,?_⟩,fun r h j => (congrFun frame.gpr r).trans (ug r h j),
    fun r h => (frame.v r h).trans (congrFun uv r),frame.sp.trans usp,frame.rd.trans ur,frame.wr.trans uw⟩
  · have ks : Proof.Gcm.AArch64.Stitch.sch nr u = Proof.Gcm.AArch64.Stitch.sch nr s := by
      unfold Proof.Gcm.AArch64.Stitch.sch Proof.Gcm.AArch64.Stitch.kp
      rw [um,kp]
    rw [ks,um,stp] at val
    exact val
  · change b.mem.write (b.gpr .x20 + 64#64) 16 _ = _
    rw [frame.mem,um,frame.gpr,stp]

private theorem cipherStore (m : Mem) (dst src : Addr) (v : BitVec 128) (nr : Nat) (keys : List Byte)
    (enc : st v = Spec.Aes.cipher nr keys (st (m.readW src 128))) :
    Spec.Gcm.blockAt (m.write dst 16 v) dst = Spec.Gcm.aesWith nr keys (Spec.Gcm.blockAt m src) := by
  apply Proof.Aes.block_ext
  intro i hi
  have stored : (m.write dst 16 v).readW dst 128 = v := Proof.Gcm.AArch64.Pmull.read_write16 m dst v
  rw [Proof.Aes.toBytes_blockAt _ _ hi,← Proof.Aes.Vector.vbyte_readW (m.write dst 16 v) dst hi,
    stored,← Proof.Aes.Vector.getD_st _ hi,enc,
    Spec.Gcm.aesWith,inputState,Proof.Aes.toBytes_ofBytes (by simp) hi,Proof.Aes.getD_eq _ hi,
    List.getD_eq_getElem?_getD,Vector.getElem?_toList,Vector.getElem?_eq_getElem hi,Option.getD_some]

theorem counterAt_ok {wn nr : Nat} {Ctx St W SP : Addr} {s : State} (e : Env wn Ctx St W SP s)
    (rounds : nr=10 ∨ nr=12 ∨ nr=14) (roundReg : s.gpr .x22=BitVec.ofNat 64 nr) :
    WP isa (byRounds counter) s fun t => CounterOut nr s t ∧ Frame [⟨St+64#64,16⟩] s.mem t.mem ∧
      Spec.Gcm.blockAt t.mem (St+64#64) = ciphOf s.mem Ctx nr (Spec.Gcm.blockAt s.mem (St+48#64)) := by
  have keys : keyReadable nr s := by
    intro j hj
    rw [e.x21]
    exact e.perm.ctxR (by omega_using [rounds,hj])
  refine (counter_ok rounds s roundReg keys (by rw [e.x20]; exact e.perm.stR (by decide))
    (by rw [e.x20]; exact e.perm.stW (by decide))).mono ?_
  intro t h
  obtain ⟨v,cipher,mem⟩ := h.bytes
  rw [e.x20] at cipher mem
  refine ⟨h,mem ▸ (Frame.refl _ _).write (r := ⟨St+64#64,16⟩) (by simp) v (Region.contains_self _ _),?_⟩
  rw [mem]
  simpa only [Proof.Gcm.AArch64.Stitch.sch,Proof.Gcm.AArch64.Stitch.kp,e.x21] using
    cipherStore s.mem (St+64#64) (St+48#64) v nr _ cipher

end VG.Proof.AesGcm.AArch64.Contiguous.Tag

end

/-! Only a streaming caller needs the incremented counter after encrypting its final
partial block. The terminal seal tracks that increment as a mathematical value. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Tail
open VG VG.AArch64 VG.Spec.Gcm VG.Proof.Gcm
open VG.Impl.AesGcm.AArch64 (mov ptr crArgsG)
open VG.Impl.AesGcm.AArch64.Contiguous.Tail (finalAligned wordTail firstCall)
open DirectGather.Generic (EncryptedWith)
variable {wn R P n j : Nat} {Ctx St W SP D O : Addr} {k l : Reg → Addr} {iv : Block} {s t : State} {m : Mem}

abbrev terminalCounter (n : Nat) : Block → Block := if n%16 = 0 then id else inc32

private theorem counterPost (L : Lay wn Ctx St W) (h : CrMidG wn true Ctx St W SP k R iv P D O n m j s)
    (small : n-j<16) (positive : n-j ≠ 0) (o : Tag.CounterOut R s t) (f : Frame [⟨St+64#64,16⟩] s.mem t.mem)
    (val : blockAt t.mem (St+64) = ciphOf s.mem Ctx R (blockAt s.mem (St+48))) :
    Cr3Using inc32 wn true Ctx St W SP k R iv P D O n m j t := by
  have reg (r : Reg) (a : r ≠ .x13) (b : r ≠ .x14) := o.reg r a b
  have env := h.env.keep (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> exact reg _ (by decide) (by decide)) o.sp o.rd o.wr
  have ow := OutAt.dataW h.outAt h.data
  have kd := ciph_frame h.frame (ctx_crFrame L ow) h.rounds
  have cf : blockAt t.mem (St+48) = blockAt s.mem (St+48) := by
    apply blockAt_frame f
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact Offset.disjoint St (.inl (by decide)) (by decide) (by decide)
  have slot (r : Region) (sep : r.Disjoint ⟨St,80⟩) :
      ∀ q ∈ [((⟨St+64#64,16⟩ : Region))], r.Disjoint q := by
    intro q hq; obtain rfl := List.mem_singleton.mp hq
    exact sep.sub_right (Lay.stSub (by decide))
  refine ⟨env,?_,h.le,small,(reg _ (by decide) (by decide)).trans h.x23,(reg _ (by decide) (by decide)).trans h.x24,
    (reg _ (by decide) (by decide)).trans h.x25,data_of_eq h.data o.rd o.wr,?_,?_,?_,?_,h.whole,?_,
    h.outAt.of_eq o.rd o.wr (reg _ (by decide) (by decide))⟩
  · intro r hr; change r ∈ [Reg.x22,.x27,.x28] at hr
    have g := h.kept r hr
    simp at hr; rcases hr with rfl|rfl|rfl <;> exact (reg _ (by decide) (by decide)).trans g
  · intro empty _; exact (positive empty).elim
  · intro _ hc
    exact ⟨s.mem,h.ctr hc,val.trans (by rw [kd]; rfl),congrArg inc32 cf⟩
  · intro hc
    rw [bytesAt_frame f (slot _ ((ow.take h.le).ok.st)) (by have := ow.ok.lt; omega)]
    exact h.done hc
  · rw [bytesAt_frame f (slot _ ((dataOk_of h.data).drop h.le).st) (by have := ow.ok.lt; omega)]
    exact h.rest
  · exact h.frame.trans (f.sub fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact
      ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),Offset.sub St (by decide) (by decide)⟩)

theorem finalAligned_ok (L : Lay wn Ctx St W) (v : GcmImpl)
    (a : CrInG wn true Ctx St W SP k R P D O n s) (hP : P%16=0)
    (hc : Ctr s.mem (St+48) (St+64) (ciphOf s.mem Ctx R) iv P) (hv : v.ctr.scratch ≤ wn-512) :
    WP isa (finalAligned v.callees) s (EncryptedWith (terminalCounter n) wn Ctx St W SP k R iv P D O n s.mem) := by
  refine WP.seq ((crArgsG_ok L true (a.mid (icb := iv) hP)).mono fun _ call => WP.seq
    ((first_ok L v call (ciph_frame call.frame (ctx_crFrame L (OutAt.dataW a.outAt a.data)) a.rounds) hv).mono ?_))
  intro u ⟨h,small⟩
  refine WP.ite _ (eval_zero h.x24 (by omega_arith)) (fun e => ?_) (fun e => ?_)
  · have zero := of_decide_eq_true e
    have eqn : 0+16*((n-0)/16) = n := by omega_arith
    have complete : n%16=0 := by omega_arith
    rw [eqn] at h
    exact WP.of_runBlock ⟨_,rfl,⟨h.env,h.kept,h.x23,h.outAt.2.2,
      by rw [h.x24,Nat.sub_self]; rfl,by rw [h.x25]; congr 1; omega_arith,
      by rw [terminalCounter,ite_eq_left complete]; exact h.ctr hc,h.done hc,h.frame⟩⟩
  · have positive := of_decide_eq_false e
    have leftover : n%16≠0 := by omega_arith
    simp only [terminalCounter,ite_eq_right leftover]
    refine WP.seq ((Tag.counterAt_ok h.env h.rounds h.x22).mono ?_)
    intro t ⟨co,fr,ct⟩
    exact DirectGather.Generic.directTailWith_ok (fun a b c d e f g h => words_ok a b c d e f g h)
      (counterPost L h small positive co fr ct) hc positive

theorem finalAligned_rel (L : Lay wn Ctx St W) (v : GcmImpl)
    (a : CrInG wn true Ctx St W SP k R P D O n s) (b : CrInG wn true Ctx St W SP l R P D O n t)
    (hP : P%16=0) (hv : v.ctr.scratch ≤ wn-512) : RelCT isa (Eq2 s t) (finalAligned v.callees) TT := by
  have hc {σ : State} {k' : Reg → Addr} (h : CrInG wn true Ctx St W SP k' R P D O n σ)
      {m' : Mem} (f : Frame (crFrame wn St W O n) σ.mem m') :=
    ciph_frame f (ctx_crFrame L (OutAt.dataW h.outAt h.data)) h.rounds
  refine rel_seq (rel_taint [.x19,.x20,.x21,.x22,.x23,.x24] (a.env.sp.trans b.env.sp.symm)
      (by agree_tac [a.env.x19,b.env.x19,a.env.x20,b.env.x20,a.env.x21,b.env.x21,
        a.x22,b.x22,a.x23,b.x23,a.x24,b.x24]) ⟨_,by taint_decide⟩)
    (crArgsG_ok L true (a.mid (icb := 0) hP)) (crArgsG_ok L true (b.mid (icb := 0) hP)) ?_
  intro _ _ x y
  refine rel_seq (first_rel v x.call y.call hv (x.env.sp.trans y.env.sp.symm))
    (first_ok L v x (hc a x.frame) hv) (first_ok L v y (hc b y.frame) hv) ?_
  intro _ _ ⟨g,_⟩ ⟨h,_⟩
  exact rel_taint [.x20,.x21,.x22,.x23,.x24,.x26] (g.env.sp.trans h.env.sp.symm)
    (by agree_tac [g.env.x20,h.env.x20,g.env.x21,h.env.x21,g.x22,h.x22,g.x23,h.x23,
      g.x24,h.x24,g.outAt.2.2,h.outAt.2.2]) ⟨_,by taint_decide⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Tail
