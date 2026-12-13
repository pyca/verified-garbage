module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Calls
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Finish
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.General
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Medium
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.PreparedVectors
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Remainder
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.ShortCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.StandaloneFrame
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.TagReturn
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GeneralFrame
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.CT
public import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.DirectBatches
public import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.ForwardCall
import VerifiedGarbage.Proof.AesGcm.AArch64.Contract
import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GenericAlignedCT
import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.LeafCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Fn
import VerifiedGarbage.Proof.AesGcm.AArch64.Rel
import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.SealPw
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Tables
import VerifiedGarbage.Proof.AesGcm.ScratchPowers8
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.DirectBody
import VerifiedGarbage.Proof.Gcm.Compose
import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Gcm.Stream
import VerifiedGarbage.Proof.Gcm.StreamTo
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Prepared
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Finish
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.CT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.SealPw
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.Lit

/-! The prepared eight-block body authenticates the ciphertext produced by
its own stores in either layout, and reloads the original input for the tail. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Proof.Gcm.AArch64.Stitch (BatchArgs BatchMidWith Gh8Ok kRegsT borrowed SealToPre SealToPost sealPreparedWith_ok sealCall_ok forwardCall_ok)
open VG.Proof.AesGcm.AArch64.Stitch (tblR sFrame pre)
open VG.Spec.Gcm (ctxH blockAt)

abbrev outputView (s : State) (O : Addr) := s.write .x .x23 O

theorem batchSlots {wn : Nat} {Ctx St W O : Addr} {n : Nat} (L : Lay wn Ctx St W)
    (ds : (⟨O,n⟩ : Region).Disjoint (workR wn W)) {d : Nat} (hd : 216 ≤ d) (hi : d+8 ≤ 328) :
    ∀ r ∈ sFrame St W O n, (slotR W d).Disjoint r := by
  have lim := L.hWn
  intro r hr; simp only [sFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact (L.st_w (d := d) (by decide) (.inr ⟨by omega,by omega⟩)).symm
  · exact (L.st_w (d := d) (by decide) (.inr ⟨by omega,by omega⟩)).symm
  · exact (ds.symm.sub_left (Offset.sub_base W (by omega))).sub_right (Region.sub_prefix (Nat.mul_div_le n 128))
  · exact Offset.disjoint W (.inl (by change d+8 ≤ 512; omega)) (by omega) (by decide)

private theorem batchCall_ok (forward : Bool) {s : State} (hp : SealToPre s) (gh : Gh8Ok) :
    WP isa (batchCall forward) s (fun t => SealToPost s t ((kRegsT true ++ borrowed) ++ linkRegs)) := by
  cases forward
  · refine (sealCall_ok hp gh).mono fun t h => ?_
    exact { h with gpr := fun r hr => h.gpr r (by
      simp only [List.mem_append, not_or] at hr ⊢
      exact ⟨hr.1.1, hr.2⟩) }
  · exact forwardCall_ok hp gh

theorem batches_ok {wn R n : Nat} {Ctx St W SP D O P : Addr} {s : State}
    (forward : Bool) (L : Lay wn Ctx St W) (he : Env wn Ctx St W SP s) (gh : Gh8Ok)
    (rounds : R = 10 ∨ R = 12 ∨ R = 14) (x22 : s.gpr .x22 = BitVec.ofNat 64 R)
    (x23 : s.gpr .x23 = D) (x26 : s.gpr .x26 = BitVec.ofNat 64 n)
    (sd : DataOk wn St W s D n) (od : DataW wn Ctx St W s O n) (mode : BufferLayout D O n)
    (hn : 128 ≤ n) (p : GhWCall s Ctx (word St 16) (word W 512) P)
    (pw : s.mem.readW (word s.sp 16) 64 = P) (rp : InRegions (s.rd++s.wr) (word s.sp 16) 8)
    (src : s.mem.readW (word W dataO) 64 = D) (dst : s.mem.readW (word W dstO) 64 = O) :
    WP isa (batches forward) s fun t => ∃ z, BatchMidWith (kRegsT true ++ borrowed) Ctx St W D O R n (outputView s O) z ∧
      Regs [.x23] z t ∧ t.gpr .x23 = D ∧ t.gpr .x26 = BitVec.ofNat 64 n := by
  let b := s.write .x .x9 (s.gpr .x26 >>> 7)
  have nb : b.gpr .x9 = BitVec.ofNat 64 (n/128) := by
    simp only [b,gpr_write,ite_true,Size.bits,BitVec.setWidth_eq,x26,Proof.Gcm.AArch64.Stitch.ushr7 sd.lt]
  have gb (r : Reg) (hr : r ≠ .x9) : b.gpr r = s.gpr r := by simp [b,gpr_write,hr]
  have eb := he.keep (fun r hr => gb _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl|rfl|rfl <;> decide))
    (s' := b) rfl rfl rfl
  unfold batches Impl.AesGcm.AArch64.Stitch.stitched
  rw [WP.seq_iff]; refine WP.of_runBlock ⟨b,by arun [b],?_⟩
  refine WP.ite (decide (n/128 = 0)) (Proof.Aes.AArch64.Aese.eval_zero nb (by have := sd.lt; omega))
    (fun h => False.elim (by have := of_decide_eq_true h; omega)) (fun _ => ?_)
  rw [List.nil_append]
  refine WP.seq ((Stitch.pwTbl_ok (k := 16) (by decide) eb pw rp p.reads p.repr).mono ?_)
  intro u ⟨tok,fr,gr,sp,rd,wr⟩
  have g (r : Reg) (h5 : r ≠ .x5) (h9 : r ≠ .x9) : u.gpr r = s.gpr r := (gr r h5).trans (gb r h9)
  have eu := he.keep (fun r hr => g _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl|rfl|rfl <;> decide)
    (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl|rfl|rfl <;> decide)) sp rd wr
  have ft : Frame [tblR W] s.mem u.mem := fr
  have oval : u.mem.read (W+320#64) 8 = O := by
    exact (ft.readW (r := slotR W 320) (Region.contains_self _ _)
      (by simpa only [List.mem_singleton,forall_eq] using
        (Offset.disjoint W (d := 320) (n := 8) (e := 512) (k := 192) (.inl (by decide)) (by decide) (by decide))) (by decide)).trans dst
  have ir := eu.perm.wR (d := 320) (n := 8) (by decide)
  let a := (u.write .x .x15 (u.gpr .x23)).write .x .x23 O
  refine WP.seq (WP.of_runBlock ⟨a,by arun [a,eu.x19,dstO,ir,oval,BitVec.add_zero],?_⟩)
  have ga (r : Reg) (h15 : r ≠ .x15) (h23 : r ≠ .x23) : a.gpr r = u.gpr r := by simp [a,gpr_write,h15,h23]
  have ea := eu.keep (fun r hr => ga _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl|rfl|rfl <;> decide)
    (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl|rfl|rfl <;> decide)) (s' := a) rfl rfl rfl
  have aa : BatchArgs wn Ctx St W SP D O R n a :=
    ⟨ea,rounds,(ga _ (by decide) (by decide)).trans ((g _ (by decide) (by decide)).trans x22),
      by simp [a,gpr_write,g .x23 (by decide) (by decide),x23],by simp [a,gpr_write],
      (ga _ (by decide) (by decide)).trans ((g _ (by decide) (by decide)).trans x26),sd.of_eq rd wr,od.of_eq rd wr,mode⟩
  have hH : blockAt a.mem (word Ctx 240) = ctxH s.mem Ctx :=
    blockAt_frame ft fun r hr => (Stitch.tbl_ctx L r hr).sub_left (Lay.ctxSub (by decide))
  have reg (r : Reg) (_ : r ≠ .x0) (h5 : r ≠ .x5) (hk : r ∉ kRegsT true) : a.gpr r = (outputView s O).gpr r := by
    by_cases r23 : r = .x23
    · subst r; simp [a,outputView,gpr_write]
    · have ne (j : Reg) (mem : j ∈ kRegsT true) : r ≠ j := fun eq => hk (eq ▸ mem)
      simp only [outputView,gpr_write,Size.bits,BitVec.setWidth_eq,r23,ite_false]
      exact (ga r (ne _ (by decide)) r23).trans (g r h5 (ne _ (by decide)))
  refine WP.seq ((sealPreparedWith_ok (s := outputView s O) (u := a) aa L
    (batchCall_ok forward (aa.sealPre L hn (hH ▸ tok)) gh) (fun _ h m => h (List.mem_append_left _ m)) ft reg sp rd wr).mono ?_)
  intro z hz
  have Wz : z.gpr .x19 = W := (hz.gpr _ (by decide) (by decide) (by decide)).trans he.x19
  have rz : InRegions (z.rd++z.wr) (W+232#64) 8 := by rw [hz.rd,hz.wr]; exact he.perm.wR (by decide)
  have Dz : z.mem.read (W+232#64) 8 = D := (hz.frame.readW (r := slotR W 232) (Region.contains_self _ _)
    (batchSlots L od.ok.w (by decide) (by decide)) (by decide)).trans src
  refine WP.of_runBlock ⟨_,by arun [Wz,dataO,rz,Dz],?_⟩
  exact ⟨z,hz,⟨by others_tac,rfl,rfl,rfl,rfl⟩,by simp [gpr_write],
    by simp [gpr_write,hz.gpr .x26 (by decide) (by decide) (by decide),outputView,x26]⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

end

/-! The prepared prefix is empty or consists of completed eight-block
groups. Its postcondition records which part of the original source remains. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared

open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Spec.Gcm (Block blockAt blocks ghash ctxH)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (Ctr xorKs)
open VG.Proof.Gcm.AArch64.Stitch (BatchMid Gh8Ok)
open VG.Proof.AesGcm.AArch64.Stitch (pre tblR)

abbrev prefixFrame (St W O : Addr) (p : Nat) : List Region :=
  [⟨word St 16,16⟩,⟨word St 48,16⟩,⟨O,p⟩,tblR W]

structure Prefix (wn R n p : Nat) (Ctx St W SP D O : Addr) (x : List Byte) (iv : Block) (s t : State) : Prop where
  env : Env wn Ctx St W SP t
  x22 : t.gpr .x22 = s.gpr .x22
  x23 : t.gpr .x23 = D
  x26 : t.gpr .x26 = BitVec.ofNat 64 n
  x28 : t.gpr .x28 = s.gpr .x28
  bytes : bytesAt t.mem O p = xorKs (ciphOf s.mem Ctx R) iv 0 (bytesAt s.mem D p)
  ctr : Ctr t.mem (St+48) (St+64) (ciphOf s.mem Ctx R) iv p
  auth : blockAt t.mem (word St 16) = ghash (ctxH s.mem Ctx) (blocks (x ++ bytesAt t.mem O p))
  frame : Frame (prefixFrame St W O p) s.mem t.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem prefix_ok {wn R n : Nat} {Ctx St W SP D O P : Addr} {s : State} {iv : Block} {x : List Byte}
    (fused forward : Bool) (L : Lay wn Ctx St W) (e : Env wn Ctx St W SP s) (gh : Gh8Ok)
    (r : R = 10 ∨ R = 12 ∨ R = 14) (x22 : s.gpr .x22 = BitVec.ofNat 64 R)
    (x23 : s.gpr .x23 = D) (x26 : s.gpr .x26 = BitVec.ofNat 64 n)
    (sd : DataOk wn St W s D n) (od : DataW wn Ctx St W s O n) (mode : BufferLayout D O n)
    (hn : fused = true → 128 ≤ n) (p : GhWCall s Ctx (word St 16) (word W 512) P)
    (pw : s.mem.readW (word s.sp 16) 64 = P) (rp : InRegions (s.rd++s.wr) (word s.sp 16) 8)
    (src : s.mem.readW (word W dataO) 64 = D) (dst : s.mem.readW (word W dstO) 64 = O)
    (cb : blockAt s.mem (word St 48) = iv) (y : blockAt s.mem (word St 16) = ghash (ctxH s.mem Ctx) (blocks x))
    (xm : x.length % 16 = 0) :
    WP isa (if fused then batches forward else .block []) s (Prefix wn R n (done fused n) Ctx St W SP D O x iv s) := by
  cases fused
  · refine WP.block_nil ⟨e,rfl,x23,x26,rfl,rfl,Proof.Gcm.ctr_zero _ _ _ _ cb,?_,Frame.refl _ _,rfl,rfl⟩
    simpa [done,bytesAt] using y
  · refine (batches_ok forward L e gh r x22 x23 x26 sd od mode (hn rfl) p pw rp src dst).mono ?_
    intro t ⟨z,h,reg,td,tn⟩
    have hd := h.data
    have hc := h.ctr
    change Spec.Gcm.blocksAt z.mem O _ = Spec.Gcm.ctr32 (ciphOf s.mem Ctx R) (blockAt s.mem (word St 48)) _ at hd
    change blockAt z.mem (word St 48) = Nat.repeat _ _ (blockAt s.mem (word St 48)) at hc
    obtain ⟨bytes,ctr⟩ := Proof.Gcm.ctr_wholeTo (ks := St+64) (ciph := ciphOf s.mem Ctx R) (icb := iv)
      (Proof.Gcm.ctr_zero _ _ _ _ cb) (by decide) hd hc
    have eq : 16*(8*(n/128)) = pre n := by unfold pre; omega
    rw [eq] at bytes ctr
    rw [Nat.zero_add] at ctr
    have gr (i : Reg) (hi : i ∈ [Reg.x19,.x20,.x21,.x22,.x28]) : t.gpr i = s.gpr i := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact (reg.others _ (by decide)).trans (h.gpr _ (by decide) (by decide) (by decide))
    have rd := reg.rd.trans h.rd
    have wr := reg.wr.trans h.wr
    have en := e.keep (fun i hi => gr i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl <;> decide))
      (reg.sp.trans h.sp) rd wr
    refine ⟨en,gr _ (by decide),td,tn,gr _ (by decide),reg.mem ▸ bytes,reg.mem ▸ ctr,?_,reg.mem ▸ h.frame,rd,wr⟩
    have hz := h.y
    change blockAt z.mem (word St 16) = Spec.Gcm.ghashFrom (ctxH s.mem Ctx) (blockAt s.mem (word St 16)) _ at hz
    rw [reg.mem,hz,y,Proof.Gcm.blocksAt_eq,eq,Spec.Gcm.ghash,Spec.Gcm.ghash,Proof.Gcm.blocks_append xm,Proof.Gcm.ghashFrom_append]
    rfl

theorem prefixApart {St W O : Addr} {p wn : Nat} {r : Region} (hs : r.Disjoint ⟨St,80⟩)
    (hw : r.Disjoint (workR wn W)) (ho : r.Disjoint ⟨O,p⟩) (lim : 768 ≤ wn) :
    ∀ w ∈ prefixFrame St W O p, r.Disjoint w := by
  intro w hm
  simp only [prefixFrame,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact hs.sub_right (Lay.stSub (by decide))
  · exact hs.sub_right (Lay.stSub (by decide))
  · exact ho
  · exact hw.sub_right (Lay.wSub (by omega))

theorem prefix_join {next : Block → Block} {wn R n p : Nat} {Ctx St W SP D O : Addr} {x : List Byte} {iv : Block}
    {s u t : State} {k : Reg → Addr} (L : Lay wn Ctx St W)
    (r : R = 10 ∨ R = 12 ∨ R = 14) (sd : DataOk wn St W s D n) (od : DataW wn Ctx St W s O n)
    (mode : BufferLayout D O n) (hp : p ≤ n) (h : Prefix wn R n p Ctx St W SP D O x iv s u)
    (tail : DirectGather.Generic.EncryptedWith next wn Ctx St W SP k R iv p (word D p) (word O p) (n-p) u.mem t) :
    bytesAt t.mem O n = xorKs (ciphOf s.mem Ctx R) iv 0 (bytesAt s.mem D n) ∧
      blockAt t.mem (word St 16) = ghash (ctxH s.mem Ctx) (blocks (x ++ bytesAt t.mem O p)) := by
  have lim := L.hWn
  have cp := od.take hp
  have split := split_disj (D := O) hp sd.lt
  have apart (v : Region) (hs : v.Disjoint ⟨St,80⟩) (hw : v.Disjoint (workR wn W))
      (ho : v.Disjoint ⟨word O p,n-p⟩) : ∀ w ∈ crFrame wn St W (word O p) (n-p), v.Disjoint w := by
    intro w hm; simp only [crFrame,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · exact ho
    · exact hs.sub_right (Lay.stSub (by decide))
    · exact hw.sub_right (Lay.wSub (by omega))
  have kept := bytesAt_frame tail.frame (apart _ cp.ok.st cp.ok.w split) (by have := sd.lt; omega)
  have data := sd.drop hp
  have dis : (⟨word D p,n-p⟩ : Region).Disjoint ⟨O,p⟩ := by
    rcases mode with same|dis
    · rw [← same]; exact split.symm
    · exact (dis.sub_left (Offset.sub_base D (by omega))).sub_right (Region.sub_prefix hp)
  have source := bytesAt_frame h.frame (prefixApart data.st data.w dis lim.1) (by have := sd.lt; omega)
  have cipher := ciph_frame h.frame (prefixApart L.cs L.cw' cp.ctx lim.1) r
  have rem := tail.out
  rw [source,cipher] at rem
  have ct := done_append (j := p) (l := n-p) (kept.trans h.bytes) (by simpa only [Nat.zero_add] using rem)
  refine ⟨by simpa only [Nat.add_sub_cancel' hp] using ct,?_⟩
  rw [kept,← h.auth]
  exact blockAt_frame tail.frame fun w hm => by
    simp only [crFrame,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · exact ((od.drop hp).ok.st.sub_right (Lay.stSub (by decide))).symm
    · exact Offset.disjoint St (.inl (by decide)) (by decide) (by decide)
    · exact L.st_wn (by decide) (.inr ⟨by decide,by omega⟩)

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

/-! ## The prepared CTR and GHASH loops may write only these three ranges.
In particular they preserve the caller's tag/length slots, J₀, the cached
hash key, the powers argument and the saved registers. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared
open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Spec.Gcm (blockAt ctxH)
open VG.Spec.Aes (bytesAt)

abbrev writes (wn : Nat) (St W O : Addr) (n : Nat) : List Region :=
  [⟨word St 16,64⟩,⟨word W 512,wn-512⟩,⟨O,n⟩]

section
variable {wn n p : Nat} {Ctx St W O : Addr} (L : Lay wn Ctx St W) {s : State}
variable {m m' : Mem}

theorem prefix_writes (hp : p ≤ n) (lim : 768 ≤ wn) (f : Frame (prefixFrame St W O p) m m') :
    Frame (writes wn St W O n) m m' := f.sub fun r hr => by
  simp only [prefixFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨_,List.mem_cons_self ..,Region.sub_prefix (by decide)⟩
  · exact ⟨_,List.mem_cons_self ..,Offset.sub St (by decide) (by decide)⟩
  · exact ⟨_,by simp [writes],Region.sub_prefix hp⟩
  · exact ⟨⟨word W 512,wn-512⟩,by simp [writes],Region.sub_prefix (by omega)⟩

theorem remainder_writes (hp : p ≤ n) (f : Frame (crFrame wn St W (word O p) (n-p)) m m') :
    Frame (writes wn St W O n) m m' := f.sub fun r hr => by
  simp only [crFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact ⟨⟨O,n⟩,by simp [writes],Offset.sub_base O (by omega)⟩
  · exact ⟨_,List.mem_cons_self ..,Offset.sub St (by decide) (by decide)⟩
  · exact ⟨_,by simp [writes],fun _ hr => hr⟩

theorem auth_writes (lim : 768 ≤ wn) (f : Frame (absFrame St W 16) m m') :
    Frame (writes wn St W O n) m m' := f.sub fun r hr => by
  simp only [absFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact ⟨_,List.mem_cons_self ..,Region.sub_prefix (by decide)⟩
  · exact ⟨_,List.mem_cons_self ..,Offset.sub St (by decide) (by decide)⟩
  · exact ⟨⟨word W 512,wn-512⟩,by simp [writes],Region.sub_prefix (by omega)⟩

theorem writes_apart {r : Region} (a : r.Disjoint ⟨word St 16,64⟩) (b : r.Disjoint ⟨word W 512,wn-512⟩)
    (c : r.Disjoint ⟨O,n⟩) : ∀ w ∈ writes wn St W O n, r.Disjoint w := by
  intro w hw; simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hw
  exact hw.elim (fun h => h ▸ a) (fun h => h.elim (fun e => e ▸ b) (fun e => e ▸ c))

include L in
theorem writes_ctx (d : DataW wn Ctx St W s O n) : ∀ w ∈ writes wn St W O n, (⟨Ctx,256⟩ : Region).Disjoint w :=
  writes_apart (L.cs.sub_right (Lay.stSub (by decide))) (L.cw'.sub_right (Lay.wSub (by have := L.hWn; omega))) d.ctx

include L in
theorem writes_slot {a k : Nat} (ha : 96 ≤ a) (hi : a+k ≤ 512) (d : DataOk wn St W s O n) :
    ∀ w ∈ writes wn St W O n, (⟨word W a,k⟩ : Region).Disjoint w := by
  have lim := L.hWn
  exact writes_apart (L.st_w (by decide) (.inr ⟨ha,hi⟩)).symm
    (Offset.disjoint W (.inl hi) (by omega) (by omega)) (d.w.symm.sub_left (Lay.wSub (by omega)))

include L in
theorem writes_j0 (d : DataOk wn St W s O n) :
    ∀ w ∈ writes wn St W O n, (⟨St,16⟩ : Region).Disjoint w := by
  have lim := L.hWn
  exact writes_apart (st0_disj L (by decide) (by decide)) (st0_w L ⟨by decide,by omega⟩)
    (d.st.symm.sub_left (Region.sub_prefix (by decide)))

theorem writes_external {r : Region} (sw : St = word W 16) (rw : r.Disjoint (workR wn W))
    (ro : r.Disjoint ⟨O,n⟩) (lim : 768 ≤ wn) : ∀ w ∈ writes wn St W O n, r.Disjoint w := by
  subst St
  exact writes_apart (rw.sub_right (by unfold word; rw [add_ofNat_assoc]; exact Lay.wSub (by omega)))
    (rw.sub_right (Lay.wSub (by omega))) ro

end
end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

/-! ## Complete payload encryption of the prepared hardware entries, retaining
the GHASH state over the prefix and exactly which original bytes were read. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared
open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Spec.Gcm (Block blockAt blocks ghash ctxH j0 inc32)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (xorKs)
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)

/-- The AES-GCM record after AAD processing. -/
structure Ready (wn R n : Nat) (Ctx W D O P : Addr) (aad nonce : List Byte) (s : State) : Prop where
  env : Env wn Ctx (word W 16) W s.sp s
  x22 : s.gpr .x22 = BitVec.ofNat 64 R
  x23 : s.gpr .x23 = D
  x26 : s.gpr .x26 = BitVec.ofNat 64 n
  rates : R = 10 ∨ R = 12 ∨ R = 14
  src : DataOk wn (word W 16) W s D n
  dst : DataW wn Ctx (word W 16) W s O n
  mode : BufferLayout D O n
  powers : GhWCall s Ctx (word (word W 16) 16) (word W 512) P
  pw : s.mem.readW (word s.sp 16) 64 = P
  pRead : InRegions (s.rd++s.wr) (word s.sp 16) 8
  sourceSlot : s.mem.readW (word W dataO) 64 = D
  dstSlot : s.mem.readW (word W dstO) 64 = O
  lenSlot : s.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n
  aadSlot : s.mem.readW (word W alenO) 64 = BitVec.ofNat 64 aad.length
  j : blockAt s.mem (word W 16) = j0 (ctxH s.mem Ctx) nonce
  cb : blockAt s.mem (word (word W 16) 48) = inc32 (j0 (ctxH s.mem Ctx) nonce)
  y : blockAt s.mem (word (word W 16) 16) = ghash (ctxH s.mem Ctx) (blocks (paddedAad aad))
  key : Fast.KeyAt (ctxH s.mem Ctx) s.mem W

abbrev encPart (c : Callees) (fused forward : Bool) : Prog isa :=
  .seq (if fused then batches forward else .block []) (.seq (.block (remainder fused)) (Impl.AesGcm.AArch64.Contiguous.Tail.finalAligned c))

structure Text (wn R n p : Nat) (Ctx W D O : Addr) (aad nonce : List Byte) (s t : State) : Prop where
  env : Env wn Ctx (word W 16) W s.sp t
  x22 : t.gpr .x22 = s.gpr .x22
  x27 : t.gpr .x27 = word O p
  x28 : t.gpr .x28 = s.gpr .x28
  out : bytesAt t.mem O n = xorKs (ciphOf s.mem Ctx R) (inc32 (j0 (ctxH s.mem Ctx) nonce)) 0 (bytesAt s.mem D n)
  y : blockAt t.mem (word (word W 16) 16) = ghash (ctxH s.mem Ctx) (blocks (paddedAad aad ++ bytesAt t.mem O p))
  frame : Frame (writes wn (word W 16) W O n) s.mem t.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr

abbrev recordPrefix {wn R n : Nat} {Ctx W D O P : Addr} {s : State} {aad nonce : List Byte}
    (_ : Ready wn R n Ctx W D O P aad nonce s) (fused : Bool) (u : State) : Prop :=
  Prefix wn R n (done fused n) Ctx (word W 16) W s.sp D O (paddedAad aad) (inc32 (j0 (ctxH s.mem Ctx) nonce)) s u

theorem recordPrefix_ok {wn R n : Nat} {Ctx W D O P : Addr} {s : State} {aad nonce : List Byte}
    (v : GcmImpl) (fused : Bool) (gh : Gh8Ok) (L : Lay wn Ctx (word W 16) W)
    (q : Ready wn R n Ctx W D O P aad nonce s) (hn : fused = true → 128 ≤ n) :
    WP isa (if fused then batches (!v.stitch) else .block []) s (recordPrefix q fused) :=
  prefix_ok fused (!v.stitch) L q.env gh q.rates q.x22 q.x23 q.x26 q.src q.dst q.mode hn q.powers q.pw q.pRead q.sourceSlot
    q.dstSlot q.cb q.y (by simpa only [paddedAad,List.length_append,Proof.Gcm.length_zeros] using Proof.Gcm.length_pad_mod aad.length)

theorem remainingText_ok {wn R n : Nat} {Ctx W D O P : Addr} {s u : State} {aad nonce : List Byte}
    (v : GcmImpl) (fused : Bool) (L : Lay wn Ctx (word W 16) W)
    (q : Ready wn R n Ctx W D O P aad nonce s) (h : Prefix wn R n (done fused n) Ctx (word W 16) W s.sp D O (paddedAad aad)
      (inc32 (j0 (ctxH s.mem Ctx) nonce)) s u) (hv : v.ctr.scratch ≤ wn-512) :
    WP isa (.seq (.block (remainder fused)) (Impl.AesGcm.AArch64.Contiguous.Tail.finalAligned v.callees)) u (Text wn R n (done fused n) Ctx W D O aad nonce s) := by
  have hp := done_le fused n
  have lim := L.hWn
  have fu := prefix_writes hp lim.1 h.frame
  have cp := ciph_frame fu (writes_ctx L q.dst) q.rates
  have val : u.mem.readW (word W dstO) 64 = O := (fu.readW (r := slotR W dstO) (Region.contains_self _ _)
    (writes_slot L (by decide) (by decide) q.dst.ok) (by decide)).trans q.dstSlot
  have r22 := h.x22.trans q.x22
  have rr : rounds (u.gpr .x22) := by
    rw [r22]; rcases q.rates with e|e|e <;> rw [e] <;> decide
  have nr : (u.gpr .x22).toNat = R := by
    rw [r22,toNat_ofNat_of_lt (by rcases q.rates with e|e|e <;> rw [e] <;> decide)]
  have ctr : Proof.Gcm.Ctr u.mem (word (word W 16) 48) (word (word W 16) 64) (ciphOf u.mem Ctx R)
      (inc32 (j0 (ctxH s.mem Ctx) nonce)) (done fused n) := by rw [cp]; exact h.ctr
  refine (encrypt_remainder v fused L h.env h.x23 h.x26 rr nr (q.src.of_eq h.rd h.wr) (q.dst.of_eq h.rd h.wr)
    q.mode val ctr hv).mono ?_
  intro t ⟨r,targs,body,rd,wr⟩
  have z := prefix_join L q.rates q.src q.dst q.mode hp h body
  exact ⟨body.env,(body.kept _ (by decide)).trans ((targs.others _ (by decide)).trans h.x22),
    (body.kept _ (by decide)).trans targs.start,
    (body.kept _ (by decide)).trans ((targs.others _ (by decide)).trans h.x28),z.1,z.2,
    fu.trans (remainder_writes hp body.frame),rd.trans h.rd,wr.trans h.wr⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

/-! ## The cached powers continue GHASH over exactly the ciphertext written
by the prepared payload body, including its unstitched whole blocks. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared
open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Spec.Gcm (Block blockAt blocks ghash ctxH j0 inc32)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (xorKs)

structure External (wn n : Nat) (W O P : Addr) (s : State) : Prop where
  powersWork : (⟨P,128⟩ : Region).Disjoint (workR wn W)
  powersOut : (⟨P,128⟩ : Region).Disjoint ⟨O,n⟩
  slotWork : (slotR s.sp 16).Disjoint (workR wn W)
  slotOut : (slotR s.sp 16).Disjoint ⟨O,n⟩

structure Auth (wn R n j : Nat) (Ctx W D O : Addr) (aad nonce : List Byte) (s t : State) : Prop where
  env : Env wn Ctx (word W 16) W s.sp t
  x22 : t.gpr .x22 = s.gpr .x22
  x23 : t.gpr .x23 = word O j
  x24 : t.gpr .x24 = BitVec.ofNat 64 (n-j)
  x26 : t.gpr .x26 = BitVec.ofNat 64 n
  x28 : t.gpr .x28 = s.gpr .x28
  bound : j ≤ n
  last : n-j < 16
  out : bytesAt t.mem O n = xorKs (ciphOf s.mem Ctx R) (inc32 (j0 (ctxH s.mem Ctx) nonce)) 0 (bytesAt s.mem D n)
  hash : Fast.padStep (ctxH s.mem Ctx) (blockAt t.mem (word (word W 16) 16)) (bytesAt t.mem (word O j) (n-j)) =
    ghash (ctxH s.mem Ctx) (blocks (Proof.Gcm.padded aad (bytesAt t.mem O n)))
  frame : Frame (writes wn (word W 16) W O n) s.mem t.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem Text.authInput {wn R n : Nat} {Ctx W D O P : Addr} {s t : State} {aad nonce : List Byte}
    (fused : Bool) (L : Lay wn Ctx (word W 16) W)
    (q : Ready wn R n Ctx W D O P aad nonce s) (ext : External wn n W O P s)
    (txt : Text wn R n (done fused n) Ctx W D O aad nonce s t) :
    t.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n ∧ blockAt t.mem (word Ctx 240) = ctxH s.mem Ctx ∧
    (paddedAad aad ++ bytesAt t.mem O (done fused n)).length%16=0 ∧
    GhWCall t Ctx (word (word W 16) 16) (word W 512) P ∧ t.mem.readW (word t.sp 16) 64 = P ∧
    InRegions (t.rd++t.wr) (word t.sp 16) 8 := by
  have hp := done_le fused n
  have lim := L.hWn
  have sep := writes_external (St := word W 16) rfl ext.slotWork ext.slotOut lim.1
  have ps : t.mem.readW (word t.sp 16) 64 = P := by
    rw [txt.env.sp]; exact (txt.frame.readW (r := slotR s.sp 16) (Region.contains_self _ _) sep (by decide)).trans q.pw
  have hH : blockAt t.mem (word Ctx 240) = ctxH s.mem Ctx := blockAt_frame txt.frame
    (fun w hw => (writes_ctx L q.dst w hw).sub_left (Lay.ctxSub (by decide)))
  have call : GhWCall t Ctx (word (word W 16) 16) (word W 512) P := by
    refine ⟨by rw [txt.rd,txt.wr]; exact q.powers.reads,q.powers.yp,q.powers.sp,?_⟩
    rw [hH]; exact Proof.AesGcm.powers8Repr_congr (fun i hi => txt.frame.bytes (R := ⟨P,128⟩)
      (writes_external rfl ext.powersWork ext.powersOut lim.1) (show 128 ≤ 2^64 by decide) hi) q.powers.repr
  have len := (txt.frame.readW (r := slotR W lenO) (Region.contains_self _ _) (writes_slot L (by decide) (by decide) q.dst.ok)
    (by decide)).trans q.lenSlot
  have xm := done_mod fused n
  have align : (paddedAad aad ++ bytesAt t.mem O (done fused n)).length % 16 = 0 := by
    simp only [paddedAad,List.length_append,Proof.Gcm.length_zeros,length_bytesAt]
    have := Proof.Gcm.length_pad_mod aad.length; omega
  exact ⟨len,hH,align,call,ps,by rw [txt.env.sp,txt.rd,txt.wr]; exact q.pRead⟩

theorem authenticate_ok {wn R n : Nat} {Ctx W D O P : Addr} {s t : State} {aad nonce : List Byte}
    (v : GcmImpl) (g : GhashWithImpl) (fused : Bool) (L : Lay wn Ctx (word W 16) W)
    (q : Ready wn R n Ctx W D O P aad nonce s) (ext : External wn n W O P s)
    (txt : Text wn R n (done fused n) Ctx W D O aad nonce s t) :
    let p := done fused n
    WP isa (.seq (.block (authRemainder fused)) (authBlocks v.callees g.fn)) t
      (Auth wn R n (p+16*((n-p)/16)) Ctx W D O aad nonce s) := by
  have hp := done_le fused n
  have lim := L.hWn
  have xm := done_mod fused n
  obtain ⟨len,hH,align,call,ps,pr⟩ := txt.authInput fused L q ext
  let j := 16*((n-done fused n)/16)
  refine (authCall v g fused L txt.env (q.dst.ok.of_eq txt.rd txt.wr) txt.x27 len hH align call ps pr).mono ?_
  intro u ⟨a,ra,a26,ha,hlt,rd,wr⟩
  have od := q.dst.ok.of_eq (rd.trans txt.rd) (wr.trans txt.wr)
  have hj : j ≤ n-done fused n := ha.le
  have out : bytesAt u.mem O n = bytesAt t.mem O n :=
    bytesAt_frame ha.frame (data_absFrame L (.inr rfl) od) (Nat.le_of_lt od.lt)
  have math := suffixHash L od hp xm (show j%16 = 0 by unfold j; omega) hlt txt.y ha
  have off : word (word O (done fused n)) j = word O (done fused n+j) := by
    unfold word; rw [Offset.add_add]
  have lenEq : n-done fused n-j = n-(done fused n+j) := by omega
  refine ⟨ha.env,(ha.kept _ (by decide)).trans ((ra.others _ (by decide)).trans txt.x22),ha.x23.trans off,
    ha.x24.trans (congrArg _ lenEq),(ha.kept _ (by decide)).trans a26,
    (ha.kept _ (by decide)).trans ((ra.others _ (by decide)).trans txt.x28),by omega,by omega,
    out.trans txt.out,?_,txt.frame.trans (auth_writes lim.1 ha.frame),rd.trans txt.rd,wr.trans txt.wr⟩
  rw [out]; exact math

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

/-! ## A prepared record after the AAD is absorbed: authenticate, encrypt the
tag, restore registers and return both outputs against the original source. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared
open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Spec.Gcm (Block blockAt ctxH)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm.AArch64.Pmull (MulKey)
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)

abbrev finalPart : Prog isa :=
  .seq finishProgram (.seq (Impl.Gcm.AArch64.Stitch.byRounds Impl.AesGcm.AArch64.Contiguous.Tag.finish) (.block restore))

abbrev recordWrites (wn : Nat) (W O Tg : Addr) (n : Nat) : List Region := [workR wn W,⟨O,n⟩,⟨Tg,16⟩]

theorem ws_work {wn : Nat} {W : Addr} (lim : 768 ≤ wn) : ∀ r ∈ Fast.wsR wn W, Region.Sub r (workR wn W) := by
  intro r hr; simp only [Fast.wsR,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact Region.sub_prefix (by omega)
  · exact Lay.wSub (by change 288+32≤wn; omega)
  · exact Lay.wSub (by omega)

private theorem finishThen_ok {wn R n : Nat} {transform : Prog isa} {Ctx W D O P Tg : Addr} {s t o : State} {aad nonce : List Byte}
    (mk : MulKey) (L : Lay wn Ctx (word W 16) W)
    (q : Ready wn R n Ctx W D O P aad nonce s) (frame : Frame (writes wn (word W 16) W O n) s.mem t.mem)
    (out : bytesAt t.mem O n = Proof.Gcm.xorKs (ciphOf s.mem Ctx R) (Spec.Gcm.inc32 (Spec.Gcm.j0 (ctxH s.mem Ctx) nonce))
      0 (bytesAt s.mem D n))
    (k22 : t.gpr .x22 = s.gpr .x22) (k28 : t.gpr .x28 = s.gpr .x28) (wrt : t.wr = s.wr)
    (step : Fast.KeyAt (ctxH s.mem Ctx) t.mem W → WP isa transform t fun u =>
      let y := Spec.Gcm.ghash (ctxH s.mem Ctx) (Spec.Gcm.blocks (Proof.Gcm.padded aad (bytesAt t.mem O n)))
      u.v Impl.Gcm.AArch64.Pmull.Y = Proof.Gcm.Clmul.ext8 y y ∧ Fast.HKey (ctxH s.mem Ctx) u ∧
      Env wn Ctx (word W 16) W s.sp u ∧ u.gpr .x22 = t.gpr .x22 ∧ u.gpr .x26 = BitVec.ofNat 64 n ∧
      u.gpr .x28 = t.gpr .x28 ∧ Frame [⟨word W 96,16⟩] t.mem u.mem)
    (ha : aad.length < 2^64) (sv : SavedAt s.mem W o) (sp : s.sp = o.sp)
    (tag : Covers [⟨Tg,16⟩] s.wr) (x28 : s.gpr .x28 = Tg)
    (tw : (⟨Tg,16⟩ : Region).Disjoint (workR wn W)) (ot : (⟨O,n⟩ : Region).Disjoint ⟨Tg,16⟩) :
    WP isa (.seq transform (.seq (Impl.Gcm.AArch64.Stitch.byRounds Impl.AesGcm.AArch64.Contiguous.Tag.finish) (.block restore))) t fun z => GprAbi o z ∧ Frame (recordWrites wn W O Tg n) s.mem z.mem ∧
      Spec.Gcm.encryptWith (ciphOf s.mem Ctx R) (ctxH s.mem Ctx) 16 nonce (bytesAt s.mem D n) aad =
        (bytesAt z.mem O n,bytesAt z.mem Tg 16) := by
  have lim := L.hWn
  have key := q.key.frame frame (writes_slot L (by decide) (by decide) q.dst.ok)
  have al := (frame.readW (r := slotR W alenO) (Region.contains_self _ _) (writes_slot L (by decide) (by decide) q.dst.ok)
    (by decide)).trans q.aadSlot
  have saved := sv.frame frame (writes_slot L (by decide) (by decide) q.dst.ok)
  have j0 := (blockAt_frame frame (writes_j0 L q.dst.ok)).trans q.j
  have ct := out
  rw [← Proof.Gcm.gctr_eq] at ct
  refine WP.seq ((WP.with_rdwr (step key)).mono ?_)
  intro u ⟨⟨y,uk,ue,u22,u26,u28,fu⟩,_,wr⟩
  have fm : Frame (Fast.wsR wn W) t.mem u.mem := fu.sub fun r hr => by
    have eq := List.mem_singleton.mp hr; subst r; exact Fast.sub_low (by decide)
  have ual := (fu.readW (r := slotR W alenO) (Region.contains_self _ _) (by
    intro r hr; have eq := List.mem_singleton.mp hr; subst r
    exact Offset.disjoint W (.inr (by decide)) (by decide) (by decide)) (by decide)).trans al
  have uj : blockAt u.mem (word W 16) = Spec.Gcm.j0 (ctxH s.mem Ctx) nonce :=
    (blockAt_frame fu (fun r hr => by have eq := List.mem_singleton.mp hr; subst r
                                      exact st0_w L ⟨by decide,by omega⟩)).trans j0
  refine (Tag.return_ok mk (sp ▸ ue) uk y q.rates (u22.trans (k22.trans q.x22)) u26 q.src.lt ual ha
    (saved.frame fm (Fast.saved_wsR lim)) (by rw [wr,wrt]; exact tag)
    (u28.trans (k28.trans x28)) tw).mono ?_
  intro z ⟨hout,abi,fz⟩
  rw [uj] at hout
  have ow : ∀ r ∈ Fast.wsR wn W, (⟨O,n⟩ : Region).Disjoint r := fun r hr => q.dst.ok.w.sub_right (ws_work lim.1 r hr)
  have cz : ciphOf u.mem Ctx R = ciphOf s.mem Ctx R := (ciph_frame fm (fun r hr => L.cw'.sub_right (ws_work lim.1 r hr))
    q.rates).trans (ciph_frame frame (writes_ctx L q.dst) q.rates)
  have oz : bytesAt z.mem O n = bytesAt t.mem O n := (bytesAt_frame fz (fun r hr => by
    have eq := List.mem_singleton.mp hr; subst r; exact ot) (Nat.le_of_lt q.src.lt)).trans
    (bytesAt_frame fm ow (Nat.le_of_lt q.src.lt))
  have fw : Frame (recordWrites wn W O Tg n) s.mem z.mem := by
    refine (frame.sub fun r hr => ?_).trans ((fm.sub fun r hr => ⟨_,List.mem_cons_self ..,ws_work lim.1 r hr⟩).trans
      (fz.sub fun r hr => ?_))
    · simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact ⟨_,List.mem_cons_self ..,by unfold word; rw [add_ofNat_assoc]; exact Lay.wSub (by omega)⟩
      · exact ⟨_,List.mem_cons_self ..,Lay.wSub (by omega)⟩
      · exact ⟨_,by simp [recordWrites],fun _ hr => hr⟩
    · have eq := List.mem_singleton.mp hr; subst r; exact ⟨_,by simp,fun _ hr => hr⟩
  refine ⟨abi,fw,?_⟩
  dsimp only [Spec.Gcm.encryptWith]; rw [← ct,Proof.Gcm.fullTag_eq,length_bytesAt,oz,hout,cz,List.take_of_length_le (by rw [Proof.Cmac.toBytes_length])]
  rfl

theorem finalPart_ok {wn R n j : Nat} {Ctx W D O P Tg : Addr} {s t o : State} {aad nonce : List Byte}
    (mk : MulKey) (L : Lay wn Ctx (word W 16) W)
    (q : Ready wn R n Ctx W D O P aad nonce s) (h : Auth wn R n j Ctx W D O aad nonce s t)
    (ha : aad.length < 2^64) (sv : SavedAt s.mem W o) (sp : s.sp = o.sp)
    (tag : Covers [⟨Tg,16⟩] s.wr) (x28 : s.gpr .x28 = Tg)
    (tw : (⟨Tg,16⟩ : Region).Disjoint (workR wn W)) (ot : (⟨O,n⟩ : Region).Disjoint ⟨Tg,16⟩) :
    WP isa finalPart t fun z => GprAbi o z ∧ Frame (recordWrites wn W O Tg n) s.mem z.mem ∧
      Spec.Gcm.encryptWith (ciphOf s.mem Ctx R) (ctxH s.mem Ctx) 16 nonce (bytesAt s.mem D n) aad =
        (bytesAt z.mem O n,bytesAt z.mem Tg 16) := by
  apply finishThen_ok mk L q h.frame h.out h.x22 h.x28 h.wr _ ha sv sp tag x28 tw ot
  intro key
  simpa only [h.hash] using finish_ok mk h.env (q.dst.ok.of_eq h.rd h.wr) key h.bound h.last h.x23 h.x24 h.x26

/-- With no ciphertext bytes pending, the batched accumulator already includes
every padded payload block. Only its register representation needs restoring. -/
theorem prefix_finish_ok {wn R n : Nat} {Ctx W D O P Tg : Addr} {s t o : State} {aad nonce : List Byte}
    (mk : MulKey) (L : Lay wn Ctx (word W 16) W) (q : Ready wn R n Ctx W D O P aad nonce s)
    (h : Prefix wn R n n Ctx (word W 16) W s.sp D O (paddedAad aad)
      (Spec.Gcm.inc32 (Spec.Gcm.j0 (ctxH s.mem Ctx) nonce)) s t)
    (hn : 0 < n) (hm : n%16 = 0)
    (ha : aad.length < 2^64) (sv : SavedAt s.mem W o) (sp : s.sp = o.sp)
    (tag : Covers [⟨Tg,16⟩] s.wr) (x28 : s.gpr .x28 = Tg)
    (tw : (⟨Tg,16⟩ : Region).Disjoint (workR wn W)) (ot : (⟨O,n⟩ : Region).Disjoint ⟨Tg,16⟩) :
    WP isa (.seq (.block (Impl.AesGcm.AArch64.Fast.hReload ++ Impl.Gcm.AArch64.Pmull.loadRev Impl.Gcm.AArch64.Pmull.Y .x20 16))
      (.seq (Impl.Gcm.AArch64.Stitch.byRounds Impl.AesGcm.AArch64.Contiguous.Tag.finish) (.block restore))) t fun z =>
      GprAbi o z ∧ Frame (recordWrites wn W O Tg n) s.mem z.mem ∧
      Spec.Gcm.encryptWith (ciphOf s.mem Ctx R) (ctxH s.mem Ctx) 16 nonce (bytesAt s.mem D n) aad =
        (bytesAt z.mem O n,bytesAt z.mem Tg 16) := by
  apply finishThen_ok mk L q (prefix_writes (Nat.le_refl n) L.hWn.1 h.frame) h.bytes h.x22 h.x28 h.wr _ ha sv sp tag x28 tw ot
  intro key
  refine (Fast.reloadAuth_ok h.env key).mono ?_
  intro u ⟨env, hk, hy, regs⟩
  have ne : bytesAt t.mem O n ≠ [] := by
    intro e; have len := congrArg List.length e
    simp only [length_bytesAt, List.length_nil] at len
    omega
  have pad : Spec.Gcm.padLen (paddedAad aad ++ bytesAt t.mem O n).length = 0 := by
    simp only [paddedAad, List.length_append, Proof.Gcm.length_zeros, length_bytesAt, Spec.Gcm.padLen]
    omega
  have padded : Proof.Gcm.padded aad (bytesAt t.mem O n) = paddedAad aad ++ bytesAt t.mem O n := by
    rw [Proof.Gcm.padded, Proof.Gcm.ghashInput_of_ne ne]
    change (_ ++ Spec.Gcm.zeros (Spec.Gcm.padLen (paddedAad aad ++ bytesAt t.mem O n).length)) = _
    rw [pad]; simp [Spec.Gcm.zeros]
  rw [padded, ← h.auth]
  exact ⟨hy,hk,env,regs.others _ (by decide),(regs.others _ (by decide)).trans h.x26,
    regs.others _ (by decide),regs.mem ▸ Frame.refl _ _⟩

abbrev tagReturn : Prog isa := .seq (Impl.Gcm.AArch64.Stitch.byRounds Impl.AesGcm.AArch64.Contiguous.Tag.finish) (.block restore)

abbrev afterFront (c : Callees) (gh : Fn) (fused forward : Bool) : Prog isa :=
  .seq (if fused then batches forward else .block []) (.seq (finishPayload c gh fused) tagReturn)

/-- Shifting out the high bits tests divisibility by the stitched group's 128 bytes. -/
theorem groupTest_ok {wn R n : Nat} {Ctx W D O P : Addr} {s u : State} {aad nonce : List Byte}
    {q : Ready wn R n Ctx W D O P aad nonce s} {fused : Bool} (h : recordPrefix q fused u) :
    WP isa (.block [.lsl .x .x9 .x26 57]) u fun t => recordPrefix q fused t ∧
      AArch64.eval (.zero .x .x9) t = some (decide (n%128=0)) := by
  obtain ⟨t, run, k, r⟩ : ∃ t, runBlock isa [.lsl .x .x9 .x26 57] u = some t ∧
      t.gpr .x9 = BitVec.ofNat 64 n <<< 57 ∧ Regs [.x9] u t := by
    refine ⟨_, by arun [], ?_⟩
    exact ⟨by simp [AArch64.RegUpd.gpr_write,h.x26], ⟨by others_tac,rfl,rfl,rfl,rfl⟩⟩
  refine WP.of_runBlock ⟨t,run,⟨h.env.of_regs r, (r.others _ (by decide)).trans h.x22,
    (r.others _ (by decide)).trans h.x23,(r.others _ (by decide)).trans h.x26,(r.others _ (by decide)).trans h.x28,
    r.mem ▸ h.bytes,r.mem ▸ h.ctr,r.mem ▸ h.auth,r.mem ▸ h.frame,r.rd.trans h.rd,r.wr.trans h.wr⟩,?_⟩
  have zero : (BitVec.ofNat 64 n <<< 57 = 0#64) ↔ n%128=0 := by
    rw [← BitVec.toNat_inj]
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  simp only [AArch64.eval, State.read, k, BitVec.setWidth_eq, Option.some.injEq]
  change (_ == 0#64) = _
  by_cases e : n%128=0
  · rw [zero.mpr e]; simp [e]
  · rw [beq_eq_false_iff_ne.mpr (fun eq => e (zero.mp eq))]; simp [e]

theorem afterFront_ok {wn R n : Nat} {Ctx W D O P Tg : Addr} {s o : State} {aad nonce : List Byte}
    (v : GcmImpl) (g : GhashWithImpl) (fused : Bool) (gh : Gh8Ok) (mk : MulKey) (L : Lay wn Ctx (word W 16) W)
    (q : Ready wn R n Ctx W D O P aad nonce s) (ext : External wn n W O P s) (hn : fused = true → 128 ≤ n)
    (ha : aad.length < 2^64) (hv : v.ctr.scratch ≤ wn-512) (sv : SavedAt s.mem W o) (sp : s.sp = o.sp)
    (tag : Covers [⟨Tg,16⟩] s.wr) (x28 : s.gpr .x28 = Tg)
    (tw : (⟨Tg,16⟩ : Region).Disjoint (workR wn W)) (ot : (⟨O,n⟩ : Region).Disjoint ⟨Tg,16⟩) :
    WP isa (afterFront v.callees g.fn fused (!v.stitch)) s fun z => GprAbi o z ∧ Frame (recordWrites wn W O Tg n) s.mem z.mem ∧
      Spec.Gcm.encryptWith (ciphOf s.mem Ctx R) (ctxH s.mem Ctx) 16 nonce (bytesAt s.mem D n) aad =
        (bytesAt z.mem O n,bytesAt z.mem Tg 16) := by
  refine WP.seq ((recordPrefix_ok v fused gh L q hn).mono ?_)
  intro u h
  have normal {t : State} (f : recordPrefix q fused t) :
      WP isa (.seq (remaining v.callees g.fn fused) tagReturn) t fun z => GprAbi o z ∧ Frame (recordWrites wn W O Tg n) s.mem z.mem ∧
        Spec.Gcm.encryptWith (ciphOf s.mem Ctx R) (ctxH s.mem Ctx) 16 nonce (bytesAt s.mem D n) aad =
          (bytesAt z.mem O n,bytesAt z.mem Tg 16) := by
    have tail := (remainingText_ok v fused L q f hv).mono fun _ txt =>
      WP.seq ((authenticate_ok v g fused L q ext txt).mono fun _ auth => finalPart_ok mk L q auth ha sv sp tag x28 tw ot)
    simpa only [remaining, tagReturn, finalPart, finishProgram, WP.seq_iff (M := isa)] using tail
  cases fused
  · exact normal h
  · change WP isa (.seq (.seq (.block [.lsl .x .x9 .x26 57]) (.ite _ _ _)) _) u _
    rw [WP.seq_iff, WP.seq_iff]
    refine (groupTest_ok h).mono ?_
    intro t ⟨f,condition⟩
    refine WP.ite _ condition (fun ok => ?_) (fun _ => (WP.seq_iff (M := isa)).mp (normal f))
    have aligned : n%128 = 0 := of_decide_eq_true ok
    have full : done true n = n := by change 128*(n/128)=n; omega
    rw [recordPrefix] at f
    rw [full] at f
    exact (WP.seq_iff (M := isa)).mp (prefix_finish_ok mk L q f (by have := hn rfl; omega) (by omega) ha sv sp tag x28 tw ot)

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

end

/-! Stitched exact-alias and disjoint records follow the same branch and
access trace whenever their two public input and output addresses agree. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.Contiguous
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Proof.AesGcm.AArch64.Fast (stRegs)

private theorem table_rel {a b : State} {P : Addr} (sp : a.sp = b.sp)
    (reg : ∀ r ∈ stRegs, a.gpr r = b.gpr r)
    (sa : a.mem.readW (word a.sp 16) 64 = P) (sb : b.mem.readW (word b.sp 16) 64 = P)
    (ra : InRegions (a.rd++a.wr) (word a.sp 16) 8) (rb : InRegions (b.rd++b.wr) (word b.sp 16) 8) :
    RelCT isa (Eq2 a b) (.block (Impl.AesGcm.AArch64.Stitch.pwTbl 16)) TT := by
  have cert : ∃ h, (taint.check (Taint.ofRegs (.x5 :: stRegs)) (.seq (.block Fast.pwRest) (.block [])) h).isSome = true :=
    ⟨_,by taint_decide⟩
  have rel := Fast.pwTbl_rel (l := .block []) (k := 16) (by decide) (fun hsp hreg =>
    rel_taint (.x5 :: stRegs) hsp hreg cert) sp reg sa ra sb rb
  intro s t ts tt u v hp ex ey
  simpa only [List.append_nil] using rel s t _ _ u v hp (.seq ex (.block rfl)) (.seq ey (.block rfl))

private theorem batchPtrs {s : State} {W O : Addr} (h19 : s.gpr .x19 = W)
    (read : InRegions (s.rd++s.wr) (word W dstO) 8) (slot : s.mem.readW (word W dstO) 64 = O) :
    WP isa (.block [mov .x15 .x23,.ldr .x .x23 .x19 dstO]) s fun a => a.gpr .x15 = s.gpr .x23 ∧ a.gpr .x23 = O ∧
      Regs [.x15,.x23] s a := by
  change InRegions _ (W+320#64) 8 at read
  change s.mem.read (W+320#64) 8 = O at slot
  exact WP.of_runBlock ⟨(s.write .x .x15 (s.gpr .x23)).write .x .x23 O,by arun [h19,dstO,read,slot,BitVec.add_zero],by simp [gpr_write],by simp [gpr_write],⟨by others_tac,rfl,rfl,rfl,rfl⟩⟩

theorem batches_rel {wn n : Nat} {Ctx St W SP O P : Addr} {a b : State}
    (forward : Bool) (ea : Env wn Ctx St W SP a) (eb : Env wn Ctx St W SP b)
    (reg : ∀ r ∈ stRegs, r ≠ .x9 → a.gpr r = b.gpr r) (an : a.gpr .x26 = BitVec.ofNat 64 n) (hn : n < 2^64)
    (pa : GhWCall a Ctx (word St 16) (word W 512) P) (pb : GhWCall b Ctx (word St 16) (word W 512) P)
    (sa : a.mem.readW (word a.sp 16) 64 = P) (sb : b.mem.readW (word b.sp 16) 64 = P)
    (ra : InRegions (a.rd++a.wr) (word a.sp 16) 8) (rb : InRegions (b.rd++b.wr) (word b.sp 16) 8)
    (da : a.mem.readW (word W dstO) 64 = O) (db : b.mem.readW (word W dstO) 64 = O) :
    RelCT isa (Eq2 a b) (batches forward) TT := by
  refine Fast.stitched_rel (ea.sp.trans eb.sp.symm) reg an hn ?_
  intro u z sp rg gu mu ru wu su gz mz rz wz sz
  have keep {u a : State} (en : Env wn Ctx St W SP a)
      (g : ∀ r, r ≠ .x9 → u.gpr r = a.gpr r) (r : u.rd = a.rd) (w : u.wr = a.wr) (sp : u.sp = a.sp) :
      Env wn Ctx St W SP u := en.keep (fun i hi => g _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl <;> decide)) sp r w
  have eu := keep ea gu ru wu su
  have ez := keep eb gz rz wz sz
  have pu : u.mem.readW (word u.sp 16) 64 = P := by rw [mu,su]; exact sa
  have pz : z.mem.readW (word z.sp 16) 64 = P := by rw [mz,sz]; exact sb
  have ur : InRegions (u.rd++u.wr) (word u.sp 16) 8 := by rw [ru,wu,su]; exact ra
  have zr : InRegions (z.rd++z.wr) (word z.sp 16) 8 := by rw [rz,wz,sz]; exact rb
  refine rel_seq (table_rel sp rg pu pz ur zr)
    (Stitch.pwTbl_ok (k := 16) (by decide) eu pu ur (by rw [ru,wu]; exact pa.reads) (mu ▸ pa.repr))
    (Stitch.pwTbl_ok (k := 16) (by decide) ez pz zr (by rw [rz,wz]; exact pb.reads) (mz ▸ pb.repr)) ?_
  intro x y ⟨_,fx,gx,sx,rx,wx⟩ ⟨_,fy,gy,sy,ry,wy⟩
  have hx := (gx .x19 (by decide)).trans eu.x19
  have hy := (gy .x19 (by decide)).trans ez.x19
  have eq (i : Reg) (hi : i ∈ stRegs) : x.gpr i = y.gpr i :=
    (gx _ (by intro h; subst i; contradiction)).trans ((rg _ hi).trans (gy _ (by intro h; subst i; contradiction)).symm)
  have mem {x u : State} (f : Frame [Stitch.tblR W] u.mem x.mem) :
      x.mem.readW (word W dstO) 64 = u.mem.readW (word W dstO) 64 :=
    f.readW (r := slotR W dstO) (Region.contains_self _ _) (by intro r hr; obtain rfl := List.mem_singleton.mp hr
                                                               exact Offset.disjoint W (.inl (by decide)) (by decide) (by decide)) (by decide)
  refine rel_seq (rel_taint [.x19] (sx.trans (sp.trans sy.symm)) (by agree_tac [hx,hy]) ⟨_,by taint_decide⟩)
    (batchPtrs hx (by rw [rx,wx]; exact eu.perm.wR (by decide)) ((mem fx).trans (mu ▸ da)))
    (batchPtrs hy (by rw [ry,wy]; exact ez.perm.wR (by decide)) ((mem fy).trans (mz ▸ db))) ?_
  intro i j ⟨i15,i23,ri⟩ ⟨j15,j23,rj⟩
  have lr (q : Reg) (inS : q ∈ stRegs) (ne : q ∉ [Reg.x15,.x23]) := (ri.others q ne).trans ((eq q inS).trans (rj.others q ne).symm)
  exact rel_taint [.x9,.x15,.x19,.x20,.x21,.x22,.x23,.x26] (ri.sp.trans (sx.trans (sp.trans (sy.symm.trans rj.sp.symm))))
    (by agree_tac [i15,j15,i23,j23,eq .x23 (by decide),lr .x9 (by decide) (by decide),
      lr .x19 (by decide) (by decide),lr .x20 (by decide) (by decide),lr .x21 (by decide) (by decide),
      lr .x22 (by decide) (by decide),lr .x26 (by decide) (by decide)]) (by cases forward <;> exact ⟨_,by taint_decide⟩)

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

end

/-! The lengths, key size and addresses determine the trace of the prepared
seal. The two runs may have different keys, plaintexts and ciphertexts. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared

open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.Contiguous
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Proof.Gcm.AArch64.Pmull (MulKey)
open VG.Spec.Gcm (Block)

theorem auth_rel {wn n : Nat} {Ctx St W SP O P : Addr} {a b : State}
    (v : GcmImpl) (g : GhashWithImpl) (fused : Bool) (L : Lay wn Ctx St W)
    (ea : Env wn Ctx St W SP a) (eb : Env wn Ctx St W SP b)
    (da : DataOk wn St W a O n) (db : DataOk wn St W b O n)
    (oa : a.gpr .x27 = word O (done fused n)) (ob : b.gpr .x27 = word O (done fused n))
    (na : a.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n) (nb : b.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n)
    (pa : GhWCall a Ctx (word St 16) (word W 512) P) (pb : GhWCall b Ctx (word St 16) (word W 512) P)
    (sa : a.mem.readW (word a.sp 16) 64 = P) (sb : b.mem.readW (word b.sp 16) 64 = P)
    (ra : InRegions (a.rd++a.wr) (word a.sp 16) 8) (rb : InRegions (b.rd++b.wr) (word b.sp 16) 8) :
    RelCT isa (Eq2 a b) (.seq (.block (authRemainder fused)) (authBlocks v.callees g.fn)) TT := by
  refine rel_seq (rel_taint [.x19,.x20,.x21,.x27] (ea.sp.trans eb.sp.symm)
    (by agree_tac [ea.x19,eb.x19,ea.x20,eb.x20,ea.x21,eb.x21,oa,ob]) (by cases fused <;> exact ⟨_,by taint_decide⟩))
    (WP.with_rdwr (authCallArgs (x := []) fused L ea da oa na rfl (by decide)))
    (WP.with_rdwr (authCallArgs (x := []) fused L eb db ob nb rfl (by decide))) ?_
  intro u z ⟨⟨_,_,_,hu,mu⟩,rd,wr⟩ ⟨⟨_,_,_,hz,mz⟩,rd',wr'⟩
  have su := hu.env.sp.trans ea.sp.symm
  have sz := hz.env.sp.trans eb.sp.symm
  have small : (n - done fused n - 0) / 16 < 2^64 := by have := hu.call.n_lt; omega
  refine rel_ite (eval_zero hu.call.x3 small) (eval_zero hz.call.x3 small) (fun _ => ?_) (fun _ => ?_)
  · exact rel_taint [] (hu.env.sp.trans hz.env.sp.symm) (by agree_tac []) ⟨.block [] 256,by decide⟩
  exact pwSel_rel v g (k := 16) (by decide)
    (by rw [su,mu]; exact sa) (by rw [su,rd,wr]; exact ra)
    (by rw [sz,mz]; exact sb) (by rw [sz,rd',wr']; exact rb)
    hu.call ⟨by rw [rd,wr]; exact pa.reads,pa.yp,pa.sp,mu ▸ pa.repr⟩
    hz.call ⟨by rw [rd',wr']; exact pb.reads,pb.yp,pb.sp,mz ▸ pb.repr⟩ (hu.env.sp.trans hz.env.sp.symm)

private theorem prefix_rel {wn R n : Nat} {Ctx W D O P : Addr} {a b : State} {aa ai ba bi : List Byte}
    (v : GcmImpl) (fused : Bool)
    (x : Ready wn R n Ctx W D O P aa ai a) (y : Ready wn R n Ctx W D O P ba bi b)
    (sp : a.sp = b.sp) :
    RelCT isa (Eq2 a b) (if fused then batches (!v.stitch) else .block []) TT := by
  cases fused
  · change RelCT isa (Eq2 a b) (.block []) TT
    exact rel_taint [] sp (by agree_tac []) ⟨.block [] 256,by decide⟩
  · refine batches_rel (!v.stitch) x.env (sp ▸ y.env) ?_ x.x26 x.src.lt x.powers y.powers x.pw y.pw x.pRead y.pRead x.dstSlot y.dstSlot
    intro r hr ne
    simp only [Fast.stRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact x.env.x19.trans y.env.x19.symm
    · exact x.env.x20.trans y.env.x20.symm
    · exact x.env.x21.trans y.env.x21.symm
    · exact x.x22.trans y.x22.symm
    · exact x.x23.trans y.x23.symm
    · exact x.x26.trans y.x26.symm

private theorem text_rel {wn R n : Nat} {Ctx W D O P : Addr} {a b : State} {aa ai ba bi : List Byte}
    (v : GcmImpl) (fused : Bool) (L : Lay wn Ctx (word W 16) W)
    (x : Ready wn R n Ctx W D O P aa ai a) (y : Ready wn R n Ctx W D O P ba bi b)
    {u z : State} (f : recordPrefix x fused u) (h : recordPrefix y fused z) (sp : a.sp = b.sp) (hv : v.ctr.scratch ≤ wn-512) :
    RelCT isa (Eq2 u z) (.seq (.block (remainder fused)) (Impl.AesGcm.AArch64.Contiguous.Tail.finalAligned v.callees)) TT := by
  have slot {s u : State} {m iv : List Byte} (q : Ready wn R n Ctx W D O P m iv s)
      (f : Prefix wn R n (done fused n) Ctx (word W 16) W s.sp D O (paddedAad m) (Spec.Gcm.inc32 (Spec.Gcm.j0 (Spec.Gcm.ctxH s.mem Ctx) iv)) s u) :
      u.mem.readW (word W dstO) 64 = O :=
    ((prefix_writes (done_le fused n) L.hWn.1 f.frame).readW (r := slotR W dstO) (Region.contains_self _ _)
      (writes_slot L (by decide) (by decide) q.dst.ok) (by decide)).trans q.dstSlot
  have setup {s u : State} {m iv : List Byte} (q : Ready wn R n Ctx W D O P m iv s)
      (f : Prefix wn R n (done fused n) Ctx (word W 16) W s.sp D O (paddedAad m) (Spec.Gcm.inc32 (Spec.Gcm.j0 (Spec.Gcm.ctxH s.mem Ctx) iv)) s u) :=
    remainder_ok fused f.x23 f.x26 q.src.lt f.env.x19 (f.env.perm.wR (by decide)) (slot q f)
  refine rel_seq (rel_taint [.x19] (f.env.sp.trans (sp.trans h.env.sp.symm)) (by agree_tac [f.env.x19,h.env.x19])
    (by cases fused <;> exact ⟨_,by taint_decide⟩)) (setup x f) (setup y h) ?_
  intro s t fs ht
  have build {s u t : State} {m iv : List Byte} (q : Ready wn R n Ctx W D O P m iv s)
      (f : Prefix wn R n (done fused n) Ctx (word W 16) W s.sp D O (paddedAad m) (Spec.Gcm.inc32 (Spec.Gcm.j0 (Spec.Gcm.ctxH s.mem Ctx) iv)) s u)
      (r : TailArgs fused n D O u t) : CrInG wn true Ctx (word W 16) W s.sp t.gpr R (done fused n)
         (word D (done fused n)) (word O (done fused n)) (n-done fused n) t := by
    have n22 := f.x22.trans q.x22
    refine r.crIn f.env ?_ ?_ (q.src.of_eq f.rd f.wr) (q.dst.of_eq f.rd f.wr) q.mode
    · rw [n22]; rcases q.rates with e|e|e <;> rw [e] <;> decide
    · rw [n22,toNat_ofNat_of_lt (by rcases q.rates with e|e|e <;> rw [e] <;> decide)]
  exact Tail.finalAligned_rel L v (build x f fs) (sp ▸ build y h ht) (done_mod ..) hv

private theorem normal_rel {wn R n : Nat} {Ctx W D O P : Addr} {a b : State} {aa ai ba bi : List Byte}
    (v : GcmImpl) (g : GhashWithImpl) (fused : Bool)
    (L : Lay wn Ctx (word W 16) W)
    (x : Ready wn R n Ctx W D O P aa ai a) (y : Ready wn R n Ctx W D O P ba bi b)
    (ext : External wn n W O P a) (ext' : External wn n W O P b)
    (sp : a.sp = b.sp) (tag : a.gpr .x28 = b.gpr .x28)
    {u z : State} (f : recordPrefix x fused u) (h : recordPrefix y fused z) (hv : v.ctr.scratch ≤ wn-512) :
    RelCT isa (Eq2 u z) (.seq (remaining v.callees g.fn fused) tagReturn) TT := by
  apply Fast.RelCT.assoc'
  apply Fast.RelCT.assoc'
  refine rel_seq (text_rel v fused L x y f h sp hv) (remainingText_ok v fused L x f hv) (remainingText_ok v fused L y h hv) ?_
  intro u w f h
  obtain ⟨nu,_,_,pu,su,ru⟩ := f.authInput fused L x ext
  obtain ⟨nw,_,_,pw,sw,rw'⟩ := h.authInput fused L y ext'
  refine rel_seq (auth_rel v g fused L f.env (sp ▸ h.env) (x.dst.ok.of_eq f.rd f.wr) (y.dst.ok.of_eq h.rd h.wr)
    f.x27 h.x27 nu nw pu pw su sw ru rw') (authenticate_ok v g fused L x ext f) (authenticate_ok v g fused L y ext' h) ?_
  intro i j m k
  have eq22 := (m.x22.trans x.x22).trans (k.x22.trans y.x22).symm
  have eq28 := m.x28.trans (tag.trans k.x28.symm)
  unfold tagReturn
  exact rel_taint [.x19,.x20,.x21,.x22,.x23,.x24,.x26,.x28]
    (m.env.sp.trans (sp.trans k.env.sp.symm))
    (by agree_tac [m.env.x19,k.env.x19,m.env.x20,k.env.x20,m.env.x21,k.env.x21,eq22,m.x23,k.x23,
      m.x24,k.x24,m.x26,k.x26,eq28]) ⟨_,by taint_decide⟩

/-- For a shared continuation after a public branch, each alternative may
establish the trace of the continuation using its own postcondition. -/
private theorem branchReturn {a b : State} {cond : Cond} {value : Bool} {yes no ret : Prog isa}
    (ca : isa.eval cond a = some value) (cb : isa.eval cond b = some value)
    (y : value = true → RelCT isa (Eq2 a b) (.seq yes ret) TT)
    (n : value = false → RelCT isa (Eq2 a b) (.seq no ret) TT) :
    RelCT isa (Eq2 a b) (.seq (.ite cond yes no) ret) TT := by
  intro _ _ _ _ _ _ ⟨rfl, rfl⟩ ea eb
  cases ea with
  | seq ba ra =>
    cases eb with
    | seq bb rb =>
      cases ba with
      | iteT xa ya =>
        rw [ca] at xa; obtain rfl := Option.some.inj xa
        cases bb with
        | iteT _ yb =>
          have h := (y rfl _ _ _ _ _ _ ⟨rfl,rfl⟩ (.seq ya ra) (.seq yb rb)).1
          exact ⟨by simpa using h, trivial⟩
        | iteF xb _ => rw [cb] at xb; cases xb
      | iteF xa na =>
        rw [ca] at xa; obtain rfl := Option.some.inj xa
        cases bb with
        | iteT xb _ => rw [cb] at xb; cases xb
        | iteF _ nb =>
          have h := (n rfl _ _ _ _ _ _ ⟨rfl,rfl⟩ (.seq na ra) (.seq nb rb)).1
          exact ⟨by simpa using h, trivial⟩

theorem record_rel {wn R n : Nat} {Ctx W D O P : Addr} {a b : State} {aa ai ba bi : List Byte}
    (v : GcmImpl) (g : GhashWithImpl) (fused : Bool) (gh : Proof.Gcm.AArch64.Stitch.Gh8Ok)
    (L : Lay wn Ctx (word W 16) W)
    (x : Ready wn R n Ctx W D O P aa ai a) (y : Ready wn R n Ctx W D O P ba bi b)
    (ext : External wn n W O P a) (ext' : External wn n W O P b)
    (sp : a.sp = b.sp) (tag : a.gpr .x28 = b.gpr .x28)
    (hn : fused = true → 128 ≤ n) (hv : v.ctr.scratch ≤ wn-512) :
    RelCT isa (Eq2 a b) (afterFront v.callees g.fn fused (!v.stitch)) TT := by
  refine rel_seq (prefix_rel v fused x y sp) (recordPrefix_ok v fused gh L x hn) (recordPrefix_ok v fused gh L y hn) ?_
  intro u z f h
  cases fused
  · exact normal_rel v g false L x y ext ext' sp tag f h hv
  · apply Fast.RelCT.assoc'
    refine rel_seq (rel_taint [.x26] (f.env.sp.trans (sp.trans h.env.sp.symm))
      (by agree_tac [f.x26,h.x26]) ⟨_,by taint_decide⟩) (groupTest_ok f) (groupTest_ok h) ?_
    intro i j ⟨fi, ci⟩ ⟨hj, cj⟩
    apply branchReturn ci cj
    · intro _
      have eq22 := (fi.x22.trans x.x22).trans (hj.x22.trans y.x22).symm
      have eq28 := fi.x28.trans (tag.trans hj.x28.symm)
      unfold tagReturn
      exact rel_taint [.x19,.x20,.x21,.x22,.x26,.x28]
        (fi.env.sp.trans (sp.trans hj.env.sp.symm))
        (by agree_tac [fi.env.x19,hj.env.x19,fi.env.x20,hj.env.x20,fi.env.x21,hj.env.x21,eq22,fi.x26,hj.x26,eq28])
        ⟨_,by taint_decide⟩
    · intro _; exact normal_rel v g true L x y ext ext' sp tag fi hj hv

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

end

/-! The whole prepared machine body. Input, destination, tag and the cached
powers have the same positions for exact alias and disjoint execution. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared
open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Spec.Gcm (ctxH blockAt)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm.AArch64.Pmull (MulKey)
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)

abbrev nBytes (o : State) := (stackArg o 0).toNat

structure Inner (wn : Nat) (W : Addr) (o : State) : Prop where
  lay : Lay wn (o.gpr .x0) (word W 16) W
  perm : Perm wn (o.gpr .x0) (word W 16) W o
  hw : stackArg o 3 = W
  args : ∀ i < 4, InRegions (o.rd++o.wr) (stackArgAddr o i) 8
  argsWork : ∀ i < 2, (slotR o.sp (8*i)).Disjoint (workR wn W)
  powers : GhWCall o (o.gpr .x0) (word (word W 16) 16) (word W 512) (stackArg o 2)
  ext : External wn (nBytes o) W (o.gpr .x7) (stackArg o 2) o
  nr : rounds (o.gpr .x1)
  iv : DataOk wn (word W 16) W o (o.gpr .x2) 12
  aad : DataOk wn (word W 16) W o (o.gpr .x4) (o.gpr .x5).toNat
  src : DataOk wn (word W 16) W o (o.gpr .x6) (nBytes o)
  dst : DataW wn (o.gpr .x0) (word W 16) W o (o.gpr .x7) (nBytes o)
  mode : BufferLayout (o.gpr .x6) (o.gpr .x7) (nBytes o)
  tag : Covers [tagR o] o.wr
  tagWork : (tagR o).Disjoint (workR wn W)
  dstTag : (dstR o).Disjoint (tagR o)

abbrev Aad (o : State) := bytesAt o.mem (o.gpr .x4) (o.gpr .x5).toNat
abbrev Iv (o : State) := bytesAt o.mem (o.gpr .x2) 12
abbrev PreparedFront (wn : Nat) (W : Addr) (o a t : State) :=
  Fast.FFront wn (o.gpr .x0) (word W 16) W o.sp (ctxH o.mem (o.gpr .x0))
    (Iv o) (Aad o) (o.gpr .x6) (nBytes o) a t

theorem frontWork {wn : Nat} {W : Addr} (lim : 768 ≤ wn) :
    ∀ r ∈ Fast.frontFrame' (word W 16) W, r.Sub (workR wn W) := by
  intro r hr
  simp only [Fast.frontFrame',j0Frame,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl|rfl)|rfl
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by change 288+32≤wn; omega)

private theorem frontReady {wn : Nat} {W : Addr} {o a : State} (c : Inner wn W o) (e : Entry wn o a W)
    (mul : MulKey) (key : FirstPower) (aad : (o.gpr .x5).toNat ≤ 16) :
    WP isa cachedFront a (PreparedFront wn W o a) :=
  front_ok c.lay mul key e aad c.iv c.aad (c.args 2 (by decide)) c.ext.slotWork c.powers c.ext.powersWork
    (fun r h => frontWork c.lay.hWn.1 r (List.mem_append_left _ h))

theorem frontSlots {wn : Nat} {Ctx W : Addr} (L : Lay wn Ctx (word W 16) W) {d : Nat} (lo : 216 ≤ d)
    (hi : d+8 ≤ 288 ∨ 320 ≤ d ∧ d+8 ≤ 512) :
    ∀ r ∈ Fast.frontFrame' (word W 16) W, (slotR W d).Disjoint r := by
  have lim := L.hWn
  intro r hr
  simp only [Fast.frontFrame',j0Frame,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl|rfl)|rfl
  · exact Offset.disjoint W (.inr (by omega)) (by omega) (by decide)
  · exact Offset.disjoint W (.inr (by omega)) (by omega) (by decide)
  · exact Offset.disjoint W (.inl (by omega)) (by omega) (by decide)
  · exact Offset.disjoint W (by change d+8≤288 ∨ 320≤d; omega) (by omega) (by decide)

theorem fromFront {wn : Nat} {W : Addr} {o a t : State} (c : Inner wn W o) (e : Entry wn o a W)
    (f : PreparedFront wn W o a t) :
    Ready wn (o.gpr .x1).toNat (nBytes o) (o.gpr .x0) W (o.gpr .x6) (o.gpr .x7) (stackArg o 2) (Aad o) (Iv o) t ∧
      External wn (nBytes o) W (o.gpr .x7) (stackArg o 2) t ∧ SavedAt t.mem W o ∧
      Frame [workR wn W] o.mem t.mem := by
  have lim := c.lay.hWn
  have fr := e.frame.trans (f.frame.sub fun r hr => ⟨_,List.mem_singleton_self _,frontWork lim.1 r hr⟩)
  have keep {r : Region} (h : r.Disjoint (workR wn W)) : ∀ w ∈ [workR wn W], r.Disjoint w := by simpa
  have hH : ctxH t.mem (o.gpr .x0) = ctxH o.mem (o.gpr .x0) := f.hH
  have rd := f.rd.trans e.rd
  have wr := f.wr.trans e.wr
  have sp := f.env.sp
  have get (d : Nat) (lo : 216 ≤ d) (hi : d+8 ≤ 288 ∨ 320 ≤ d ∧ d+8 ≤ 512) :=
    f.frame.readW (r := slotR W d) (Region.contains_self _ _) (frontSlots c.lay lo hi) (by decide : 64/8<2^64)
  have call : GhWCall t (o.gpr .x0) (word (word W 16) 16) (word W 512) (stackArg o 2) := by
    refine ⟨by rw [rd,wr]; exact c.powers.reads,c.powers.yp,c.powers.sp,?_⟩
    rw [f.hH]; exact Proof.AesGcm.powers8Repr_congr (fun i hi => fr.bytes (R := ⟨stackArg o 2,128⟩)
      (keep c.ext.powersWork) (show 128≤2^64 by decide) hi) c.powers.repr
  refine ⟨?_,?_,?_,fr⟩
  · refine ⟨sp ▸ f.env,by simpa using f.x22.trans e.x22,f.x23,f.x26,c.nr,
      c.src.of_eq rd wr,c.dst.of_eq rd wr,c.mode,call,?_,?_,(get 232 (by decide) (by decide)).trans e.src,
      (get 320 (by decide) (by decide)).trans e.dst,?_,?_,?_,?_,?_,?_⟩
    · rw [sp]; exact fr.readW (r := slotR o.sp 16) (Region.contains_self _ _) (keep c.ext.slotWork) (by decide)
    · rw [rd,wr,sp]; exact c.args 2 (by decide)
    · simpa only [lenO,nBytes,BitVec.ofNat_toNat,BitVec.setWidth_eq] using (get 240 (by decide) (by decide)).trans e.len
    · simp only [Aad,length_bytesAt,BitVec.ofNat_toNat]; exact (get 224 (by decide) (by decide)).trans e.alen
    · rw [hH]; exact f.j0
    · rw [hH]; exact f.cb
    · rw [hH]; exact f.y
    · rw [hH]; exact f.key
  · exact ⟨c.ext.powersWork,c.ext.powersOut,sp ▸ c.ext.slotWork,sp ▸ c.ext.slotOut⟩
  · apply e.saved.frame f.frame
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact saved_j0Frame c.lay r h
    · simp only [List.mem_singleton] at h; subst r
      exact Offset.disjoint W (.inl (by decide)) (by decide) (by decide)

theorem body_ok {wn : Nat} {W : Addr} {o : State} (v : GcmImpl) (g : GhashWithImpl) (fused : Bool)
    (gh : Gh8Ok) (mk : MulKey) (preparedKey : FirstPower) (c : Inner wn W o) (hv : v.ctr.scratch ≤ wn-512)
    (hn : (o.gpr .x3).toNat = 12) (ha : (o.gpr .x5).toNat ≤ 16) (hb : fused = true → 128 ≤ nBytes o) :
    WP isa (preparedBody v.callees g.fn fused (!v.calls.stitch)) o fun z => GprAbi o z ∧ result o z := by
  refine WP.seq ((entry_ok c.hw c.args c.argsWork c.perm).mono ?_)
  intro a e
  refine WP.seq ((frontReady c e mk preparedKey ha).mono ?_)
  intro t f
  obtain ⟨q,ext,saved,fr⟩ := fromFront c e f
  have rd := f.rd.trans e.rd
  have wr := f.wr.trans e.wr
  have sp := f.env.sp
  have aLen : (Aad o).length < 2^64 := by rw [Aad,length_bytesAt]; exact (o.gpr .x5).isLt
  have verified := (afterFront_ok v g fused gh mk c.lay q ext hb aLen hv saved sp (by rw [wr]; exact c.tag)
    (f.x28.trans e.x28) c.tagWork c.dstTag).mono (Q' := fun z => GprAbi o z ∧ result o z) (by
      intro z ⟨abi,_,enc⟩
      have key := ciph_frame fr (fun r hr => by simp only [List.mem_singleton] at hr; subst r; exact c.lay.cw') c.nr
      have text := bytesAt_frame fr (by simpa only [List.mem_singleton,forall_eq] using c.src.w) (Nat.le_of_lt c.src.lt)
      have hh : ctxH t.mem (o.gpr .x0) = ctxH o.mem (o.gpr .x0) := f.hH
      rw [key,hh,text] at enc
      exact ⟨abi,by unfold result; rw [hn]; exact enc⟩)
  rw [show v.calls.stitch = v.stitch from rfl]
  simpa only [afterFront,encPart,finalPart,finishProgram,WP.seq_iff (M := isa)] using verified

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

/-! ## The prepared seal uses one native call frame, for either buffer layout. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared
open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Impl.StackScratch.AArch64
open VG.Proof.AesGcm.AArch64.DirectGather (genBase genStack genWork genState RecordEntry)
open VG.Proof.Gcm.AArch64.Pmull (MulKey)
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)
open VG.Spec.Aes (bytesAt)

theorem pushed {o : State} {wn : Nat} (c : Caller o) (hi : wn ≤ 2560) (align : wn%16=0) :
    let a := allocated (wn+32) o
    execBlock isa (setArgs (wn+32) 3) a = some (setArgsState (wn+32) 3 a,setArgsTrace (wn+32) a.sp 3) ∧
    RecordEntry o (setArgsState (wn+32) 3 a) wn := by
  apply DirectGather.recordEntry_run o hi _ align
  intro i h
  obtain ⟨r,hr,loc⟩ := c.read _ _ ⟨callerArgs o,by simp,DirectGather.stackArg_contains o i h⟩
  exact ⟨r,by rcases List.mem_append.mp hr with l|w; exact List.mem_append_left _ l; exact List.mem_append_right _ (List.mem_cons_of_mem _ w),loc⟩

theorem inner {o s : State} {wn : Nat} (c : Caller o) (p : Powers o) (e : RecordEntry o s wn)
    (lo : 768 ≤ wn) (iv : (o.gpr .x3).toNat = 12) : Inner wn (genWork o wn) s := by
  have lim := e.bound
  have sub : (genStack o wn).Sub (below o.sp 2640) := Offset.sub_below _ (by omega) (by omega)
  have wk : (workR wn (genWork o wn)).Sub (genStack o wn) := Offset.sub_base (genBase o wn) (by change 32+wn≤wn+32; omega)
  have st := DirectGather.genState_sub o lo
  have apart (r : Region) (hr : r ∈ externalRegions o) : r.Disjoint (workR wn (genWork o wn)) :=
    ((c.stack _ hr).symm.sub_right sub).sub_right wk
  have ctx := apart (Gather.kR .plain o) (by simp [externalRegions])
  have lay := DirectGather.recordLay lim lo ctx (c.nowrap (Gather.kR .plain o) (by simp [externalRegions]))
    (by have := c.room; omega)
  have widen : Covers (o.rd++o.wr) (s.rd++s.wr) := Covers.of_mem fun r hr => by
    rw [e.rd,e.wr]; rcases List.mem_append.mp hr with l|w
    · exact List.mem_append_left _ l
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ w)
  have widenW : Covers o.wr s.wr := Covers.of_mem fun r hr => by rw [e.wr]; exact List.mem_cons_of_mem _ hr
  have read (r : Region) (hr : r ∈ [Gather.kR .plain o,Gather.nR o,Gather.aR o,srcR o,callerArgs o]) : Covers [r] (s.rd++s.wr) :=
    (Covers.of_mem (by simpa only [List.mem_singleton,forall_eq] using hr)).trans (c.read.trans widen)
  have write (r : Region) (hr : r ∈ [dstR o,tagR o]) : Covers [r] s.wr :=
    (Covers.of_mem (by simpa only [List.mem_singleton,forall_eq] using hr)).trans (c.write.trans widenW)
  have cover : Covers [workR wn (genWork o wn)] s.wr := by
    rw [e.wr]; exact Covers.of_sub fun r hr => List.mem_singleton.mp hr ▸ ⟨_,List.mem_cons_self ..,32,rfl,by change 32+wn≤wn+32; omega⟩
  have perm : Perm wn (o.gpr .x0) (genState o wn) (genWork o wn) s :=
    ⟨read _ (by simp),covers_off cover (by omega) (by omega),cover,lo,lim⟩
  have arg (i : Nat) (hi : i < 4) : InRegions (s.rd++s.wr) (stackArgAddr s i) 8 := by
    rw [e.wr,stackArgAddr,e.sp]; exact ⟨_,List.mem_append_right _ (List.mem_cons_self ..),Offset.contains_base _
      (by change 8*i+8≤wn+32; omega) (by omega)⟩
  have argSep {i : Nat} (hi : i+8 ≤ 32) : (slotR s.sp i).Disjoint (workR wn (genWork o wn)) := by
    rw [e.sp]; exact Offset.disjoint (genBase o wn) (e := 32) (.inl hi) (by omega) (by omega)
  have localSub := Region.sub_prefix (base := genBase o wn) (show 32 ≤ wn+32 by omega)
  have frame : Frame [genStack o wn] o.mem s.mem := e.frame.sub fun r hr => ⟨_,List.mem_singleton_self _,
    List.mem_singleton.mp hr ▸ localSub⟩
  have powers := p.stack.sub_right sub
  have power : GhWCall s (o.gpr .x0) (word (genState o wn) 16) (word (genWork o wn) 512) (stackArg o 2) := by
    have w := powers.sub_right wk
    refine ⟨p.read.trans widen,(w.sub_right (fun x h => st x ((Lay.stSub (by decide : 16+16≤80)) x h))).symm,
      (w.sub_right (Lay.wSub (by omega))).symm,?_⟩
    rw [blockAt_frame frame (fun r hr => List.mem_singleton.mp hr ▸
      (((c.stack _ (by simp [externalRegions] : Gather.kR .plain o ∈ externalRegions o)).symm.sub_right sub).sub_left (Lay.ctxSub (by decide))))]
    exact Proof.AesGcm.powers8Repr_congr (fun i hi => frame.bytes (R := powerR o)
      (by simpa only [List.mem_singleton,forall_eq] using powers) (show 128≤2^64 by decide) hi) p.repr
  have data (r : Region) (hr : r ∈ externalRegions o) (lt : r.len < 2^64) (rd : Covers [r] (s.rd++s.wr)) :
      DataOk wn (genState o wn) (genWork o wn) s r.base r.len :=
    ⟨rd,lt,c.nowrap _ hr,(apart r hr).sub_right st,apart r hr⟩
  have nonce := data (Gather.nR o) (by simp [externalRegions]) (o.gpr .x3).isLt (read _ (by simp))
  have aad := data (Gather.aR o) (by simp [externalRegions]) (o.gpr .x5).isLt (read _ (by simp))
  have source := data (srcR o) (by simp [externalRegions]) (stackArg o 0).isLt (read _ (by simp))
  have dst := data (dstR o) (by simp [externalRegions]) (stackArg o 0).isLt (covers_left (write _ (by simp)))
  have regs : ∀ r ∈ [Reg.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7], s.gpr r = o.gpr r :=
    fun r hr => e.regs _ (by intro h; subst r; contradiction) (by intro h; subst r; contradiction)
  have args (i : Nat) (h : i<3) : stackArg s i = stackArg o i := e.args i h
  have ex : External wn (nBytes o) (genWork o wn) (o.gpr .x7) (stackArg o 2) s := by
    refine ⟨powers.sub_right wk,p.dst,argSep (by decide),?_⟩
    rw [e.sp]; exact (((c.stack (dstR o) (by simp [externalRegions])).sub_left sub).sub_left (Offset.sub_base _ (by change 16+8≤wn+32; omega)))
  have mode : BufferLayout (o.gpr .x6) (o.gpr .x7) (nBytes o) :=
    c.sd.elim Or.inr (fun h => Or.inl h.symm)
  constructor <;> try simp only [regs .x0 (by decide),regs .x1 (by decide),regs .x2 (by decide),regs .x4 (by decide),
    regs .x5 (by decide),regs .x6 (by decide),regs .x7 (by decide),tagR,dstR,nBytes,
    args 0 (by decide),args 1 (by decide),args 2 (by decide)]
  · exact lay
  · exact perm
  · exact e.work
  · exact arg
  · intro i hi; exact argSep (by omega)
  · exact power
  · exact ex
  · exact c.rounds
  · simpa only [Gather.nR,Gather.NL,Gather.Nn,iv] using nonce
  · exact aad
  · exact source
  · exact ⟨dst,write (dstR o) (by simp),c.kd⟩
  · exact mode
  · exact write (tagR o) (by simp)
  · exact apart (tagR o) (by simp [externalRegions])
  · exact c.dt

theorem entryResult {o s z : State} {wn : Nat} (e : RecordEntry o s wn) (c : Caller o) (post : result s z) :
    result o z := by
  have hi := e.bound
  have sub : (genStack o wn).Sub (below o.sp 2640) := Offset.sub_below _ (by omega) (by omega)
  have localSub : (⟨genBase o wn,32⟩ : Region).Sub (genStack o wn) := Region.sub_prefix (by omega)
  have apart {r : Region} (hr : r ∈ externalRegions o) : ∀ w ∈ [⟨genBase o wn,32⟩], r.Disjoint w :=
    by simpa only [List.mem_singleton,forall_eq] using (((c.stack _ hr).symm.sub_right sub).sub_right localSub)
  have key : Spec.Gcm.ctxCiph s.mem (o.gpr .x0) (o.gpr .x1).toNat = Spec.Gcm.ctxCiph o.mem (o.gpr .x0) (o.gpr .x1).toNat :=
    ciph_frame e.frame (apart (r := Gather.kR .plain o) (by simp [externalRegions])) c.rounds
  have hash := blockAt_frame e.frame (fun r hr => (apart (r := Gather.kR .plain o) (by simp [externalRegions]) r hr).sub_left
    (Lay.ctxSub (d := 240) (n := 16) (by decide)))
  change Spec.Gcm.ctxH s.mem (o.gpr .x0) = Spec.Gcm.ctxH o.mem (o.gpr .x0) at hash
  have bytes (r : Region) (hr : r ∈ externalRegions o) (lt : r.len ≤ 2^64) := bytesAt_frame e.frame (apart hr) lt
  have keep : ∀ r ∈ [Reg.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7], s.gpr r = o.gpr r :=
    fun r hr => e.regs _ (by intro h; subst r; contradiction) (by intro h; subst r; contradiction)
  have args (i : Nat) (h : i<3) : stackArg s i = stackArg o i := e.args i h
  unfold result at post ⊢
  rw [keep _ (by decide),keep .x1 (by decide),keep .x2 (by decide),keep .x3 (by decide),keep .x4 (by decide),
    keep .x5 (by decide),keep .x6 (by decide),keep .x7 (by decide),args 0 (by decide),args 1 (by decide),key,hash] at post
  rw [bytes (Gather.nR o) (by simp [externalRegions]) (Nat.le_of_lt (o.gpr .x3).isLt),
    bytes (Gather.aR o) (by simp [externalRegions]) (Nat.le_of_lt (o.gpr .x5).isLt),
    bytes (srcR o) (by simp [externalRegions]) (Nat.le_of_lt (stackArg o 0).isLt)] at post
  exact post

theorem frame_ok {o : State} (v : GcmImpl) (g : GhashWithImpl) (fused : Bool) (gh : Gh8Ok) (mk : MulKey) (preparedKey : FirstPower)
    (c : Caller o) (p : Powers o) (iv : (o.gpr .x3).toNat = 12) (ha : (o.gpr .x5).toNat ≤ 16)
    (hn : fused = true → 128 ≤ nBytes o) (lo : 768 ≤ v.calls.pwWn) (hi : v.calls.pwWn ≤ 2560)
    (align : v.calls.pwWn % 16 = 0) (hv : v.ctr.scratch ≤ v.calls.pwWn-512)
    (keep : (Impl.StackScratch.AArch64.withStackArgScratch (v.calls.pwWn+32) 3
      (preparedBody v.callees g.fn fused false)).allInstrs keepsV = true) :
    WP isa (preparedFrame v.calls g.fn fused) o fun t => abiPreserved o t ∧ result o t := by
  suffices raw : WP isa (preparedFrame v.calls g.fn fused) o (fun t => GprAbi o t ∧ result o t) by
    obtain ⟨tr,t,ex,⟨hg,hs⟩,post⟩ := raw
    exact ⟨tr,t,ex,⟨hg,hs,preparedVectors v.calls g.fn fused keep ex⟩,post⟩
  obtain ⟨run,e⟩ := pushed c hi align
  have en := inner c p e lo iv
  apply WP.alloc ⟨by omega,by omega,by omega⟩ (by have := c.room; omega)
  refine WP.seq ⟨_,_,Exec.block run,?_⟩
  have nr := e.regs .x3 (by decide) (by decide)
  have al := e.regs .x5 (by decide) (by decide)
  have len := e.args 0 (by decide)
  refine (body_ok v g fused gh mk preparedKey en hv (by rw [nr]; exact iv) (by rw [al]; exact ha)
    (by intro h; change 128 ≤ (stackArg _ 0).toNat; rw [show stackArg _ 0 = stackArg o 0 from len]; exact hn h)).mono ?_
  intro z ⟨abi,post⟩ m u fr
  have hold : ∀ r ∈ preserved, r ≠ .x16 ∧ r ≠ .x17 := by decide
  exact ⟨⟨fun r hr => (abi.1 r hr).trans (e.regs r (hold r hr).1 (hold r hr).2),
    by change z.sp+BitVec.ofNat 64 (v.calls.pwWn+32) = o.sp
       rw [abi.2,e.sp,genBase,BitVec.sub_add_cancel]⟩,
    result_frame c (by omega) (entryResult e c post) fr⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

/-! ## Public round counts, lengths and addresses fix the entire trace of
both prepared records, from stack setup through the final return. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.Contiguous
open VG.Proof.Gcm.AArch64.Pmull (MulKey)
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)

theorem entry_rel {wn : Nat} {W : Addr} {a b : State} (ca : Inner wn W a) (cb : Inner wn W b) (sp : a.sp = b.sp) :
    RelCT isa (Eq2 a b) (.block preparedArgs) TT := by
  let head : List Instr := [.ldrSp .x9 24]
  have run {o : State} (c : Inner wn W o) : WP isa (.block head) o fun s => s.gpr .x9 = W ∧ s.sp = o.sp := by
    have wr := c.args 3 (by decide)
    change InRegions _ (o.sp+24#64) 8 at wr
    have w : o.mem.read (o.sp+24#64) 8 = W := c.hw
    refine WP.of_runBlock ⟨o.write .x .x9 W,by arun [head,wr,w],?_,rfl⟩
    simp [gpr_write]
  change RelCT isa _ (.block (head ++ preparedArgs.tail)) _
  apply VG.RelCT.block_append
  refine rel_seq (rel_taint [] sp (by agree_tac []) ⟨.block [] 256,by decide⟩) (run ca) (run cb) ?_
  intro x y ⟨x9,sx⟩ ⟨y9,sy⟩
  exact rel_taint [.x9] (sx.trans (sp.trans sy.symm)) (by agree_tac [x9,y9]) ⟨_,by taint_decide⟩

theorem body_rel {wn : Nat} {W : Addr} {a b : State} (v : GcmImpl) (g : GhashWithImpl) (fused : Bool)
    (gh : Gh8Ok) (mk : MulKey) (preparedKey : FirstPower) (ca : Inner wn W a) (cb : Inner wn W b) (hv : v.ctr.scratch ≤ wn-512)
    (aa : (a.gpr .x5).toNat ≤ 16) (ba : (b.gpr .x5).toNat ≤ 16)
    (hn : fused = true → 128 ≤ nBytes a) (pub : onePub 3 a b) :
    RelCT isa (Eq2 a b) (preparedBody v.callees g.fn fused (!v.calls.stitch)) TT := by
  obtain ⟨q0,q1,q2,_,q4,q5,q6,q7,sp,stk⟩ := pub
  have size := congrArg BitVec.toNat (stk 0 (by decide))
  refine rel_seq (entry_rel ca cb sp) (entry_ok ca.hw ca.args ca.argsWork ca.perm)
    (entry_ok cb.hw cb.args cb.argsWork cb.perm) ?_
  intro u z e f
  have sEq := e.env.sp.trans (sp.trans f.env.sp.symm)
  have cc : RelCT isa (Eq2 u z) cachedFront TT := by
    refine rel_seq (rel_taint [] sEq (by agree_tac []) ⟨_,by taint_decide⟩)
      (powerPtr_ok e (ca.args 2 (by decide)) ca.ext.slotWork)
      (powerPtr_ok f (cb.args 2 (by decide)) cb.ext.slotWork) ?_
    rintro _ _ rfl rfl
    refine rel_taint [.x4,.x5,.x6,.x7,.x8,.x19,.x20,.x21,.x23] sEq ?_ ⟨_,by taint_decide⟩
    agree_tac [withPower,gpr_write,e.x4,f.x4,e.x5,f.x5,e.x6,f.x6,e.x7,f.x7,e.env.x19,f.env.x19,
      e.env.x20,f.env.x20,e.env.x21,f.env.x21,e.x23,f.x23,q0,q2,q4,q5,q6,stk 0 (by decide),stk 2 (by decide)] <;> simp
  refine rel_seq cc (frontReady ca e mk preparedKey aa) (frontReady cb f mk preparedKey ba) ?_
  intro t w ft fw
  obtain ⟨x,ex,_,_⟩ := fromFront ca e ft
  obtain ⟨y,ey,_,_⟩ := fromFront cb f fw
  have nr := congrArg BitVec.toNat q1
  have n : nBytes a = nBytes b := size
  have pp := stk 2 (by decide)
  rw [← nr,← n,← q0,← q6,← q7,← pp] at y
  rw [← n,← q7,← pp] at ey
  have x28 := (ft.x28.trans (e.x28.trans (stk 1 (by decide)))).trans (fw.x28.trans f.x28).symm
  exact record_rel v g fused gh ca.lay x y ex ey (ft.env.sp.trans (sp.trans fw.env.sp.symm)) x28 hn hv

theorem frame_rel {a b : State} (v : GcmImpl) (g : GhashWithImpl) (fused : Bool)
    (gh : Gh8Ok) (mk : MulKey) (preparedKey : FirstPower) (ca : Caller a) (cb : Caller b) (pa : Powers a) (pb : Powers b)
    (ai : (a.gpr .x3).toNat = 12) (bi : (b.gpr .x3).toNat = 12)
    (aa : (a.gpr .x5).toNat ≤ 16) (ba : (b.gpr .x5).toNat ≤ 16)
    (hn : fused = true → 128 ≤ nBytes a) (lo : 768 ≤ v.calls.pwWn) (hi : v.calls.pwWn ≤ 2560)
    (align : v.calls.pwWn % 16 = 0) (hv : v.ctr.scratch ≤ v.calls.pwWn-512) (pub : onePub 3 a b) :
    RelCT isa (Eq2 a b) (preparedFrame v.calls g.fn fused) TT := by
  let wn := v.calls.pwWn
  let u := setArgsState (wn+32) 3 (allocated (wn+32) a)
  let z := setArgsState (wn+32) 3 (allocated (wn+32) b)
  obtain ⟨ra,e⟩ := pushed ca hi align
  obtain ⟨rb,f⟩ := pushed cb hi align
  obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,sp,stk⟩ := pub
  have base : DirectGather.genWork a wn = DirectGather.genWork b wn := by simp only [DirectGather.genWork,DirectGather.genBase,sp]
  have sp' : u.sp = z.sp := by rw [e.sp,f.sp,DirectGather.genBase,DirectGather.genBase,sp]
  have eq (r : Reg) (h16 : r ≠ .x16) (h17 : r ≠ .x17) (h : a.gpr r = b.gpr r) : u.gpr r = z.gpr r :=
    (e.regs _ h16 h17).trans (h.trans (f.regs _ h16 h17).symm)
  have pub' : onePub 3 u z :=
    ⟨eq _ (by decide) (by decide) q0,eq _ (by decide) (by decide) q1,eq _ (by decide) (by decide) q2,
      eq _ (by decide) (by decide) q3,eq _ (by decide) (by decide) q4,eq _ (by decide) (by decide) q5,
      eq _ (by decide) (by decide) q6,eq _ (by decide) (by decide) q7,sp',
      fun i hi => (e.args i hi).trans ((stk i hi).trans (f.args i hi).symm)⟩
  apply RelCT.alloc (P := Eq2 a b) (R := TT)
  apply RelCT.seq (R := Eq2 u z)
  · rintro x y tx ty x' y' ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩ ex ey
    obtain ⟨rfl,rfl⟩ := Exec.det ex (.block ra)
    obtain ⟨rfl,rfl⟩ := Exec.det ey (.block rb)
    exact ⟨by simp only [allocated,sp],rfl,rfl⟩
  · have p := inner ca pa e lo ai
    have p' := inner cb pb f lo bi
    exact body_rel v g fused gh mk preparedKey p (base ▸ p') hv (by rw [e.regs .x5 (by decide) (by decide)]; exact aa)
      (by rw [f.regs .x5 (by decide) (by decide)]; exact ba) (fun h => by
        change 128 ≤ (stackArg u 0).toNat; rw [show stackArg u 0 = stackArg a 0 from e.args 0 (by decide)]; exact hn h) pub'

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

end

/-! Register preservation and stack high-water bounds of the contiguous record
frames, including the called CPU-specific counter and hash functions. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous

open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64
open VG.Impl.AesGcm.AArch64 (Calls)
open VG.Impl.AesGcm.AArch64.Fn (own)
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Impl.StackScratch.AArch64 (withStackArgScratch)

theorem shortSide : scrubSide shortFrame 368 0 own [] = true := by lit_decide

/-- The selected cipher and hashing implementation supplies these facts once at
registration. All memory and timing proofs below work for every selection. -/
structure BackendFacts (v : GcmImpl) (g : GhashWithImpl) : Prop where
  sizes : 768 ≤ v.calls.pwWn ∧ v.calls.pwWn ≤ 2560 ∧ v.calls.pwWn % 16 = 0
  scratch : v.ctr.scratch ≤ v.calls.pwWn-512
  fallbackOk : Standalone.BodyOk v
  fallbackRel : Standalone.BodyRel v
  fallbackSide : scrubSide (Standalone.frame v.calls) (v.calls.pwWn+32) 0
    (Impl.AesGcm.AArch64.Contiguous.Standalone.clear v.calls) [] = true
  fallbackVectors : (withStackArgScratch (v.calls.pwWn+32) 2
    (Impl.AesGcm.AArch64.Contiguous.Standalone.bodyWith v.calls false)).allInstrs keepsV = true
  prepared (f : Bool) : scrubSide (preparedFrame v.calls g.fn f) (v.calls.pwWn+32) 0 (preparedClear f (!v.calls.stitch)) [] = true
  vectors (f : Bool) : (withStackArgScratch (v.calls.pwWn+32) 3 (preparedBody v.callees g.fn f false)).allInstrs keepsV = true
  hash16 : DirectGather.Hash16WithOk
  hash : DirectGather.HashEightWithOk
  stitch : VG.Proof.Gcm.AArch64.Stitch.Gh8Ok
  mul : VG.Proof.Gcm.AArch64.Pmull.MulKey
  preparedKey : ∀ H, VG.Proof.Gcm.AArch64.Pmull.keyV H = VG.Proof.Gcm.AArch64.Pmull.pp H 1

end VG.Proof.AesGcm.AArch64.Contiguous

/-! ## Correctness, trace equality and erasure of each public-length specialization.
All leaves read the plaintext from the source in the caller's initial state. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous
open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Impl.AesGcm.AArch64.Fn (own)

def standard (s : State) : Prop := (s.gpr .x3).toNat=12 ∧ (s.gpr .x5).toNat≤16
def prepared (fused : Bool) (s : State) : Prop := standard s ∧ (fused=true → 128 ≤ (stackArg s 0).toNat)
def bounded (s : State) : Prop := standard s ∧ (stackArg s 0).toNat ≤ 224
def short (s : State) : Prop := standard s ∧ (stackArg s 0).toNat ≤ 96

theorem generalLeaf {v : GcmImpl} {g : GhashWithImpl} (facts : BackendFacts v g) (sat : ∃ s, (leafContract (fun _ => True)).pre s) :
    VerifiedScrubbed target (Impl.AesGcm.AArch64.Contiguous.Standalone.prog v.calls) (leafContract (fun _ => True)) 0 :=
  Standalone.standaloneLeaf v facts.fallbackOk facts.fallbackRel facts.sizes facts.fallbackVectors facts.fallbackSide sat

theorem shortLeaf (hash : DirectGather.HashEightWithOk) (sat : ∃ s, (leafContract short).pre s) :
    VerifiedScrubbed target (scrubAll 368 0 own shortFrame) (leafContract short) 0 := by
  apply scrubLeaf (by decide) shortSide
  refine ⟨fun _ h => Short.frame_ok hash h.1 h.2.1 h.2.2.1.1 h.2.2.1.2 h.2.2.2
    (DirectGather.keepsV_of_gatherSide shortSide),ct_of ?_,sat⟩
  intro a b pa pb pub
  exact Short.frame_rel hash pa.1 pb.1 pa.2.1 pb.2.1 pa.2.2.1.1 pb.2.2.1.1 pa.2.2.1.2 pb.2.2.1.2
    pa.2.2.2 pb.2.2.2 pub.1

theorem preparedLeaf {v : GcmImpl} {g : GhashWithImpl} (facts : BackendFacts v g) (f : Bool) (sat : ∃ s, (leafContract (prepared f)).pre s) :
    VerifiedScrubbed target (scrubAll (v.calls.pwWn+32) 0 (preparedClear f (!v.calls.stitch)) (preparedFrame v.calls g.fn f))
      (leafContract (prepared f)) 0 := by
  have sz := facts.sizes
  have hv := facts.scratch
  have side := facts.prepared f
  apply scrubLeaf (by omega) side
  refine ⟨fun _ h => Prepared.frame_ok v g f facts.stitch facts.mul facts.preparedKey h.1 h.2.1 h.2.2.1.1 h.2.2.1.2 h.2.2.2
    sz.1 sz.2.1 sz.2.2 hv (facts.vectors f),ct_of ?_,sat⟩
  intro a b pa pb pub
  exact Prepared.frame_rel v g f facts.stitch facts.mul facts.preparedKey pa.1 pb.1 pa.2.1 pb.2.1 pa.2.2.1.1 pb.2.2.1.1
    pa.2.2.1.2 pb.2.2.1.2 pa.2.2.2 sz.1 sz.2.1 sz.2.2 hv pub.1

end VG.Proof.AesGcm.AArch64.Contiguous

namespace VG.Proof.AesGcm.AArch64.Contiguous
open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64 VG.Impl.AesGcm.AArch64.Contiguous
open VG.Impl.AesGcm.AArch64.Fn (own)
theorem boundedLeaf (hash : DirectGather.Hash16WithOk)
    (sat : ∃ s, (leafContract bounded).pre s) :
    VerifiedScrubbed target (scrubAll 752 0 own Impl.AesGcm.AArch64.Contiguous.MediumDirect.frame) (leafContract bounded) 0 := by
  have side : scrubSide Impl.AesGcm.AArch64.Contiguous.MediumDirect.frame 752 0 own [] = true := by kernel_rfl
  apply scrubLeaf (by decide) side
  refine ⟨fun _ h => MediumDirect.frame_ok hash h.1 h.2.1 h.2.2.1.1 h.2.2.1.2 h.2.2.2
    (DirectGather.keepsV_of_gatherSide side),ct_of ?_,sat⟩
  intro a b pa pb pub
  exact MediumDirect.frame_rel hash pa.1 pb.1 pa.2.1 pb.2.1 pa.2.2.1.1 pb.2.2.1.1
    pa.2.2.1.2 pb.2.2.1.2 pa.2.2.2 pb.2.2.2 pub.1

end VG.Proof.AesGcm.AArch64.Contiguous
