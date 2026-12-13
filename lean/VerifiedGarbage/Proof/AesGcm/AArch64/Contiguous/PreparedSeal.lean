module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Finish
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Remainder
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.TagReturn
public import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.DirectBatches
public import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.ForwardCall
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Tables
import VerifiedGarbage.Proof.AesGcm.ScratchPowers8
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Gcm.Compose
import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Gcm.Stream
import VerifiedGarbage.Proof.Gcm.StreamTo
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec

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
